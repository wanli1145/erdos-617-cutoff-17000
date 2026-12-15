"""Reconstruct 12,500 from pinned 13,500 and 15,500 inputs. Python 3.11+."""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import subprocess, argparse, tempfile, json, shutil, tarfile, sys

HERE = Path(__file__).resolve().parent
ROB = '19ce5d361a30b1a718a563b1630e0bcb6d7d6087'
SV = '2403acaec886b643d2d22aeec8aec77a8bd40c42'
FIFTH = 'd615fcfc24e9660690e5fd7634824535454a93ed6ba5267eb4106e9f60cb1ecb'

def run(folder, script, *args):
    subprocess.run([sys.executable, '-IBS', script, *args], check=True, cwd=folder)

def verify(data, expected, name):
    if sha256(data).hexdigest() != expected:
        raise ValueError(f'SHA-256 mismatch: {name}')
    return data

def fetch(url, dest):
    print('Fetching', url, flush=True)
    with urlopen(url, timeout=240) as src, dest.open('xb') as dst:
        shutil.copyfileobj(src, dst)

def reconstruct(tmp, archives):
    if archives:
        tar = archives/'rob13500.tar.gz'
        fifth = archives/'Fifth.lean'
    else:
        tar = tmp/'rob13500.tar.gz'
        fifth = tmp/'Fifth.lean'
        fetch(f'https://codeload.github.com/Robby955/erdos-617-fixed-cases/tar.gz/{ROB}', tar)
        fetch(f'https://raw.githubusercontent.com/Svyable/500/{SV}/novel/c101a-15500/Fifth.lean', fifth)
    verify(fifth.read_bytes(), FIFTH, 'Fifth.lean')
    rob = tmp/'cutoff-13500'
    with tarfile.open(tar, 'r:gz') as arc:
        for name, digest in json.loads((HERE/'inputs.json').read_text()).items():
            if Path(name).is_absolute() or '..' in Path(name).parts:
                raise ValueError(name)
            m = arc.getmember(f'erdos-617-fixed-cases-{ROB}/cutoff-13500/{name}')
            if not m.isfile():
                raise ValueError(name)
            f = rob/name
            f.parent.mkdir(exist_ok=True, parents=True)
            f.write_bytes(verify(arc.extractfile(m).read(),digest,name))
    run(rob, 'prepare.py', *(['--archives', archives] if archives else []))
    work = tmp/'project'
    run(tmp, HERE/'bin/prepare_merge.py', rob/'project', fifth, work, '12500')
    lean = work/'lean'
    # This reconstruction targets Result only. The donor's comparator needs a separate challenge.
    (lean/'comparator.json').unlink(missing_ok=True)
    for n in ('cases.txt','profiles.txt'):
        shutil.copyfile(HERE/n, work/n)
    checks = work/'bin'
    run(tmp, HERE/'bin/patchcheck.py', rob/'checks/independent.py', checks/'independent.py')
    data = (rob/'checks/controls.py').read_text().splitlines(True)
    for lo, hi, lines in reversed(json.loads((HERE/'controls.patch.json').read_text())):
        data[lo:hi] = lines
    (checks/'controls.py').write_text(''.join(data))
    for n,digest in json.loads((HERE/'tools.json').read_text()).items():
        verify((checks/n).read_bytes(),digest,n)
    run(lean, '../bin/generate.py')
    expected = {n:h for h,n in (s.split() for s in (HERE/'sources.sha256').read_text().splitlines())}
    actual = {f.relative_to(lean).as_posix() for f in lean.rglob('*') if f.is_file()}
    if actual != set(expected) or len(actual) != 95:
        raise ValueError(f'Unexpected source set {actual ^ set(expected)}')
    for name, digest in expected.items():
        verify((lean/name).read_bytes(),digest,name)
    print('Matched 92 Lean modules and 3 toolchain files.',flush=True)
    run(work,'bin/check_tables.py','12500')
    run(work,'bin/independent.py',work)
    run(work,'bin/controls.py',work)
    run(work,HERE/'bin/optimal.py','cases.txt',HERE/'cert/rank.json')
    for file in ['fixed/problem.json','cert/FC617.txt','literature/evidence.json',
                 'bin/audit.py','bin/extra.py','bin/inspect_export.py','bin/check_target.py']:
        (work/file).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(HERE/file,work/file)
    return work

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archives', type=Path)
    parser.add_argument('--out', type=Path, default=HERE/'project')
    args=parser.parse_args()
    dest=args.out.resolve()
    if dest.exists():
        sys.exit(f'Choose a fresh directory with --out. Already exists: {dest}')
    dest.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        built = reconstruct(Path(tmp),args.archives.resolve() if args.archives else None)
        built.rename(dest)
    print('PASS 12,500 reconstruction and exact checks. Build Lean separately.')

if __name__=='__main__':
    main()
