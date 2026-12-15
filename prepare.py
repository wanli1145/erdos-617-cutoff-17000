"""Reconstruct public inputs and the 17,000 proof in a fresh project/, Python 3.11+."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
SNE = ('Robby955/erdos-617-fixed-cases', '8936756814f61542811d4b2652d630baee9da950')
ROE = ('AndreRoehrig/optimization-constants-certificates', '08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8')


def checked(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f'SHA-256 mismatch for {name}')
    return data


def upstream(info, local, folder, manifest, prefix=''):
    """Select regular files by exact names and hashes before running upstream scripts."""
    repo, rev = info
    if local is None:
        url = f'https://codeload.github.com/{repo}/tar.gz/{rev}'
        print('Downloading', url, flush=True)
        local = folder.with_suffix('.tar.gz')
        with urlopen(url, timeout=120) as resp, local.open('xb') as stream:
            shutil.copyfileobj(resp, stream)
    stem = f"{repo.split('/')[-1]}-{rev}/{prefix}"
    with tarfile.open(local, 'r:gz') as archive:
        for name, digest in manifest.items():
            if Path(name).is_absolute() or '..' in Path(name).parts:
                raise ValueError(name)
            m = archive.getmember(stem + name)
            if not m.isfile():
                raise ValueError(name)
            out = folder/name
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(checked(archive.extractfile(m).read(), digest, name))
    print('Verified', len(manifest), 'inputs from', repo, flush=True)


def changed(old, key, expected):
    """Replace disjoint zero-indexed half-open line ranges in the pinned input."""
    delta = ROOT/'changes'/(key + '.json')
    data = old.read_bytes()
    if delta.exists():
        lines = data.decode().splitlines(keepends=True)
        result = []
        pos = 0
        for op in json.loads(delta.read_text()):
            a, b = op['start'], op['stop']
            if not pos <= a <= b <= len(lines):
                raise ValueError(key)
            result += lines[pos:a] + op['insert']
            pos = b
        data = ''.join(result + lines[pos:]).encode()
    return checked(data, expected, key)


def run(cwd, script, *args):
    subprocess.run([sys.executable, '-IBS', script, *args], cwd=cwd, check=True)


def prepare(tmp, args):
    src, roe, dst = tmp/'sne', tmp/'roe', tmp/'project'
    upstream(SNE, args.sne, src, json.loads((ROOT/'upstream.json').read_text()))
    base = src/'cutoff-20000'
    deps = {name: digest for digest, name in
            (line.split() for line in (base/'dependency.sha256').read_text().splitlines())}
    upstream(ROE, args.roe, roe, deps, 'balanced-coloring-200000/')
    run(base, 'prepare.py', '--roe', roe)
    for name in ['bin', 'cert', 'fixed']:
        shutil.copytree(ROOT/name, dst/name)
    for name in ['cases.txt', 'profiles.txt', 'sources.json']:
        shutil.copyfile(ROOT/name, dst/name)
    (dst/'refs').mkdir()
    for f, out in [('New617/StrongPair.lean', 'StrongPair.txt'),
                   ('check_scalar.py', 'check_scalar.py'), ('Match.lean', 'Match.txt')]:
        shutil.copyfile(base/f, dst/'refs'/out)
    for name, digest in json.loads((ROOT/'tools.json').read_text()).items():
        (dst/'bin'/name).write_bytes(changed(base/name, 'bin/'+name, digest))
    lean = dst/'lean'
    sources = json.loads((ROOT/'sources.json').read_text())
    for name, digest in sources.items():
        if re.fullmatch(r'New617/(Table\d+|Selector|Template|StrongPair)\.lean', name):
            continue
        out = lean/name
        out.parent.mkdir(exist_ok=True, parents=True)
        if (ROOT/'new'/name).exists():
            out.write_bytes(checked((ROOT/'new'/name).read_bytes(), digest, name))
        else:
            out.write_bytes(changed(base/'lean'/name, 'lean/'+name, digest))
    run(lean, '../bin/generate.py')
    run(dst, 'bin/seed.py', '17000', '1620', '-o', 'lean/New617/StrongPair.lean')
    run(dst, 'bin/template.py')
    run(dst, 'bin/verify.py')
    dst.rename(ROOT/'project')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sne', type=Path, help='local codeload tar.gz of the pinned Sneiderman commit')
    parser.add_argument('--roe', type=Path, help='local codeload tar.gz of the pinned Röhrig commit')
    args = parser.parse_args()
    if (ROOT/'project').exists():
        raise SystemExit('project/ already exists. Use a fresh checkout.')
    with TemporaryDirectory(dir=ROOT) as work:
        prepare(Path(work), args)
    print('PASS 17,000 sources and arithmetic. See README for Lean build and proof replay.')
