"""Check a frozen target against the compiled result, then replay its proof closure.
Run from the unpacked package root, after build.py. No imports from search code.
"""
import os, json, re, hashlib, subprocess, argparse
from pathlib import Path
parser=argparse.ArgumentParser()
parser.add_argument('--replay-only',action='store_true',help='Check the existing export (no source/type check).')
parser.add_argument('--kernels',default='leanchecker,leanchecker-paranoid,lean4lean')
opt=parser.parse_args()
here=Path(__file__).resolve().parents[1]
root=here/'lean'
store=here/'raw'
store.mkdir(exist_ok=True)
path=store/('rebuilt.ndjson' if os.environ.get('REBUILT_EXPORT')=='1' else 'solution.ndjson')
project=Path(os.getenv('MATH_PROJECT',str(root))).resolve()
version=(root/'lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
tools=Path(os.getenv('LEAN_BIN',str(Path.home()/'.elan/toolchains'/version/'bin/lean'))).resolve().parent
dirs=[root/'.lake/build/lib/lean']
for p in json.loads((root/'lake-manifest.json').read_text())['packages']:
    dirs.append(project/'.lake/packages'/p['name']/'.lake/build/lib/lean')
env=dict(os.environ,PATH=str(tools)+os.pathsep+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,dirs)),LEAN_NUM_THREADS='2',LEAN_ABORT_ON_PANIC='1')
def call(name,*args,**kw):
    return subprocess.run([tools/name,*args],cwd=root,env=env,check=True,**kw)
v=call('lean','--version',text=True,capture_output=True).stdout.strip()
print(v,flush=True)
if '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' not in v: raise ValueError('toolchain drift')
expected=['propext','Classical.choice','Quot.sound']
names=['Balanced17000.'+s for s in 'erdos_617_ge_17000 initial_goal missing colors cutoff'.split()]
names+=['PairTemplate.greatest_for_cutoff']
if not opt.replay_only:
    files=[f for f in root.rglob('*.lean') if '.lake' not in f.parts]
    for f in files:
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|run_tac|implemented_by|elab|extern)\b',f.read_text()):
            raise ValueError(f)
    print('source scan', len(files), 'files',flush=True)
    target=json.loads((here/'fixed/problem.json').read_text())['target']
    if target.count('17000')!=1 or '17000 ≤ r' not in target:raise ValueError(target)
    src=('import Result\nexample : '+target+' := '+names[0]+'\nexample : '+
         target.replace('17000','99999')+' := '+names[1]+'\n'+
         ''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in names))
    print(src,flush=True)
    result=call('lean','-j2','--stdin',input=src,text=True,stdout=subprocess.PIPE)
    print(result.stdout,flush=True)
    for n in names:
        m=re.search("'"+re.escape(n)+"' depends on axioms: "+r"\[([^\]]*)\]",result.stdout)
        if not m or sorted(m[1].split(', '))!=sorted(expected):raise ValueError('axioms '+n)
    print('PASS target and axiom checks',flush=True)
    core=('Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor '
          'Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char '
          'optParam autoParam semiOutParam outParam').split()
    with path.with_suffix('.part').open('wb') as f:
        call('leanexport','Result','--','Quot','Quot.mk','Quot.lift','Quot.ind',*names,*expected,*core,stdout=f)
    path.with_suffix('.part').replace(path)
sha=hashlib.sha256()
with path.open('rb') as f:
    for chunk in iter(lambda:f.read(2**20),b''):sha.update(chunk)
print(path.name,'bytes',path.stat().st_size,'sha256',sha.hexdigest(),flush=True)
modes={'leanchecker':'--from-export','leanchecker-paranoid':'--from-export','lean4lean':'--import'}
for name in opt.kernels.split(','):
    print('run',name,modes[name],path.name,flush=True)
    call(name,modes[name],path)
    print('PASS',name,flush=True)
