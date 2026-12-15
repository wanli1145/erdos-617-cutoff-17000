"""Check the independent 101a formulation used by the comparator package."""
import json,os,subprocess,sys,hashlib
from pathlib import Path
here=Path(__file__).resolve().parents[1]
baseline='--baseline' in sys.argv
src=(here/'refs/Match.txt').read_text()
print('Match.txt',hashlib.sha256(src.encode()).hexdigest(),flush=True)
root=(here.parent/'ref/cutoff-20000/lean' if baseline else here/'lean').resolve()
if not baseline:src=src.replace('20000','17000')
project=Path(os.getenv('MATH_PROJECT',str(root))).resolve()
version=(root/'lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
lean=os.getenv('LEAN_BIN',str(Path.home()/'.elan/toolchains'/version/'bin/lean'))
libs=[root/'.lake/build/lib/lean']+[project/'.lake/packages'/p['name']/'.lake/build/lib/lean' for p in json.loads((root/'lake-manifest.json').read_text())['packages']]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_NUM_THREADS='2')
print(src,flush=True)
r=subprocess.run([lean,'-j2','--stdin'],cwd=root,input=src,env=env,stdout=subprocess.PIPE,text=True)
print(r.stdout,flush=True)
r.check_returncode()
if "'Independent101.result' depends on axioms: [propext, Classical.choice, Quot.sound]" not in r.stdout:raise ValueError('axiom report')
print('PASS independent 101a formulation')
