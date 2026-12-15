"""Type check the literal Formal Conjectures header with only the lower bound changed."""
import hashlib,json,os,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
header=(root/'cert/FC617.txt').read_bytes()
digest=hashlib.sha256(header).hexdigest()
meta=json.loads((root/'literature/evidence.json').read_text())
if set(meta['declaration_sha256'].values())!={digest}:raise ValueError("Header not identical")
print('matches retrieved FC headers',digest,flush=True)
original=header.decode()
if original.count('(hr : r ≥ 3)')!=1:raise ValueError('threshold')
src='import Result\nnamespace OriginalTypeCheck\n'+original.replace('(hr : r ≥ 3)','(hr : r ≥ 12500)')+'''
  exact Balanced12500.erdos_617_ge_12500 r hr hV coloring
#print axioms erdos_617
end OriginalTypeCheck
'''
print(src,flush=True)
project=Path(os.getenv('MATH_PROJECT',str(root/'lean'))).resolve()
version=(root/'lean/lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
lean=os.getenv('LEAN_BIN',str(Path.home()/'.elan/toolchains'/version/'bin/lean'))
dirs=[root/'lean/.lake/build/lib/lean']
for p in json.loads((root/'lean/lake-manifest.json').read_text())['packages']:
    dirs.append(project/'.lake/packages'/p['name']/'.lake/build/lib/lean')
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs)),LEAN_NUM_THREADS='2')
r=subprocess.run([lean,'-j2','--stdin'],cwd=root/'lean',env=env,input=src,text=True,stdout=subprocess.PIPE)
print(r.stdout,flush=True)
r.check_returncode()
if 'depends on axioms: [propext, Classical.choice, Quot.sound]' not in r.stdout:raise ValueError('axioms')
print('PASS exact upstream header with 3 replaced by 12500')
