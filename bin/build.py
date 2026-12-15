"""Offline topological Lean build. Source tree is separate from the immutable mathlib cache."""
import os,sys,pathlib,re,json,subprocess,concurrent.futures,time
from pathlib import Path
root=Path(sys.argv[1]).resolve()
project=Path(os.getenv('MATH_PROJECT',str(root))).resolve()
packages=project/'.lake/packages'
version=(root/'lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
lean=os.getenv('LEAN_BIN',str(Path.home()/'.elan/toolchains'/version/'bin/lean'))
v=subprocess.check_output([lean,'--version'],text=True)
print(v,flush=True)
if '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' not in v:raise ValueError('toolchain drift')
out=root/'.lake/build/lib/lean'
dirs=[out]
for pkg in json.loads((root/'lake-manifest.json').read_text())['packages']:
    p=packages/pkg['name']
    rev=subprocess.check_output(['git','-C',p,'rev-parse','HEAD'],text=True).strip()
    if rev!=pkg['rev']:raise ValueError((p,rev,pkg['rev']))
    print(p.name,rev,flush=True)
    dirs.append(p/'.lake/build/lib/lean')
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs)))
os.chdir(root)
def deps(name):
    return re.findall(r'^(?:public |meta |private )*import ((?:Cutoff298|New617|Bound|Result)\S*)', Path(name+'.lean').read_text(),re.M)
todo={}
def add(n):
    if n in todo:return
    todo[n]={s.replace('.','/') for s in deps(n)}
    for s in todo[n]:add(s)
for top in sys.argv[2:] or ['Bound']:add(top.replace('.','/'))
def o(n):return out/(n+'.olean')
def build(n):
    if not os.getenv('REBUILD') and o(n).exists() and o(n).stat().st_mtime_ns>max([Path(n+'.lean').stat().st_mtime_ns]+[o(k).stat().st_mtime_ns for k in todo[n]]):
        return
    o(n).parent.mkdir(exist_ok=True,parents=True)
    t=time.monotonic()
    cmd=[lean,'-j2','-o',str(o(n)),n+'.lean']
    print('start',n,flush=True)
    r=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
    print(r.stdout.decode()+f'exit {r.returncode} {n} {time.monotonic()-t:.2f}s',flush=True)
    r.check_returncode()
jobs=int(os.getenv('JOBS','2'))
done=set()
running={}
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
    while len(done)<len(todo):
        for n,ds in todo.items():
            if len(running)>=jobs:break
            if n not in done and n not in running.values() and ds<=done:
                running[pool.submit(build,n)]=n
        if not running:raise RuntimeError('dependency cycle')
        for f in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
            f.result()
            done.add(running.pop(f))
print('PASS',sys.argv[2:] or ['Bound'],len(done),'modules')
