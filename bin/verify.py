"""Independent package-level checks. No optimizer, network or third-party Python modules."""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile
from decimal import Decimal
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def need(condition,label):
    if not condition:raise ValueError(label)
if not __debug__:raise RuntimeError('Run verification without -O')
def sha(f):
    with f.open('rb') as h:return hashlib.file_digest(h,'sha256').hexdigest()
def run(script,*args,cwd=root,**kwargs):
    return subprocess.run([sys.executable,'-IBS',root/script,*args],check=True,cwd=cwd,**kwargs)
lock={'sources':json.loads((root/'sources.json').read_text())}

for name,h in lock['sources'].items():
    need(sha(root/'lean'/name)==h,name)
sources={str(f.relative_to(root/'lean')) for f in (root/'lean').rglob('*.lean') if '.lake' not in f.parts}
need(sources=={s for s in lock['sources'] if s.endswith('.lean')},'extra Lean files')
print('PASS locked source digests', len(sources),flush=True)

run('refs/check_scalar.py','lean/New617/Shrink.lean')
run('bin/check_seed.py','cert/seed.json','--lean','lean/New617/StrongPair.lean')
run('bin/check_tables.py','17000')
with tempfile.TemporaryDirectory(prefix='check617-') as tmp:
    base=Path(tmp)
    dst=base/'lean/New617'
    dst.mkdir(parents=True)
    for target in ['bin','cert']: (base/target).mkdir()
    for name in ['cases.txt','profiles.txt','cert/extrema.json','bin/template.py','lean/New617/Config.lean']:
        shutil.copyfile(root/name,base/name)
    run('bin/generate.py',cwd=base/'lean')
    run('bin/seed.py','17000','1620','-o',dst/'StrongPair.lean','--cert',base/'cert/seed.json')
    subprocess.run([sys.executable,'-IBS',base/'bin/template.py'],check=True)
    expected={'Table%d.lean'%i for i in range(1,29)}|{'Selector.lean','StrongPair.lean','Template.lean','Config.lean'}
    need({p.name for p in dst.glob('*.lean')}==expected,'regeneration file list')
    for name in expected:need(sha(dst/name)==sha(root/'lean/New617'/name),name)
    need(sha(base/'cert/seed.json')==sha(root/'cert/seed.json'),'seed')
    print('PASS exact regeneration of 28 tables, selector, two-row module, template optimum',flush=True)
    def reject(name,p,change):
        text=p.read_text()
        altered=change(text)
        need(text!=altered,'mutation missing '+name)
        p.write_text(altered)
        r=subprocess.run([sys.executable,'-IBS',root/'bin/check_tables.py','17000','--root',base],
                 cwd=base,text=True,capture_output=True)
        p.write_text(text)
        need(r.returncode==1 and 'AssertionError' in r.stderr,('negative control',name,r.stderr[:300]))
        print('REJECTED',name,flush=True)
    for field in ['G','Epaid','Fpaid','rawU','W','η']:
        reject(field,dst/'Table1.lean',lambda text: re.sub(r'(?m)^(  '+field+r' := )([0-9.]+)$',
            lambda m:m[1]+str(Decimal(m[2])+Decimal('0.000000000001')),text,count=1))
    for field in ['tpaid','l1small']:
        reject(field,dst/'Config.lean',lambda s:s.replace('  '+field+' :','  changed :',1))
    reject('selector',dst/'Selector.lean',lambda s:s.replace('0.838','0.839',1))
    reject('missing band',base/'profiles.txt',lambda s:s.split('\n',1)[0]+'\n'+s.split('\n',2)[2])
print('PASS arithmetic, source identity and 10 negative controls. Lean compilation is separate.')
