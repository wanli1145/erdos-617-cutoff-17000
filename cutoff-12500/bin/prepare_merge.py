"""Apply only the threshold, two-row credit and source import changes to a pinned donor."""
from pathlib import Path
import shutil,sys,hashlib
source,fifth,output=map(Path,sys.argv[1:4])
r=int(sys.argv[4])
assert r>=10000
for p in (source/'lean').rglob('*'):
 if not p.is_file() or any(d.startswith('.') for d in p.relative_to(source).parts):continue
 if p.name in ['Challenge.lean','StrongPair.lean','Selector.lean'] or p.name.startswith('Table'):continue
 out=output/p.relative_to(source)
 out.parent.mkdir(exist_ok=True,parents=True)
 s=p.read_text().replace('13500',str(r)).replace('13,500',f'{r:,}')
 if p.name=='Bound.lean':
    s=s.replace('New617.StrongPair','New617.Fifth').replace('deficit_strong','deficit_fifth')
 if p.name=='RankCredit.lean':
    s=s.replace('(1632:ℝ)/10000','(1:ℝ)/5').replace('0.8368','0.8')
 if not out.exists() or out.read_text()!=s:out.write_text(s)
assert hashlib.sha256(fifth.read_bytes()).hexdigest()=='d615fcfc24e9660690e5fd7634824535454a93ed6ba5267eb4106e9f60cb1ecb'
t=output/'lean/New617/Fifth.lean'
if not t.exists() or t.read_bytes()!=fifth.read_bytes():shutil.copyfile(fifth,t)
for n in ['generate.py','check_tables.py']:
 (output/'bin').mkdir(exist_ok=True,parents=True)
 s=(source/'bin'/n).read_text().replace('13500',str(r)).replace('0.8368','0.8').replace('0.1632','0.2')
 (output/'bin'/n).write_text(s)
