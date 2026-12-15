"""Read the name table of the Lean 4.36 proof export. Complement to kernel replay."""
import hashlib, json, sys
from pathlib import Path
source=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'raw/solution.ndjson'
names={0:''}
allowed={'propext','Classical.choice','Quot.sound'}
thms={'Balanced12500.'+s for s in 'erdos_617_ge_12500 missing colors cutoff'.split()}
required=thms|{'CaseA.seed_exists','CaseA.next_rank_credit','CaseA.Model.deficit_fifth','CaseA.Model.Frame.State.jointLight','CaseA.Model.Frame.simultaneousMoment','CaseA.Model.Frame.state'}
proofs=set()
axioms=[]
sha=hashlib.sha256()
with source.open('rb') as f:
    for line in f:
        sha.update(line)
        if line.startswith(b'{"in":'):
            rec=json.loads(line)
            p=rec.get("str",rec.get("num"))
            base=names[p['pre']]
            names[rec['in']]=(base+'.' if base else '')+str(p.get('str',p.get('i')))
        elif line.startswith(b'{"axiom"'):
            a=json.loads(line)['axiom']
            axioms.append(names[a['name']])
            if a['isUnsafe']:raise ValueError(a)
        elif line.startswith(b'{"thm"'):
            decl=json.loads(line)['thm']
            if 'value' not in decl:raise ValueError(decl)
            proofs.add(names[decl['name']])
print('digest',sha.hexdigest())
print('axiom declarations',axioms)
if sorted(axioms)!=sorted(allowed):raise ValueError('unexpected axioms')
for key in sorted(required):
    if key not in proofs:raise ValueError('missing proof '+key)
    print('theorem',key)
print('PASS export contains all four interfaces, selected proof steps and exactly the three permitted axioms')
