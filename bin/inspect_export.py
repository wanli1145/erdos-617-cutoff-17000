"""Read the name table of the Lean 4.36 proof export. Complement to kernel replay."""
import hashlib, json, sys
from pathlib import Path
source=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'raw/solution.ndjson'
names={0:''}
allowed={'propext','Classical.choice','Quot.sound'}
thms={'Balanced17000.'+s for s in 'erdos_617_ge_17000 initial_goal missing colors cutoff'.split()}
required=thms | {'PairTemplate.greatest_for_cutoff','PairTemplate.obstruction'} | {'CaseA.'+s for s in
 ['seed_exists','next_rank_credit','Model.deficit_strong','Model.rowTouch','Model.Frame.State.giRows',
  'Model.Frame.deficitLoads','lightPaid','Model.Frame.State.single','Model.Frame.State.pairCredit']}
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
print('PASS export contains all five interfaces, selected proof steps and exactly the three permitted axioms')
