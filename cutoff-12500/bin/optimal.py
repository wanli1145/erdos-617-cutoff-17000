"""Exact fixed-r rank selector. No graph-realizability assumption for the relaxed profiles."""
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
import sys, json

def solve(file,r,g):
    rows=[ln.split() for ln in Path(file).read_text().splitlines()[1:]]
    N=int(rows[0][1])
    assert all(int(n)==N for _,n,*_ in rows) and r>N>=2
    A={int(i):int(r*F(x)) for i,n,x,y,_ in rows}
    a={int(i):int(r*F(y)) for i,n,x,y,_ in rows}
    witness={}
    for t in range(r):
        cap=min((r-N)*t, r-1-max(g,2*t)-(N-2)*t)
        if cap<t:break
        wins=[i for i in A if a[i]>=t and A[i]>=cap]
        if not wins:return t,cap
        if len(wins)!=1 or wins[0] in witness:continue
        # Realize the worst aggregate by a sorted r-tuple of nonnegative integers.
        vals=[max(g,2*t)-t]+[t]*(N-1)
        if t:
            k,h=divmod(cap,t)
            vals+=[t]*k
            if h:vals+=[h]
        vals+=[0]*(r-len(vals))
        assert len(vals)==r and vals==sorted(vals,reverse=True) and min(vals)>=0
        assert sum(vals)<=r-1 and vals[0]+vals[1]>=g
        assert vals[N]==t and sum(vals[N:])==cap
        assert [i for i in A if vals[N]<=a[i] and sum(vals[N:])<=A[i]]==wins
        witness[wins[0]]=[(x,n) for x,n in Counter(vals).items()]
    return witness

if __name__=='__main__':
    r=12500
    w=solve(sys.argv[1],r,2501)
    assert isinstance(w,dict) and set(w)==set(range(1,24))
    lo=0;hi=2501
    while hi-lo>1:
        k=(lo+hi)//2
        if isinstance(solve(sys.argv[1],r,k),dict):hi=k
        else:lo=k
    t,tail=solve(sys.argv[1],r,hi-1)
    assert isinstance(solve(sys.argv[1],r,hi),dict)
    print('PASS 23 individually indispensable plans at r=12500, two leading entries >=2501 in total.')
    print('Sharp integer credit at r=12500 for these exact 23 plans:',hi,'failure at',hi-1,'t',t,'tail',tail)
    print('If credit is only 0.1632r (strict):',solve(sys.argv[1],r,int(F("0.1632")*r)+1))
    obj={"r":r,"pair_floor":2501,"minimal_pair_floor":hi,"one_less_counterexample":[t,tail],"multiplicities":w}
    dump=json.dumps(obj,indent=2,sort_keys=True)+'\n'
    if len(sys.argv)>2:
        if sys.argv[2]=='--write':Path(sys.argv[3]).write_text(dump)
        else: assert Path(sys.argv[2]).read_text()==dump
