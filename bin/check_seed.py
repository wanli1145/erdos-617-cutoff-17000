"""Independent integer checker for printed covers, including the sharp obstruction.

This checker deliberately does not import generate.py or its quadratic solver.
No scripts, proof tactics or compiled objects from the input are executed.
"""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def check(test, reason):
    if not test:
        raise ValueError(reason)


def check_row(R, P, row):
    l,u,w,a,k = (row[x] for x in ("l","u","w","a","k"))
    check(all(type(v) is int and v >= 0 for v in (l,u,w,a,k)), "natural numbers")
    check(l<u<=P and l<=P and u<=a and u+w+2<=10000, "band range")
    check(u*(P-l)+100000000//R+1<=w*w, "rectangle inequality")
    check((2*(w+1)+a)*(a+1)<2*9999*(a-u), "assignment fee")
    check((10000+w+k)*(u+k+1)<2*9999*k, "arrival fee")
    check(3*w+3*a+k+4<=10000, "joint cost")


def feasible_by_enumeration(R, P, l, u):
    """For the smallest possible w, find the minimum a and k by exhaustive scan."""
    target=u*(P-l)+100000000//R+1
    w=next((x for x in range(3333) if x*x>=target),None)
    if w is None or u+w+2>10000:
        return False
    # Increasing w makes every remaining constraint at least as restrictive.
    a=next((x for x in range(u,3333) if (2*(w+1)+x)*(x+1)<19998*(x-u)),None)
    if a is None:
        return False
    return any((10000+w+k)*(u+k+1)<19998*k for k in range(9997-3*w-3*a))


def upper(R):
    S=100000000//R+1
    return 1553+(361**2-S)//1554


def cover(item):
    R,P=item["R"],item["P"]
    check(type(R) is int and type(P) is int and 10000<=R<=20000 and 1111<P<=3332,"R,P")
    check(item["slack"]==100000000//R+1, "rounding")
    check(item["P_max"]==upper(R), "formula")
    check(len(item["bands"])==item["band_count"], "number of bands")
    left=1111
    for row in item["bands"]:
        check(row["l"]==left,"no gaps or overlaps")
        check_row(R,P,row)
        if row["u"]<P:
            check(not feasible_by_enumeration(R,P,left,row["u"]+1),"nonmaximal band")
        left=row["u"]
    check(left==P, "full coverage")
    L,U=item["obstruction_at_P_max_plus_1"]
    check(1111<=L<U<=upper(R)+1 and U==L+1,"unit interval")
    check(not feasible_by_enumeration(R,upper(R)+1,L,U), "claimed unit obstruction")


def catalogue(path):
    data=json.loads(path.read_text())
    first=10000
    for item in data:
        cover(item)
        lo,hi,P=item["R"],item["R_last"],item["P"]
        check(lo==first and lo<=hi<=20000, "domain coverage")
        check(P==upper(lo)==upper(hi), "constant upper bound")
        # Each of these four covers works throughout its range because S decreases.
        # Infeasibility at the right endpoint also holds at every smaller R.
        check(not feasible_by_enumeration(hi,P+1,1553,1554),"fixed blocking interval")
        first=hi+1
        print(f"{lo}..{hi}  P_max={P}  bands at left={len(item['bands'])}")
    check(first==20001,"domain end")
    print("Verified all 10,001 cutoffs in the fixed integer Tests template.")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("witness",type=Path,nargs="?")
    ap.add_argument("--lean",type=Path,help="match the generated file's SHA-256")
    ap.add_argument("--catalogue",type=Path,default=ROOT.parent/"cert/extrema.json")
    args=ap.parse_args()
    catalogue(args.catalogue)
    if args.witness:
        item=json.loads(args.witness.read_text())
        cover(item)
        if args.lean:
            check(hashlib.sha256(args.lean.read_bytes()).hexdigest()==item["output_sha256"], "Lean file digest")
        print("Verified printed bands and minimum count for",item["R"],item["P"])
    elif args.lean:
        ap.error("--lean requires the corresponding JSON witness")
