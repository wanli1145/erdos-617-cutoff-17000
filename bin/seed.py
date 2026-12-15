"""Exact optimal integer bands for the StrongPair.lean Tests template.

The input is a clean copy of Rob Sneiderman's published cutoff-20000 proof.
The output is a replacement New617/StrongPair.lean, not the entire cutoff proof.
See README.md for the scope of optimality and integration at the rank selector.
"""
import argparse
from dataclasses import asdict, dataclass
import hashlib
import json
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "refs" / "StrongPair.txt"
START = 1111
GRID = 10_000
LIMIT = (GRID - 4)//3


@dataclass(frozen=True)
class Band:
    l: int
    u: int
    w: int
    a: int
    k: int


def slack(R):
    if not GRID <= R <= 20_000:
        raise ValueError("Expected 10000 <= R <= 20000")
    return GRID*GRID//R + 1


def least_root(B, C, lower):
    """Least integer x >= lower with x^2-B*x+C < 0, or None."""
    D = B*B-4*C
    if D <= 0:
        return None
    radius = isqrt(D-1)
    x = max(lower, (B-radius+1)//2)
    if 2*x > B+radius:
        return None
    return x


def tests(S, P, t):
    """Literal integer translation of Tests for ordered, nonempty bands."""
    l,u,w,a,k = t.l,t.u,t.w,t.a,t.k
    return (START <= l < u <= P and min(w,a,k) >= 0 and l <= P and u <= a
            and u+w+2 <= GRID and u*(P-l)+S <= w*w
            and (2*(w+1)+a)*(a+1) < 2*9999*(a-u)
            and (GRID+w+k)*(u+k+1) < 2*9999*k
            and 3*w+3*a+k+4 <= GRID)


def solve_band(S, P, l, u):
    """The simultaneous minimum w,a,k is feasible whenever any choice is."""
    if not START <= l < u <= P:
        return None
    w = 1+isqrt(u*(P-l)+S-1)
    if u+w+2 > GRID:
        return None
    a = least_root(19995-2*w, 2*w+2+19998*u, u)
    k = least_root(9997-w-u, (GRID+w)*(u+1), 0)
    if a is None or k is None or 3*w+3*a+k+4 > GRID:
        return None
    t = Band(l,u,w,a,k)
    if not tests(S,P,t):
        raise ArithmeticError("quadratic inversion disagrees with Tests")
    return t


def walk(R, P):
    """Return a minimal-length prefix of maximal bands and the first uncovered l or P."""
    S = slack(R)
    if P <= START:
        raise ValueError("P must be greater than 1111")
    l = START
    result = []
    while l < P:
        lo,hi = l,min(LIMIT,P)+1
        while hi-lo>1:
            u = (lo+hi)//2
            if solve_band(S,P,l,u) is None:
                hi = u
            else:
                lo = u
        if lo == l:
            break
        result.append(solve_band(S,P,l,lo))
        l = lo
    return result,l


def optimum(R):
    lo,hi = START,LIMIT+1
    while hi-lo > 1:
        mid = (hi+lo)//2
        if walk(R,mid)[1] == mid:
            lo = mid
        else:
            hi = mid
    if lo <= START:
        raise ValueError("No feasible nonempty cover")
    return lo


UPSTREAM_SHA256 = "94ea20f339c302cb60bcf66310a4ea4cde7000f7c71152ba79c209366df52691"


def render(R, P=1600, source=SOURCE):
    """Return Lean text and a JSON-ready exact witness, without writing files."""
    from re import sub
    s = slack(R)
    maximum = optimum(R)
    if P == "max":
        P = maximum
    if P > maximum:
        raise ValueError(f"P={P} exceeds template maximum {maximum} for R={R}")
    bands,stop = walk(R,P)
    if stop != P:
        raise ArithmeticError(f"cover stops at {stop} < {P}")
    # Every interval covering [L,L+1] would also certify this subinterval.
    # Failure on the first uncovered unit at maximum+1 is a maximality witness.
    _,L = walk(R,maximum+1)
    if L >= maximum+1 or solve_band(s,maximum+1,L,L+1) is not None:
        raise ArithmeticError("No obstruction found at claimed maximum+1")
    raw = Path(source).read_bytes()
    if hashlib.sha256(raw).hexdigest() != UPSTREAM_SHA256:
        raise ValueError("Template SHA-256 mismatch. Use the upstream cutoff-20000 StrongPair.lean")
    text = raw.decode("utf-8")
    start = text.index("  by_cases h :",text.index("private lemma parameters "))
    end = text.index("/-- The largest deficit",start)
    text = text[:start]+"@@STEPS@@"+text[end:]
    # Replace all decimal constants simultaneously. An R such as 16000
    # or a new endpoint equal to 1600 must not itself be rewritten.
    frac = "(4:ℝ)/25" if P==1600 else f"({P}:ℝ)/10000"
    text = text.replace("(4:ℝ)/25",frac)
    text = text.replace("On a band l ≤ m/r ≤ u for the largest deficit m, the second\n"
                        "deficit n has mass at most 0.16−l.",
                        "On a band l ≤ 10000*m/r ≤ u for the largest deficit m,\n"
                        "we have 10000*n/r ≤ 1600-l.")
    subs = {"19000": str(R),"1600": str(P),"5264":str(s),"0.16":f"0.{P:04d}"}
    text = sub(r"\b(?:19000|1600|5264|0\.16)\b",lambda m:subs[m[0]],text)
    lines = []
    for band in bands[:-1]:
        lines += [f"  by_cases h : 10000*m ≤ {band.u}*r",
                  f"  · exact band (l := {band.l}) (w := {band.w}) (a := {band.a}) (k := {band.k})",
                  "      hr (by omega) h pair (by unfold Tests; decide)"]
    b = bands[-1]
    lines += [f"  exact band (l := {b.l}) (u := {b.u}) (w := {b.w}) (a := {b.a}) (k := {b.k})",
              "    hr (by omega) (by omega) pair (by unfold Tests; decide)"]
    text = text.replace("@@STEPS@@","\n".join(lines)+"\n\n")
    if len(bands)>7:
        text = text.replace("private lemma parameters ",
                            "set_option maxHeartbeats 5000000 in\nprivate lemma parameters ")
    certificate = {"R":R, "P":P, "slack":s, "P_max":maximum,
                   "obstruction_at_P_max_plus_1":[L,L+1],
                   "band_count":len(bands), "bands":[asdict(t) for t in bands],
                   "template_sha256":UPSTREAM_SHA256,
                   "output_sha256":hashlib.sha256(text.encode("utf-8")).hexdigest()}
    return text,certificate


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("R",type=int)
    ap.add_argument("P",nargs="?",default="1600",help="integer or max, default 1600")
    ap.add_argument("-o","--output",type=Path,help="Lean output file. Default is stdout")
    ap.add_argument("--cert",type=Path,help="JSON witness path")
    ap.add_argument("--source",type=Path,default=SOURCE,help="Unmodified upstream StrongPair.lean")
    args = ap.parse_args()
    try:
        for path in (args.output,args.cert):
            if path and path.resolve() in (args.source.resolve(), SOURCE.resolve()):
                raise ValueError("Output path must differ from the upstream source")
        if args.cert and args.output and args.cert.resolve()==args.output.resolve():
            raise ValueError("Certificate and Lean output paths must differ")
        P = "max" if args.P=="max" else int(args.P)
        text,witness = render(args.R,P,args.source)
        if args.output is None:
            sys.stdout.write(text)
        else:
            args.output.write_bytes(text.encode("utf-8"))
        if args.cert is not None:
            args.cert.write_text(json.dumps(witness,indent=2)+"\n",encoding="utf-8")
        print(f"R={args.R}, P={witness['P']}, S={witness['slack']}, "
              f"bands={witness['band_count']}, P_max={witness['P_max']}, "
              f"first missing unit at P_max+1={witness['obstruction_at_P_max_plus_1']}",
              file=sys.stderr)
    except (OSError,ValueError,ArithmeticError) as exc:
        ap.error(str(exc))


if __name__=="__main__":
    main()
