# A uniform cutoff of 17,000 for Erdős #617

**Update, 15 December 2026.** See the [12,500 proof and reproducible certificate](cutoff-12500/README.md), combining the 15,500 and 13,500 advances. The 17,000 proof below remains available at its [original commit](https://github.com/wanli1145/erdos-617-cutoff-17000/tree/a25bdef7621d8f5017abedc499c74dc741a4c023).

**wanli1145 · 15 December 2026 · Partial result, independent review welcome**

For each integer $r \ge 17{,}000$, every colouring of the unordered edges of $K_{r^2+1}$ with $r$ available colours admits a set of exactly $r+1$ vertices whose edges omit a colour. The colouring need not be surjective. This proves $R \le 17{,}000$ in [101a](https://teorth.github.io/optimizationproblems/constants/101a.html). The [Erdős–Gyárfás conjecture](https://www.renyi.hu/~gyarfas/Cikkek/92_splitandbalanced.pdf#page=2) asks for $R=3$, which remains beyond this result.

The [Lean entry point](new/Result.lean) gives the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/44b2fec0f6569f6c28d3f21218df1d903f960496/FormalConjectures/ErdosProblems/617.lean#L42-L47) with the lower endpoint changed to 17,000. The generated module `Bound` also proves the formulation for non-diagonal unordered pairs, the increasing-pair version and the upper bound on the **least** uniform cutoff. See the [precise statements and axiom report](raw/audit.log).

## Argument

This builds on [Rob Sneiderman’s proof for 20,000](https://github.com/Robby955/erdos-617-fixed-cases/tree/8936756814f61542811d4b2652d630baee9da950/cutoff-20000) in [PR 819](https://github.com/teorth/optimizationproblems/pull/819), including his two-row exchange argument and rank tests, and [André Röhrig’s fractional matching proof](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000). The improvement covers 3,000 additional integer values of $r$. See the [detailed proof in Chinese](paper/PROOF.md) for notation, derivations and pointers to the reconstructed modules.

The pivot reduction yields nonnegative normalized deficits of total less than one. A [12-band integer certificate](cert/seed.json) forces two distinct rows to have combined deficit greater than $0.162$. Reserve those rows. The [first 26 tests](cases.txt) each have rank 18. Failure at threshold $a$ gives 19 rows above $a$, of which at least 17 lie outside the reserved pair. Adjoining 16 to that pair gives a new set of 18 rows with residual deficit below $0.838-16a$. At the end of these tests this leaves less than $0.070906976$. The last two failures would subtract $0.047968529$ and $0.047968627$, giving a negative bound of $-1251509/50000000$. Hence some test succeeds.

For the successful test, [356 growth intervals across the 28 tests](profiles.txt) support the partition and matching argument. Four estimates help make the comparisons close.

1. In [Loads](changes/lean/New617/Loads.lean.json), each load $M_i$ is at most $M$ and the sum of the light deficits $a_i$ is at most $A$. Use $\sum_i M_i a_i\le MA$ to cap the intercept in the affine bound without increasing its slope.
2. In [Sharp](changes/lean/New617/Sharp.lean.json), apply the hereditary nonedge inequality to a light clique and each heavy block in turn. Sum the terms $-a_i(u(H_j)-1)$ with their signs intact. This yields the additional cross-edge bound $U+a\eta+e(K+x)$.
3. In [Single](changes/lean/New617/Single.lean.json), if the distinguished vertex belongs to a light row, subtract the combined light-row credit before bounding the contacts with each heavy block. Test the resulting endpoints separately.
4. In [Pair](changes/lean/New617/Pair.lean.json), split according to whether an ordinary light row incurs positive residual cost. In one branch the residual term vanishes. In the other, the paying row consumes enough credit to improve the denominator for distinct special rows.

These extension tests and the inherited row inequalities yield contradictory bounds for the sum of within-row nonedges. The integer template also has a separate [optimality result](new/New617/Obstruction.lean) completed by the [generated constructive covers](bin/template.py). This optimality is confined to that template.

## Reproduce

Use a fresh checkout with Python 3.11 or newer and Git. The first command downloads both pinned upstream sources and checks their input hashes before running their preparation scripts. For offline preparation supply the corresponding GitHub codeload archives with `--sne first.tar.gz --roe second.tar.gz`.

```sh
python3 -IBS prepare.py
```

The script reconstructs the 105-file 20,000 project. In the new project 51 Lean modules are unchanged, 15 have local edits, two are new and 31 are generated. Files under `changes/` specify replacements of zero-based, half-open line ranges in the pinned originals. Upstream files are obtained from their authors. [SHA-256 digests](sources.json) pin all 99 resulting Lean source files and the three project files. The script checks exact rational inequalities, regenerates the tables and runs ten negative controls. This stage needs no Lean installation or floating-point optimizer. The printed decimal approximations are informational.

To build the Lean proof and replay it using the official Lean 4.36.0 toolchain, run the following from the same directory. Network access is needed for dependencies unless already cached.

```sh
elan toolchain install leanprover/lean4:v4.36.0
cd project
(
  cd lean
  lake exe cache get Mathlib.Tactic Mathlib.Analysis.Complex.ExponentialBounds \
    Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Combinatorics.SimpleGraph.Clique \
    Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Data.Sym.Sym2
)
JOBS=2 python3 -IBS bin/build.py lean Result
python3 -IBS bin/match.py
python3 -IBS bin/audit.py
python3 -IBS bin/inspect_export.py
python3 -IBS bin/extra.py
```

The direct builder checks the Lean revision and the Git HEADs of all nine Lake dependencies. Set `MATH_PROJECT` to the absolute path of a matching cached project to reuse its dependencies. The last command runs the three additional checkers on platforms providing the executables.

## Verification status and credit

Local runs used arm64 macOS and a pinned Mathlib cache. The build reused 21 unchanged modules compiled from source during the same baseline check, with identical project dependency chains. The commands above build all 99 from a fresh project. [Default, paranoid and Lean4Lean](raw/audit.log) and [Nanoda, con-leche and con-ron](raw/extra.log) accepted the same export. The [export inspection](raw/export.log) lists the expected declarations and only `propext`, `Classical.choice` and `Quot.sound` as axioms. See also the [arithmetic report](raw/tables.log). These are local checks. Independent replay is welcome.

I selected the problem, research directions and verification requirements, and reviewed the claims and references. OpenAI Codex carried out the derivations, parameter search, Lean implementation, checks and writing on top of the cited work. The two upstream projects retain their respective authorship. This submission makes no claim to the original pivot, matching or rank-exchange arguments.
