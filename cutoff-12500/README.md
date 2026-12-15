# A uniform cutoff of 12,500 for Erdős #617

**wanli1145 · 15 December 2026 · Partial result**

For every integer $r\ge12{,}500$, every colouring of the edges of $K_{r^2+1}$ with $r$ available colours admits a set of exactly $r+1$ vertices missing a colour. A colour need not occur. This gives $R\le12{,}500$ for [C101a](https://teorth.github.io/optimizationproblems/constants/101a.html). The conjecture of [Erdős and Gyárfás](https://doi.org/10.1016/S0012-365X(98)00323-9) asks for $R=3$.

The main theorem is `Balanced12500.erdos_617_ge_12500`. It has the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/44b2fec0f6569f6c28d3f21218df1d903f960496/FormalConjectures/ErdosProblems/617.lean#L42-L47) with only the lower endpoint changed. [Header check](logs/target125.log) · [Full types and dependencies](logs/audit125.log) · [Source digests](sources.sha256).

## What changed

This is a technical improvement covering 1,000 more integer orders than the 13,500 bound. Two advances on the [17,000 argument](https://github.com/wanli1145/erdos-617-cutoff-17000/tree/a25bdef7621d8f5017abedc499c74dc741a4c023) enter at different stages.

* [Svyable's 15,500 proof](https://github.com/Svyable/500/tree/2403acaec886b643d2d22aeec8aec77a8bd40c42/novel/c101a-15500) obtains the two-pivot credit $1/5$ for $r\ge10{,}000$ by counting assigned outsiders and truncating marked sets. The reconstruction uses [Fifth.lean](https://github.com/Svyable/500/blob/2403acaec886b643d2d22aeec8aec77a8bd40c42/novel/c101a-15500/Fifth.lean) unchanged.
* [Rob Sneiderman's 13,500 proof](https://github.com/Robby955/erdos-617-fixed-cases/blob/19ce5d361a30b1a718a563b1630e0bcb6d7d6087/cutoff-13500/Argument.md) counts light-row arrivals jointly with the excess of a filled row and bounds the total and weighted loads simultaneously. The reconstruction uses his downstream proof and generator, including the earlier rank exchange and [André Röhrig's fractional matching estimates](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000).

The new inputs are the [rank schedule](cases.txt), [growth parameters](profiles.txt) and their verification together at $1/r\le 1/12500$. All 23 tests have rank 19. Neither earlier final cutoff is assumed in the Lean proof.

## Rank argument

Suppose a counterexample exists. With the pivot set and colour supplied by the reduction in the linked proofs, each singleton row is a clique of size at most $r$. Its normalized deficit is one minus its size divided by $r$. The sum of all deficits equals the number of two-support vertices minus one, divided by $r$, and is strictly below one. The two largest deficits have sum exceeding $1/5$ by the cited two-pivot lemma.

Order the deficits by decreasing size. Let $y$ be the twentieth largest and $T$ the sum from the twentieth onwards. Then $y\le T<4/5-17y$. Test $i$ asks for $T\le A_i$ and $y\le a_i$. The first budget is $4/5$. As long as the budget holds, failure forces $y>a_i$, hence $T<4/5-17a_i$. This gives the next budget in each of the first 22 steps. Failure of the last test would give

$$
0\le T-y<4/5-18(0.047383651)=-0.052905718.
$$

The finite-set implementation uses `CaseA.next_rank_credit` and `CaseA.seed_exists`. For the successful test, enlarge the exceptional set whenever enough two-support vertices become internal. Each such vertex is charged at most once. Across the 259 growth intervals the least terminal charge of a full plan is $10035774887/10000000000>1$. The available normalized mass is at most one, so growth stops in a certified interval. Each interval provides a checked `Setup` for the subsequent partition and missing-pair argument. In the reconstructed `Bound.lean`, the calls to `frame`, `state` and `impossible` give the contradiction.

Floating-point optimization was used for discovery. The [arithmetic log](logs/12500n19.log) records the exact terminal residual, 1,036 load profiles, and an independent pass over 59,052 arithmetic fields. The most restrictive single-vertex ratio is h2 of interval 2 of test 1. The most restrictive two-vertex ratio is tpaid of interval 1 of test 23. A separate [scalar check](bin/optimal.py) constructs [witnesses](cert/rank.json) showing that at $r=12500$ no test can be dropped from this particular list given just the integer deficit constraints. These sequences need not come from colourings. This observation and the [aggregate capacity lemma](method/Capacity.lean) are independent of the cutoff proof.

## Reproduction

Use Python 3.11 or later, Git and elan. Start in this directory. The first command fetches only pinned sources, checks hashes, prepares the 13,500 dependency, reconstructs 92 Lean modules plus three toolchain files, recomputes all certificates and runs 16 negative controls. It requires no optimizer. The remaining commands build and replay the proof. Allow disk space for Mathlib and the proof export.

```sh
python3 -IBS prepare.py
cd project/lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build +Result
lake env lean ../../method/Capacity.lean
cd ..
python3 -IBS bin/check_target.py
python3 -IBS bin/audit.py --kernels leanchecker,leanchecker-paranoid
python3 -IBS bin/inspect_export.py
python3 -IBS bin/extra.py nanoda_bin
```

The toolchain is Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The replay scripts use elan's default toolchain location. For a custom installation set LEAN_BIN to the absolute path of the matching Lean executable. Offline reconstruction accepts `--archives DIR` containing the GitHub source archive of the pinned 13,500 repository as `rob13500.tar.gz`, the pinned `Fifth.lean`, and the three archives named in [the 13,500 instructions](https://github.com/Robby955/erdos-617-fixed-cases/tree/19ce5d361a30b1a718a563b1630e0bcb6d7d6087/cutoff-13500). Use `--out DIR` for a fresh destination.

Local [build](logs/end12500.log), [Lean and paranoid replay](logs/audit125.log), [Nanoda replay](logs/nanoda125.log) and [exported declarations](logs/inspect125.log) all passed. The only axioms were propext, Classical.choice and Quot.sound. These are local checks. Independent review is welcome.

I selected the problem, directions and verification requirements and reviewed the claims and references. OpenAI Codex performed the synthesis, parameter search, Lean integration, checks and writing. No optimality or priority claim.
