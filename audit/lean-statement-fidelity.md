# Lean statement-fidelity audit, 2026-12-15

Cold, read-only Opus 5.5 auditor, given only paper/main.tex, lean/MaxDef/Basic.lean and lean/MaxDef/Theorems.lean
at commit 799ff47 (branch `lean`). It did not run Lean.

| Lean name | Paper counterpart | Verdict |
|---|---|---|
| `IsSignVec`, `IsSignMat` | ±1 row / array | FAITHFUL |
| `IsMaximal` | no further ±1 row orthogonal to all rows | FAITHFUL |
| `IsOrthSign` | mutually orthogonal ±1 rows | FAITHFUL |
| `IsMaxPH` | maximal partial Hadamard matrix, 4 divides n | FAITHFUL |
| `DeficitOccurs` | deficit d occurs at length n | FAITHFUL |
| `IsHadamardOrder` | order of a Hadamard matrix, including 1 and 2 | FAITHFUL |
| `forbiddenSet` | {1,...,7} ∪ {9,10,11,13} | FAITHFUL |
| `KneserNormOne` | every positive definite unimodular lattice of rank r has a norm-one vector | FAITHFUL |
| `forbidden` | Theorem 2 | FAITHFUL, conditional on `KneserNormOne d`; also covers n = 0 and d > n trivially |
| `window32` | Theorem 3, (b, M) = (32, 19) | FAITHFUL, conditional on the Kneser hypothesis |
| `global_exists` | Theorem 1, existence part | FAITHFUL, unconditional |
| `global` | Theorem 1, characterization | FAITHFUL, conditional on the Kneser hypothesis |

Notes (no defects):
1. Release text must say Theorems 1-3 are formalized conditional on the stated consequence of Kneser's classification.
2. `hd : d ∈ forbiddenSet` is unused in the proof of `forbidden`; the proof needs only `KneserNormOne d`.
3. The `global` docstring should say it is the first sentence of Theorem 1, with `global_exists` the second.
4. Load-bearing checks: 4 | n in `IsMaxPH` is essential (at n = 3 the single row (1,1,1) is maximal);
   0 < h in `IsHadamardOrder` is essential (h = 0 would make `window32` false at d = 0).

Truth of `KneserNormOne` by rank (auditor's inference from standard results; agrees with
audit/kneser-hypothesis-check.md): true at 1-7, 9, 10, 11, 13; false at 0, 8 (E8), 12 (D12+).
