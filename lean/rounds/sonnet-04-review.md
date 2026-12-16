# Round 4 review (orchestrator), 2026-12-15

Lane: same Sonnet 5.5 lane. Commits ea086e2..bc60012 on `lean` (6 CI pushes); final run 49676743390 (success).

## Checked by the orchestrator

- `origin/main` unchanged at 77b915e; all commits on `lean`, noreply identity.
- Theorem statements in Theorems.lean are identical to round 1 (diff of the `theorem ... := by` blocks against 21f628d);
  Basic.lean unchanged since round 1.
- `lean/ALLOW_SORRY` deleted; strict check in run 49676743390 printed
  "No placeholders found; every audited declaration uses only the standard axioms."
- `#print axioms` from that log: `forbidden`, `window32`, `window32_exists`, `global_exists`, `global` use only
  propext, Classical.choice, Quot.sound.
- No `sorry`, `admit`, `native_decide`, `axiom` or `ofReduceBool` anywhere under lean/.
- `window32_exists` (Width32/Window.lean) is unconditional: Hadamard order h and d in {0,8,12} ∪ [14,19h]
  give `DeficitOccurs (32*h) d`.

## Route differences from the paper (to be described accurately in any Lean prose)

- Coverage: kernel check at h = 1, 2, 4 and induction for h >= 4 (`cover_ge4`). The paper checks h in {1,2,4,5,6,7}
  and inducts from h >= 8 for all four widths; for M = 19 the intervals [14, 19(h-1)] and [14h, 19h] meet once h >= 4,
  so the shorter base is valid at b = 32.
- Lemma columns and Proposition bilinear are proved together (`mix_maximal`); deficit 0 is the I = J = 0 case of the
  pair construction rather than a separate Kronecker product; the sibling's `tensor_isMaximal` is not reused.
- Width-32 records: 11 pair and 1 double; Proposition extra is not formalized (not needed at b = 32).

## Result

Scope B complete: Theorem 2 (conditional on `KneserNormOne d`), Theorem 3 at (b, M) = (32, 19) (conditional on the
Kneser hypothesis for the forbidden ranks; existence part unconditional), and Theorem 1 (existence unconditional,
characterization conditional). Main job `lake build MaxDef` 13m55s.
