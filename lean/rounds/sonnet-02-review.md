# Round 2 review (orchestrator), 2026-12-15

Lane: same Sonnet 5.5 lane. Twelve commits 0b72eab..d56087c on `lean`; final run 49664317170 (success).

## Checked by the orchestrator

- `origin/main` unchanged at 77b915e; all 12 commits on `lean`, noreply identity.
- The statement of `forbidden` is unchanged from round 1 (`git diff 21f628d d56087c -- lean/MaxDef/Theorems.lean`
  changes only proof lines).
- `#print axioms` from the log of run 49664317170: `forbidden` uses only propext, Classical.choice, Quot.sound,
  as do `unit_rat`, `unit_int`, `Lattice.exists_basis`, `Lattice.dual_dual`, `Lattice.dual_inf`.
  `window32`, `global_exists`, `global` still use `sorryAx`.
- No `sorry`, `admit`, `native_decide` or `axiom` outside Theorems.lean and the probe directory.
  Two `set_option maxHeartbeats 1600000` (Lattice/Basis.lean, Lattice/Dual.lean): allowed, noted.
- The workflow has no `continue-on-error`; the probe runs in a separate job only for `[probe]` commits.

## Result

Theorem 2 (`forbidden`) is machine-checked, conditional on the hypothesis `KneserNormOne d`, by the paper's
lattice route; Lattice/ is 1397 lines. A cold statement-fidelity audit has been started.

## Speed test

Packed-Nat encoding with fuel recursion: chunk C0 of P0 in 16 s against 93 s (about 5.8x).
Projected P0 about 4.5 min; all five width-32 P about 15-17 min (extrapolated, not run).
The fast encoding has no soundness proof yet.

## Open for the owner

Whether to continue to `window32` (Scope B) or release Scope A.
