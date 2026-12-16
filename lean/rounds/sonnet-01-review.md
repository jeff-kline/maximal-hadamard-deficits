# Round 1 review (orchestrator), 2026-12-15

Lane: one Sonnet 5.5 prover lane. Commits 2bd7175, f2c7913, f85f868, 21f628d on `lean`.
CI runs 49641014298, 49642301574, 49646617787, 49647330892.

## Checked by the orchestrator

- `origin/main` unchanged at 77b915e; no tag other than v1.0.0; all four commits on `lean` only, noreply identity.
- No `sorry`, `admit`, `native_decide` or `axiom` outside `lean/MaxDef/Theorems.lean`.
- `#print axioms` from the log of run 49647330892: `dot_self_sign`, `kneserNormOne_one`,
  `isHadamardOrder_one` use only propext, Classical.choice, Quot.sound; `forbidden`, `window32`,
  `global_exists`, `global` add `sorryAx`, as expected for statement-only bodies.
- Statements match the round-1 specification; d <= 19h in `window32` is the paper's "at most Mh" with M = 19.
  The 4 | n in `IsMaxPH` is harmless at b = 32 (lengths 32h).

## Probe result

- The width-32 completeness search does not fit CI as written: about 325 nodes/s in the kernel;
  P0 (508k nodes) needs about 26 min; all five P at width 32 an estimated 90-100 min (extrapolated, P2-P4 not measured).
- Probe chunk modules C0-C4 built; C5-C7 and `Probe.lean` (`vP_complete`) were never built and are unverified.
- The probe steps are `continue-on-error`, so runs 2-4 report success although the probe did not finish.
  Before any release these steps must be strict or removed.

## Disposition

Scope B needs a faster completeness search before it is affordable. Decision returned to the owner.
Kneser hypothesis check committed as `audit/kneser-hypothesis-check.md`.
