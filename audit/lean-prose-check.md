# Lean prose check, version 1.1.0 candidate

Date: 2026-12-15. Auditor: process-separated AI, Claude Opus 5.5, cold context. Commit 08d5ac2 (branch `v1.1.0-prep`).

Method: read the Lean sources, generator, Makefile, workflow and paper; Lean was not run (axiom output and build time not observed). Paper environment order: Thm 1-3, Lemmas 4-8, Cor 9 iterate, Lemma 10 columns, Prop 11 bilinear, Lemma 12 lift, Prop 13 extra, Prop 14 (lengths 20h/24h); the README numbers match.

Grep over `lean/MaxDef/`, `lean/MaxDef.lean`, `lean/MaxDefAudit.lean`: no `sorry`, `admit`, `native_decide` or `axiom` declaration (the word `axiom` appears only in `#print axioms`). No `lean/ALLOW_SORRY`.

## Table

| Location | Sentence or clause | Verdict | Lean evidence |
|---|---|---|---|
| main.tex abstract | "Lean~4 checks the results over all lengths …" | OVERSTATED | The abstract's results over all lengths include "at least 1, 2, 3 and 1 further rows can always be added" (Cor 9). No Lean declaration iterates `forbidden`, and Cor 9 is on the not-formalized list. |
| main.tex abstract | "… and at lengths $32h$, with the classification … as a hypothesis wherever it is used" | SUPPORTED | `window32` (hK), `window32_exists` (no hK). |
| main.tex ¶ | formalization "of Theorems 1 and 2, and of Theorem 3 for (32,19)" | SUPPORTED | `global`, `global_exists`, `forbidden`, `window32` (Theorems.lean). |
| main.tex ¶ | Gram-matrix hypothesis sentence | SUPPORTED | Matches `KneserNormOne r` exactly: `G.IsSymm`, `G.det = 1`, `0 < v ⬝ᵥ G *ᵥ v` for all integer v ≠ 0, conclusion `∃ v, v ⬝ᵥ G *ᵥ v = 1`. |
| main.tex ¶ | Thm 2 at d assumes r = d; Thm 3 (b=32) and first statement of Thm 1 assume all r in {1..7,9,10,11,13} | SUPPORTED | `forbidden (hK : KneserNormOne d)`; `window32`, `global (hK : ∀ r ∈ forbiddenSet, KneserNormOne r)`; `forbiddenSet = {1,…,7,9,10,11,13}`. |
| main.tex ¶ | existence statements checked without it (0, 8, 12, 14..19h at 32h; 8, 12, d≥14 at 2^k for large k) | SUPPORTED | `window32_exists (hh) (hd)`, `global_exists (hd)`: neither takes hK. |
| main.tex ¶ | lattice proof with U, L, M, K and self-duality of M | SUPPORTED | `Ulat`, `Llat`, `Mlat`, `Klat`, `Mlat_dual`, `Mlat_unit`, `ambient_family`. |
| main.tex ¶ | "shows that K is unimodular by exhibiting a basis whose Gram matrix has determinant 1" | SUPPORTED (wording) | `Klat_basis` (basis exists, not constructed explicitly), `gram_det_one` (G·W = 1 over ℤ, det > 0). "Exhibiting" suggests an explicit basis. |
| main.tex ¶ | Lemma 10, Prop 11, Lemma 12 "proved for block width b=32 and any Hadamard matrix of order h" | OVERSTATED (minor) | `mix_maximal` (0 < h, H·Hᵀ = h·1, width `Fin 32`) contains Lemma 10 as an internal step (`hPx`), not a stated lemma. Prop 11 is proved only for an **integer** T (`T : ℕ → ℕ → ℤ` in `Fq`, `PairData`); the paper's Prop 11 allows a real T. `lift_occurs`/`double_occurs` need h ≥ 2, as in the paper. |
| main.tex ¶ | twelve records, eleven pair and one double, checked by kernel evaluation | SUPPORTED | `Rec0`-`Rec10` (`PairData`), `Rec11` (`DoubleData`); `orthA/orthB/posV/hmax/orthC/CP` by `decide +kernel`. |
| main.tex ¶ | V(P) of five distinct arrays "enumerated by a search whose correctness is proved in Lean" | SUPPORTED | P0-P4; `go` run by `decide +kernel` in chunks; `go_sound`, `complete_of_go` (completeness up to sign), `Vvalid`/`Vset_valid_of` (each listed vector lies in V(P)). The lists V are generated outside Lean and checked, not output by the search. |
| main.tex ¶ | coverage checked at h = 1, 2, 4, induction to h ≥ 5, "since 19(h−1)+1 ≥ 14h once h ≥ 4" | SUPPORTED | `base1`, `base2`, `base4`, `cover_ge4` (`Nat.le_induction` from 4), `inS_top`. 19(h−1)+1 ≥ 14h ⇔ h ≥ 18/5, so it holds for h ≥ 4. |
| main.tex ¶ | Hadamard order is 1, 2 or a multiple of 4 | SUPPORTED | `hadamard_order_cases`. |
| main.tex ¶ | not-formalized list | SUPPORTED | No declarations for widths ≠ 32, extra records, iteration or Section 5. Nothing formalized is listed as not. General-b Lemmas 10-12 and induction are excluded only implicitly ("for b = 32"). |
| main.tex ¶ | script regenerates the Lean data from `code/expanded.json` | SUPPORTED (incomplete) | `gen_width32.py` also reads `lean/tools/pruning-rows.json`; `Cover.lean` (`pairList`) is hand-written, tied to the records by `pairOK_all`. |
| README bullet | Lean checks Thms 1, 2, Thm 3 at 32h, hypothesis wherever the paper uses it; existence at 32h, 2^k without it; twelve records in kernel; rest on paper | SUPPORTED | As above. |
| README ¶ | "positive definite on integer vectors takes the value 1 at some integer vector" | MISDESCRIBED (wording) | `KneserNormOne` concerns the value of the form vᵀGv; the sentence says the matrix "takes the value 1". |
| README ¶ | "Lemma 10, Proposition 11 and Lemma 12 are proved for block width b=32 and any Hadamard matrix of order h" | OVERSTATED (minor) | Same as the paper: integer T only. |
| README ¶ | records, V(P) search, coverage, Hadamard orders, not-formalized list, generator, `make lean` | SUPPORTED | As above; Prop 14 = lengths 20h/24h, Prop 13 = extra, Cor 9 = iterate. |
| README table | five Lean-bearing rows and the Cor 9/Section 5 row | SUPPORTED | "existence without hypotheses" means without hK; `global_exists` still assumes the form of d. Prop 13 is absent from the table. |
| VERIFICATION | `make lean` regenerates/checks data, builds, prints axioms | SUPPORTED | Makefile target `lean`: `gen_width32.py --check` (exit 1 on mismatch), `lake exe cache get`, `lake build MaxDef`, `lake env lean MaxDefAudit.lean`. It prints the axioms but does not test them; the CI job does (awk filter). |
| VERIFICATION | only propext, Classical.choice, Quot.sound; no sorry/native_decide/axiom; decide +kernel | SUPPORTED (axioms not observed) | The grep confirms the second clause. I did not run Lean, so I did not see the axiom output. |
| VERIFICATION | "about 15 minutes on a GitHub runner …" | NOT MEASURED | Plausible: the workflow has a 30-minute timeout and `time lake build`. I cannot measure it; the release record should cite the run. |
| VERIFICATION | CI on pushes to `main` or `lean` changing `lean/` or `code/expanded.json` | SUPPORTED | `lean.yml` also triggers on its own changes and on manual dispatch. It does not run on `v1.1.0-prep`. |
| VERIFICATION | "The two verifiers concern the finite data … are proved in the paper." | UNDERSTATED (stale) | Still true, but `forbidden_lattice`, `mix_maximal`, `pair_occurs`, `lift_occurs` and `cover_ge4` now also check these at width 32 (the tensoring lemma is not stated separately). |
| CORRECTIONS 1.1.0 | adds formalization … "with the classification … as a hypothesis" … "No theorem or proof changed" | SUPPORTED | `git diff v1.0.0` on main.tex changes only the version, one abstract sentence and the new paragraph. The line omits that the existence parts are unconditional and that VERIFICATION.md changed. |
| ADMISSION 1.1.0 ¶ | scope sentence | SUPPORTED | As for CORRECTIONS. |
| ADMISSION table A1 | "its three notes are applied (… the unused hypothesis recorded)" | OVERSTATED | `audit/lean-statement-fidelity.md` has four numbered notes. The unused `hd` of `forbidden` is recorded only in that review: neither the `forbidden` docstring nor any reader-facing text mentions it. |

## Required fixes

1. **Abstract (main.tex).** Replace "Lean~4 checks the results over all lengths and at lengths $32h$, with …" with: "Lean~4 checks the deficits over all lengths, the existence of one further row at deficits 1 to 7, 9, 10, 11 and 13, and the deficits at lengths $32h$, with the classification of unimodular lattices as a hypothesis wherever it is used." The alternative is to formalize Cor 9 (iterate `forbidden`) and drop it from the not-formalized lists.
2. **Prop 11 scope (main.tex ¶ and README ¶).** After "Proposition 11" add "(with an integer matrix $T$)". For example: "Lemma 10, Proposition 11 with an integer matrix $T$, and Lemma 12 are proved for block width $b=32$ …".
3. **README Gram wording.** Replace "… that is positive definite on integer vectors takes the value 1 at some integer vector" with "… with $v^{\mathsf T}Gv>0$ for every nonzero integer vector $v$ has $v^{\mathsf T}Gv=1$ for some integer vector $v$".
4. **ADMISSION A1.** Replace "its three notes are applied (…)" with "notes 1 and 3 are applied (the Kneser hypothesis is named in every description; the `global` docstring names both sentences of Theorem 1); note 2, the unused hypothesis `hd` of `forbidden`, is recorded in the review only". The alternative is to note it in the `forbidden` docstring, which changes the Lean source and needs a rebuild.

## Optional suggestions

- VERIFICATION.md: after "are proved in the paper", add "; at block width 32 they are also checked in Lean (see below), Theorem 2 with the classification as a hypothesis". The paper's sentence "the general arguments are the proofs above" could get the same clause.
- main.tex ¶: write "by proving that the Gram matrix of a basis of $K$ has determinant 1" instead of "exhibiting".
- main.tex ¶ / README: "regenerates the Lean data from `code/expanded.json` and a list of pruning rows".
- Describe V(P) as "listed by the generator and certified complete by a search run in Lean's kernel, whose soundness is proved in Lean".
- README table: add Prop 13 to the last row ("Proposition 13, Corollary 9 and Section 5"), and say "without the hypothesis" instead of "without hypotheses".

Verdict: PASS WITH FIXES

## Coordinator disposition (2026-12-15)

Required fixes 1–4 applied: the abstract sentence now reads "Lean~4 checks the list of deficits, a first further row at deficits 9, 10, 11 and 13, and the lengths $32h$, with the classification of unimodular lattices as a hypothesis wherever it is used." (Corollary 9 stays unformalized); Proposition 11 is described "with an integer matrix $T$" in the paper and README; the README states the hypothesis with $v^{\mathsf T}Gv$; the ADMISSION A1 cell names notes 1 and 3 as applied and note 2 as recorded in the review only. Optional suggestions applied: the VERIFICATION.md and Section 6 sentences on the verifiers now say the general arguments are also checked in Lean at width 32; "proving that the Gram matrix of a basis of $K$ has determinant 1"; the generator's second input is named; the $\mathcal V(P)$ lists are "certified complete by a search"; the README table adds Proposition 13 and says "without the hypothesis". The build-time figure stays "about", to be replaced by the measured time of the CI run on the release commit. The changed sentences receive their own cold check before the author sees them.

## Second cold check (2026-12-15)

A further cold check (Claude Sonnet, fresh context) of the sentences changed between 08d5ac2 and 1410aee found no overstatement (Verdict: PASS WITH FIXES, clarity only). Applied: the abstract sentence now reads "Lean~4 checks the positive deficits over all lengths, the first further row at deficits 9, 10, 11 and 13, and the deficits at lengths $32h$, with the classification of unimodular lattices as a hypothesis wherever it is used."; the sentences on the verifiers in Section 6 and VERIFICATION.md say that Lean checks the lattice proof and, at width 32, the other arguments.

## Author's choice (2026-12-15)

The author chose the shorter abstract sentence: "... and the deficits at lengths $32h$, assuming the lattice classification where needed." It replaces the checked clause "with the classification of unimodular lattices as a hypothesis wherever it is used" by an equivalent one; "where needed" keeps the existence statements (`window32_exists`, `global_exists`) free of the hypothesis, as in the Lean source.
