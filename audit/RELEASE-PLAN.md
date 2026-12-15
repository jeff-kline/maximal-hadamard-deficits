# Release plan: maximal-hadamard-deficits, version 1.0.0

State: ADMITTED (15 December 2026): tag v1.0.0 at 383d400, version DOI 10.5281/zenodo.25249135, site entry live. Earlier: CANDIDATE (15 December 2026), pushed to the GitHub repository jeff-kline/maximal-hadamard-deficits with the author's approval, private at first and public from 15 December 2026. P1 PARTIAL accepted by the author; pre-publication rescan clean (15 December 2026). Earlier: DRAFT (15 December 2026). Prose approved by the author (audit/approved-prose-2026-12-15.md), including the revised abstract after the Verheiden papers were read; reviews A–H returned (no error; fixes applied). The current gate record is `ADMISSION.md`; this plan is kept as the working record.

Standard: Jeff Kline, *A Public Standard for This Work*, version 0.4 (read 15 December 2026).
Predecessor (presentation model only): partial-hadamard-two-thirds v1.0.0, doi:10.5281/zenodo.25221567.
Inputs: `audit/inputs/` (copies of SRC files; hashes in `audit/inputs/SHA256SUMS`). SRC itself is read-only and outside git.

## Gates

| Gate | Status | Open items |
|---|---|---|
| P1 prior work and credit | PARTIAL, accepted | Verheiden 1978, 1979 and 1980 read and credited (audit/PRIOR-ART.md, audit/claims-verheiden.md). Still unread: Beder and Bulutoglu–Kaziska (previews only), Kneser 1957, Goldberger–Strassler, Manjhi; accepted by the author 15 December 2026. Rescan clean 15 December 2026 (audit/search/rescan-2026-12-15.tsv); repeat if the tag is later than 22 December 2026. |
| A1 claim and artifact consistency | PASS (candidate) | prose approved; reviews A–H done and dispositions recorded in audit/LEDGER.md |
| R1 release and stewardship | PENDING | reproduction from clean extractions passes (audit/reproduction.md); public visibility, tag, archive and DOI not yet authorized |

## Roles (model and effort as actually used)

| Role | Model | Effort | Status |
|---|---|---|---|
| Coordinator | Claude Opus 5.5 (this session) | high | active |
| F. Cold claims and citation audit | Claude Sonnet (in-session agent, fresh context) | medium | done: no error; fixes applied (audit/claims.md); G addendum (audit/claims-addendum.md) |
| Python port of the checker | Claude Sonnet (subagent) | medium (agent default) | done; acceptance tests passed; rerun by coordinator |
| A. Lattice examiner | Claude Opus 5.5 (in-session agent, fresh context, packet only) | high | done: VERIFIED (audit/lattice.md) |
| B. Construction proof examiner | Claude Opus 5.5 (in-session agent, fresh context) | high | done: VERIFIED, no must-fix (audit/constructions.md) |
| C. Certificate reproduction | Claude Sonnet (in-session agent) | medium | done: 73/73 reproduced (audit/certificates.md) |
| D. Priority search | Claude Sonnet (in-session agent) | medium | done: P1 PARTIAL recommended (audit/priority.md) |
| E. Known arrays | Claude Sonnet (in-session agent) | medium | done: no conflict (audit/known-arrays.md) |
| H. Verheiden credit check | Claude Sonnet (in-session agent, fresh context, with the three JCTA PDFs) | medium | done: mostly supported, six wording fixes applied (audit/claims-verheiden.md) |

## Obstacle

The step from an integral completion to a $\pm1$ completion. Verheiden, thesis (1978), p. 5: "In the case of Hadamard matrices, it is possible for the added integral elements to be other than +1 or −1, in fact it is possible for there to be an integral completion, but no (1,−1) completion at all"; p. 17 gives Hall's example. His seven-row theorem crosses this step by a case analysis, partly by computer (Theorem 4.4, cases r = 6, 7). Mark, `paper/sections/04-residual-lattices.tex`: "rational orthogonality, integrality and sign entries are different requirements … An $E_8$ explanation or an all-rank completion theorem is not established here"; `08-parity-lattices.tex`: "Real progress beyond parity requires controlling the short-vector problem."

Mechanism: the characteristic vector $ne_1$ and the vectors $\tfrac n2(e_j-e_1)$ make every norm-one vector of the unimodular lattice a $\pm1$ row, so any norm-one statement about unimodular lattices becomes a statement about sign rows.

## Reach

1. (Superseded 15 December 2026: Verheiden 1980, Theorem 3.2 already proves the seven-row theorem without a computer.) Verheiden's 1980 question (p. 344) whether further $\pm1$ rows can be added at deficits up to 12: Theorem 2 answers it at 9, 10 and 11. Status: proof in `audit/inputs/forbidden.md`, examination pending (A).
2. Verheiden's remark (thesis p. 11) that at r = 9, 10, 11, 13 at least 1, 2, 3, 1 columns can be taken integral: Theorem 2 gives the same counts for $\pm1$ rows. Same status.
3. Candidate, not in the draft: for a maximal array of deficit 8, the complementary lattice $K$ has no norm-one vector, so by the rank-8 classification $K\cong E_8$; this speaks to Mark's "$E_8$ explanation" lead. Follows from Steps 1–5 plus the rank-8 classification; unexamined. Author decides whether to add it.

## Access log (P1)

| Date (UTC) | Source | Request | Result |
|---|---|---|---|
| 2026-12-15 | Verheiden thesis, thesis.caltech.edu/2899/01/Verheiden_ep_1978.pdf | direct download | 200, 48-page scan, no text layer; read visually by the coordinator: PDF pp. 1–37 and 44–48 (printed pp. i–33, 41–45); PDF pp. 38–43 (appendix tables, printed pp. 35–40) not inspected |
| 2026-12-15 | Elkies 1995, MRL 2 643–651 (intlpress archive PDF) | direct download | 200; pp. 643–646 read from the text layer |
| 2026-12-15 | Verheiden 1980, doi:10.1016/0097-3165(80)90028-X | Crossref metadata | title *Integral and rational completions of Hadamard matrices*, JCTA 29(3) 336–345; Elsevier open-archive user license listed |
| 2026-12-15 | Verheiden 1980 | publisher text-mining link from Crossref (api.elsevier.com, text/plain) | HTTP 400, needs an API key; full text not read by this route (later read from the author-supplied PDF, 15 December 2026) |
| 2026-12-15 | Kneser 1957 | Crossref | Arch. Math. 8 241–250, doi:10.1007/BF01898782; full text not read |

Preflight (per the handoff) reported HTTP 403 on a direct ScienceDirect PDF request for the 1980 article. A browser-identified retry was not made.

## GitHub searches by the coordinator (15 December 2026)

Logged in `audit/search/github-2026-12-15.tsv`. Code: `Verheiden Hadamard` (0), `Verheiden completion` (1, unrelated use), `Verheiden` (50, unrelated surname uses), `"maximal partial Hadamard"` (0), `"partial Hadamard" maximal deficit` (0), `"partial Hadamard" unimodular` (0), `"partial Hadamard" lattice characteristic` (0), `Beder Hadamard` (0), `Bulutoglu Kaziska` (0), `"row-Hadamard"` (0), `Hadamard completion unimodular lattice` (0), `"Hadamard" "maximal" "deficit"` (0), `hadamard "n-7" rows extend` (0), `"extendable" "partial Hadamard"` (0). Repositories: `partial hadamard` (5: counting formalizations, the predecessor), `hadamard completion` (1: L-iet/HadamardCompletionTheory), `maximal hadamard` (0), `hadamard deficit` (0). A first batch of phrase queries was malformed (escaped quotes) and is superseded by the rerun above.

Closest GitHub work: Mark, L-iet/HadamardCompletionTheory (pushed 2026-11-27). Sections 4 and 8 discuss lattices: a parity congruence $C_f\equiv d \pmod 8$, a saturated-lattice alternative (all-odd integer kernel vector), a maximal 12×24 frame (deficit 12, certified), the 4×12 repeated-column example, and the statement that an $E_8$ explanation is not established. No unimodular characteristic-vector argument and no exclusion of deficits 9–13.

## Leads for the known-arrays review (E)

- The predecessor's PRIOR-ART.md mentions "five rows at length twelve" as a maximal example in a Waikato thesis. Deficit 7 would contradict Verheiden's theorem and Theorem 2: check what the source states.
- Hall's 4×12 (Verheiden thesis (4.1)), Mark 12×24 and 16×24, Diakin 28×36, predecessor 18×32, Bulutoglu–Kaziska 13×32 and table, Craigen et al. $2^t\times2^ts$.

## Notes for the certificate review (C)

The port's report: each record's P is checked for orthogonality and for P[0]=0, P[1]=t−1, but not tied to the width's basis; the 2^53 bound in the bilinear check is argued, not asserted; the consecutive-pair check is reached only when coverage holds. None of these is a gap in the argument as read (the pair test needs P common to the two arrays, which holds by construction), but C should judge.
