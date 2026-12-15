# Prior work and credit (P1)

Bounded record, 15 December 2026. Novelty statements are limited to the sources listed as read. A source that could not be read is named and counts as no evidence either way.

## Sources read in full or in the parts stated

- **Verheiden, PhD thesis, Caltech 1978** (scan, read by the coordinator): pp. i–33 and 41–45; appendix tables (pp. 35–40) not inspected. Abstract; p. 2 (Sections 1, 2 and 5 drawn from the two JCTA papers); p. 5 (an integral completion need not be a $\pm1$ completion); Cor. 2.4 (integral completion of at most 7 rows, via Kneser); Cor. 2.5 (half-integral completion of at most 16 rows); remark p. 11 ($r=9,10,11,13$ give $1,2,3,1$ integral columns); p. 17, Hall's $4\times12$ example (4.1); Theorems 4.4–4.5 ($\pm1$ completion for $r\le7$, computer for $r=6,7$).
- **Verheiden, JCTA 25 (1978) 267–276**: full text read on 14 December 2026 for the predecessor release (supplied by the author; record in that release's `audit/PRIOR-ART.md`): Theorem 3.6 ($r\le7$, cases 5–7 by computer), Theorem 3.1 (Hall, $r\le4$). Not re-read in this session.
- **Elkies, Math. Res. Lett. 2 (1995) 643–651**, pp. 643–646: characterization of $\mathbb Z^n$ by short characteristic vectors; p. 646, every unimodular lattice of rank below 12 is $\mathbb Z^n$ or $\mathbb Z^{n-8}\oplus E_8$. No statement about Hadamard matrices.
- **Mark, `L-iet/HadamardCompletionTheory`** (GitHub, default branch read 15 December 2026; README, `RESULTS.md`, `LatticeChallenge.lean` outline, paper Sections 4 and 8, and a grep of all paper sections for *unimodular*, *characteristic vector*, *Kneser*, *Verheiden*, *seven-row*): maximal $12\times24$ and $16\times24$ arrays; Section 4, Proposition "Eight missing rows can already be fatal" ($K\otimes\mathbf 1_s$, the $4\times12$ example, credited there to Verheiden's thesis), and the open route "classify the residual Gram forms and identify additional structure permitting sign factorizations at rank eight and beyond … An $E_8$ explanation or an all-rank completion theorem is not established here"; Section 8, Proposition "The first possible parity deficit is eight" ($C_f\equiv d\pmod 8$ for odd-sum witnesses when $4\mid N$, so parity witnesses cannot certify maximality for $d\le7$; "This congruence alone does not prove the classical seven-row completion theorem") and Theorem "Saturated-lattice alternative" (either the row space contains an integer vector of odd coordinate sum, or its orthogonal complement contains an all-odd integer vector, which "does not assert a sign vector exists"). Credited in the paper (Section 1) and README. No unimodular characteristic-vector argument, no use of the classification, and no deficit set.
- **Diakin, hexagon:2612.00559v1**: maximal $28\times36$ array (checked exactly by review E); uses Verheiden's seven-row theorem; no deficit set.
- **Craigen–Faucher–Low–Wares, LAA 439 (2013)**: full text read for the predecessor release; this session relies on that record and on review E's own proof of the $K\otimes\mathbf 1_s$ family.
- **Kline, doi:10.5281/zenodo.25221567** (predecessor): maximal $18\times32$ array; sizes of maximal sets near $n$ at large multiples of four.

## Sources not obtained

Automated requests failed for these; a failed request does not establish a paywall. Crossref lists an Elsevier open-archive license for both Verheiden JCTA papers, so they may be freely readable in a browser.

| Source | Why it matters | Attempt |
|---|---|---|
| Verheiden, JCTA 27 (1979) 198–212, "… II" (doi:10.1016/0097-3165(79)90046-3) | Thesis Sections 1, 2, 5 are drawn from it; zbMATH keywords "unimodular matrices, indecomposable forms"; likeliest journal home of the p. 11 remark | ScienceDirect 403 (review D); metadata only |
| Verheiden, JCTA 29 (1980) 336–345, "Integral and rational completions of Hadamard matrices" | Same subject | Elsevier API 400 (needs key); ScienceDirect 403 |
| Beder, JSPI 72 (1998) 7–14, and erratum JSPI 84 (2000) 343 | Poses the question; tables | 403; previews only (predecessor) |
| Bulutoglu–Kaziska, JSPI 139 (2009) 3381–3383 | $13\times32$ array, table for $n\le64$, tensoring lemma | 403; preview only (predecessor) |
| Kneser, Arch. Math. 8 (1957) 241–250 | Classification used as external input | paywall; attribution supported by Verheiden's thesis (Cor. 2.4), Elkies p. 645 and SPLAG Ch. 16 (pp. 406–420 per Crossref; table number not seen) |
| Goldberger–Strassler, J. Algebraic Combin. 55 (2021) 217–244 | LLL completion of half-Hadamard matrices; cites Verheiden, Beder, Bulutoglu–Kaziska | paywall; no arXiv copy found |
| Manjhi, Indian J. Pure Appl. Math. 56 (2025) 1110–1116, "Embedding into Hadamard matrices" | cites Verheiden | paywall |
| Hall (1977), Vijayan (1976), Christou–Mitrouli–Seberry (2018) | completion background | not obtained |

## Searches

- GitHub code and repository search by the coordinator: `audit/search/github-2026-12-15.tsv` (24 rows, rate-limited queries rerun).
- Review D (`audit/priority.md`): 20 arXiv queries, Zenodo, aiXiv, Hexagon, ten further GitHub queries, Crossref, zbMATH API, OpenAlex and Semantic Scholar citing graphs of Verheiden 1978 (26 citing works), Beder 1998 (15) and Bulutoglu–Kaziska 2009 (8). Failed requests are logged there as NOT PERFORMED.

## Comparison

| Statement | Earlier source | This paper |
|---|---|---|
| Deficits 1–7: completion to a Hadamard matrix | Hall ($\le4$), Verheiden ($\le7$, partly by computer) | Theorem 2 iterated; proof without computer search. Credited, not new |
| Deficits 9, 10, 11, 13: integral columns of a rational completion | Verheiden, thesis p. 11 | Credited |
| Deficits 9, 10, 11, 13: a further $\pm1$ row | not found in the sources read | stated as not found; the 1979 and 1980 papers unread |
| Integral-to-$\pm1$ step via the characteristic vector $ne_1$ | not found; nearest: Mark's mod-8 parity congruence and all-odd integer vector (no sign vector) | stated as not found; Mark credited |
| Deficit set $\{8,12\}\cup\{14,15,\dots\}$ (Theorem 1), Theorem 3, bilinear test, two-block lift | not found | stated as not found |
| Tensoring lemma | Bulutoglu–Kaziska | credited |
| Known deficits 8, 12, 14, 19, $2^t(s-1)$ | Hall, Mark, Kline, Bulutoglu–Kaziska, Craigen et al. | credited; consistency with Theorem 2 checked by review E |

## Recommendation

P1 PARTIAL. The author has been asked for the 1979 and 1980 Verheiden papers, Bulutoglu–Kaziska and Beder. If they remain unread, tagging needs the author's explicit acceptance of this partial state; an earlier release's acceptance does not carry over.
