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

## Verheiden's journal papers, read 15 December 2026 (PDFs supplied by the author)

- **JCTA 25 (1978) 267–276** (SHA-256 of the supplied PDF `e9109c68…`): Section 3, Theorem 3.6, completion for $r\le7$ with a computer step; "counterexamples exist (see [1]) to show that the completion of the last seven rows is the most that could possibly be expected in general".
- **JCTA 27 (1979) 198–212, "… II"** (`9c857a10…`): general rational completions $YY^{\mathsf T}=B$ and power-of-two denominators (Theorems 2.1–2.3), Corollaries 2.4 ($r\le7$ integral) and 2.5 ($r\le16$ half-integral) via Kneser; p. 205, the remark that for $r=9,10,11,13$, $1,2,3,1$ columns may be taken integral (journal form of thesis p. 11); Section 3 on symmetric designs. No statement about adding a $\pm1$ row.
- **JCTA 29 (1980) 336–345, "Integral and rational completions of Hadamard matrices"** (`924b6d05…`): Theorem 3.1, a rational completion with $2^eY$ integral and each added row of one parity; **Theorem 3.2, Hadamard completion for $r\le7$ without a computer** (parity, Corollary 2.2, a $4\times4$ Hadamard transform for even rows); Theorems 3.7–3.9, integral completions for $r\le12$; p. 344, the question "whether the above-determined integral completion for $r\le12$ can be improved to a Hadamard completion or at least whether further $\pm1$ rows may be added on", Hall's $4n=12$, $r=8$ example, and **a maximal $12\times24$ array (3.30), deficit 12**, "a computer search … shows" maximality. The coordinator decoded (3.30) from the page image and checked it: 12 orthogonal rows, no orthogonal sign row among all $2^{24}$; control (11 rows) has 24.

Consequences for credit: the computer-free proof of the seven-row theorem is Verheiden's (1980); the first known maximal set of deficit 12 is Verheiden's (1980), before Mark's; Theorem 2 answers Verheiden's 1980 question at deficits 9, 10 and 11 (Kolpakov answered it earlier; see the section on his repository below). Not found in the three papers: a $\pm1$ row at deficits 9, 10, 11 or 13; the characteristic-vector lemma; any deficit set over all lengths.

## Sources not obtained

Automated requests failed for these; a failed request does not establish a paywall. Crossref lists an Elsevier open-archive license for both Verheiden JCTA papers, so they may be freely readable in a browser.

| Source | Why it matters | Attempt |
|---|---|---|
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
| Deficits 1–7: completion to a Hadamard matrix | Hall ($\le4$), Verheiden ($\le7$: 1978 partly by computer; 1980 Theorem 3.2 without) | Theorem 2 iterated; the lattice proof is Kolpakov's (2026, see below). Credited, not new |
| Deficits 9, 10, 11, 13: integral columns of a rational completion | Verheiden, thesis p. 11 and 1979 p. 205 (remark at all four); 1980 Theorem 3.9 (a complete integral completion for $r\le12$) | Credited |
| Deficits 9, 10, 11, 13: a further $\pm1$ row | 9, 10, 11: Kolpakov, `butson_towers` commit 640bcc4 (4 December 2026), with at least $c-8$ further rows; 13: not found (his repository at 640bcc4, 6e57f67 and 1ce1912 searched). Verheiden 1980, p. 344, asks the question | credited to Kolpakov at 9, 10, 11; Theorem 2 at 13 stated as not found (corrected 15 December 2026) |
| Integral-to-$\pm1$ step via the characteristic vector $ne_1$ | not found; nearest: Verheiden 1980 Theorem 3.1 (parity normalization of a whole completion, valid at every $r$, giving $\pm1$ rows where the completion is integral, $r\le7$) and Mark's mod-8 congruence | Kolpakov (2026): the projected columns are characteristic in $M=\Lambda+(U\cap\Lambda^*)$ and its vectors of norm one are $\pm1$ rows. Credited to Kolpakov (corrected 15 December 2026); Verheiden and Mark credited |
| Deficit set $\{8,12\}\cup\{14,15,\dots\}$ (Theorem 1), Theorem 3, bilinear test, two-block lift | not found | stated as not found |
| Tensoring lemma | Bulutoglu–Kaziska | credited |
| Known deficits 8, 12, 14, 19, $2^t(s-1)$ | Hall, Verheiden (12, 1980), Mark, Kline, Bulutoglu–Kaziska, Craigen et al. | credited; consistency with Theorem 2 checked by review E |

## Recommendation

P1 PARTIAL. The Verheiden papers are now read; the author reports Bulutoglu–Kaziska and Beder unavailable (15 December 2026). If they remain unread, tagging needs the author's explicit acceptance of this partial state; an earlier release's acceptance does not carry over.

Author's decision, 15 December 2026: P1 PARTIAL accepted for this release (Beder, Bulutoglu–Kaziska, Kneser, Goldberger–Strassler and Manjhi unread). A rescan within 7 days before any tag remains required.

## Pre-publication rescan, 15 December 2026

Run by the root agent at about 14:00 UTC, before any public step; query log in `audit/search/rescan-2026-12-15.tsv`. Coverage: 12 GitHub code queries and 4 repository queries; 5 arXiv API queries, newest first (one first hit a rate limit and succeeded on retry); the Hexagon all-submissions RSS feed and the complete December listing (2291 works, 2612.00001 to 2612.02361, titles screened with two keyword sets); aiXiv's documented search API, 6 queries; the AIRR monthly archives for August to December 2026 (289 papers; its search page renders in the browser and returned nothing to a plain request, so it is logged NOT PERFORMED); the Zenodo records API, query "partial Hadamard" (14 records); OpenAlex lists of works citing Verheiden 1978 and 1980, Beder, Bulutoglu–Kaziska and Craigen et al.

Result: **no new prior work and no conflict.** Every hit was screened by title and, where the title left doubt, by abstract or source:

- Diakin, hexagon:2612.00559 (aiXiv 2612.02489), the only hit for "Verheiden" on aiXiv: already cited; its maximal $28\times36$ array was checked by review E.
- Counting papers on partial Hadamard matrices (Eriksson, AIRR ARR-2026-79SY4NJKH18HF8DW and `lluiseriksson/partial-hadamard-quadratic-c23c`; Banica, hexagon:2612.00499 and `teobanica/041`; Davis, arXiv:2603.30013): asymptotic counts, no maximality or deficit statement (source text grepped).
- Zenodo 10.5281/zenodo.23846437 (completion for matrices with entries $\pm1,\pm i$), aiXiv 2611.03103 (Gram-defect repair), aiXiv 2610.01270 (mutually unbiased bases), hexagon:2612.00634 (maximal orthogonal partial Latin squares): different objects.
- Manjhi, *Embedding into Hadamard matrices* (2025), the only post-2023 work citing both Verheiden 1978 and Bulutoglu–Kaziska: its public abstract treats embedding $J_n$, doubling and circulant partial Hadamard matrices of row sum 2 and 4, with no deficit or maximality statement. Its full text remains unread.
- Kharaghani, Suda and Khobragade, arXiv:2312.12035 (embeddable partial Hadamard matrices and projective planes): an embeddability equivalence, no deficit set.

Two notes on method. The Zenodo records API sits under a path that `zenodo.org/robots.txt` disallows for crawlers; it is Zenodo's documented public API and one query was made. Review D's earlier use of Hexagon's `/api/query` was on a path that `hexagonmath.org/robots.txt` disallows; this rescan used only the RSS feed and the `/list` pages, which are allowed.

P1 stays PARTIAL as accepted by the author; the rescan adds no unread anchor.

## Kolpakov's repository, read 15 December 2026 (added by the credit correction)

`sashakolpakov/butson_towers`, public, created 24 November 2026. The file `theory/proofs/theta_lattice_completion.md` holds, from commit 640bcc4 (4 December 2026, "Release 0.2.0 with three Hadamard manuscripts") on, the sections "A unimodular lattice containing the projected columns" (lines 347–415 at 6e57f67) and "Eight to eleven missing rows" (lines 417–450). They give: rows of quaternion blocks from four squares, reflections to match the given rows; $\Lambda=YD_n/2$ with every projected column $y_j$ characteristic; $M=\Lambda+(U\cap\Lambda^*)$ unimodular by the dual-of-a-sum identity; vectors of norm one in $M$ give $\pm1$ rows orthogonal to the rows; at $c\le7$ a full completion (Hall, Verheiden credited); at $c=8$ a full completion when the column products are not constant; at $c=9,10,11$ at least $c-8$ orthogonal units, so the rows extend to $n-8$ rows. Lines 496–520 (at 640bcc4) add maximal sets of deficit 8 at every order $12\cdot2^a$ by doubling $[H\ H;\ A\ {-A}]$, and show that the count $c-8$ is sharp at arbitrarily large orders by omitting top rows; he states that such a prefix at every sufficiently large order remains open. Paper I's Section 5 gives the same sharpness at the lengths of Theorem 3 and at deficit 13; credited. Author name: `pyproject.toml` gives Alexander Kolpakov, LICENSE gives Sasha Kolpakov; cited as A. Kolpakov. Rank 12 and deficit 13 do not appear in this file or elsewhere in the repository at 640bcc4, 6e57f67 or 1ce1912 (searched for "c=12", "c=13", "rank twelve/thirteen", $D_{12}$, "odd unimodular"; the hits concern other problems). A local clone at 6e57f67 had been in the project workspace since the 9 December ingredient sweep (`reviews/ingredient-sweep-2026-12-09/priority/clones/butson_towers`); the Paper I prior-art search did not search it. This is the cause of the credit error.

### Where it appears and how it was found (16 December 2026)

- The argument is in a proof note, `theory/proofs/theta_lattice_completion.md`, inside a repository that also holds three manuscripts, search code, certificates and a Lean formalization.
- It is not in his three Hexagon preprints (2611.01070, 2611.01381, 2612.00445). The LaTeX sources of all three at `main` (1ce1912, 10 December 2026) contain none of "unimodular", "characteristic vector", "Kneser" or "deficit".
- The repository has no GitHub releases and no DOI.
- GitHub code search, 16 December 2026, returned no copy of the note for "unimodular lattice partial hadamard", "characteristic vector hadamard row", "Kneser unimodular hadamard" or "theta lattice completion"; "maximal partial hadamard" returned two unrelated files ([log](search/github-2026-12-16.tsv)).
- We found it in the local clone at 6e57f67 described above, downloaded on 9 December 2026 for an earlier review.

The note falls outside the search scope of the [research standard](https://jeff-kline.github.io/posts/research-program/index.html#credit-title) (version 1.0, 16 December 2026): papers and preprints, and repositories or archives devoted to a result that logged searches can find. Results found elsewhere are credited, with where they appear and how they were found, as here.
