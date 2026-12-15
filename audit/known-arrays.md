# Known maximal arrays

**NO CONFLICT FOUND (consistency only).** Every maximal array I could locate and check has n divisible by 4 and a deficit outside {1-7, 9, 10, 11, 13}, or is not a valid orthogonal array at all. Consistency proves nothing about Theorem 2. It shows only that these known examples do not contradict it. The Bulutoglu-Kaziska table, the Beder 1998 tables and the Craigen-Faucher-Low-Wares (CFLW) full text were NOT accessible. The "no conflict" verdict therefore covers only the sources listed as checked.

Review type: process-separated AI review, not peer review. Read-only apart from this file. I did not read the draft paper, README or other audit reports of the new repository. Scratch files are under `<session scratchpad>/exam-E/`.

## Table of arrays

"Own exact check" means a meet-in-the-middle count of all ±1 vectors orthogonal to every row (script `mim.py`). A count of 0 means the array is maximal. Positive controls were run, e.g. deleting one row gives count 2, the deleted row and its negative. In the table, mk is `mark_check.py` and ct is `ctrl_18x32.py`.

| Reference | Location | m x n | Deficit | Property established | Evidence | Consistent with Thm 2? |
|---|---|---|---|---|---|---|
| Hall, via Verheiden 1978 Caltech thesis | p.17 eq (4.1) (PDF page 20 of the scan); text on p.17-18 | 4 x 12 | 8 | **Maximal.** The thesis says only "they do not have a Hadamard completion" and shows that no ±1 vector is orthogonal to the sum of the four rows, which is 4(1,1,1,0,...,0). That is the maximality argument. | Argument read visually. Own exact check: Gram = 12I, 0 orthogonal sign rows (`mim.py`, 0.0 s). | Yes (deficit 8). |
| Same | same | (same) | | The thesis wording alone establishes "not completable". Maximality follows from the displayed sum identity, since x.(1,1,1,0,...,0) = x1+x2+x3 is odd. | | |
| Bulutoglu-Kaziska 2009 | 13 x 32 example | 13 x 32 | 19 | Maximal, as stated in the title and in the predecessor's notes from the preview | NOT SEEN. No array data accessible. | Yes (deficit 19 is not forbidden), but UNVERIFIED. |
| Bulutoglu-Kaziska 2009 | table of sizes, n <= 64 | - | - | - | NOT SEEN. | UNVERIFIED |
| Diakin, hexagon:2612.00559v1 | Thm 1, class 3 (d=1024, e=2048), source zip `anc/witnesses.json`; seed S=[H, DH, EH] with H the Paley-11 matrix of order 12 | 28 x 36 | 8 | **Maximal** (the paper computes a maximum clique, so a maximum set cannot extend) | Own exact check, rebuilt from the author's data: seed + 16 witness rows, Gram = 36I, 0 orthogonal sign rows (0.7 s). Control: 27 rows give count 2. | Yes (deficit 8). |
| Mark, L-iet/HadamardCompletionTheory (commit 67f1955) | README "Main results 1"; row masks in `paper/sections/08-parity-lattices.tex`, "Sparse certificates beyond uniform repeated seeds"; also `artifacts/research/full_conjecture/exchanges/partial24.json` | 16 x 24 | 8 | **Maximal.** Mark calls it a "terminal frame" and "dead end"; the README claim is about exchange cost, not maximality. | Own exact check: Gram = 24I, 0 orthogonal sign rows. Control: 15 rows give count 2. | Yes (deficit 8). |
| Mark, same | sec. 08 "Odd integer feasibility still misses a Euclidean gap" | 12 x 24 | 12 | **Maximal** | Own exact check: Gram = 24I, 0 orthogonal rows. | Yes (deficit 12). |
| Mark, same | `partial24.json` `deadEnds`, all 21 entries | 19 x (16x24) and 2 x (12x24) | 8 and 12 | **Maximal**, all 21 | Own exact check: all orthogonal, all count 0 (mk, 0.7 s total). | Yes. |
| Predecessor release | `code/seed_check.py`, `SEED` list | 18 x 32 | 14 | **Maximal** | Own exact check (ct, 0.1 s): Gram = 32I, 0 orthogonal rows. The release's own `seed_check.py` also passes (2.1 s): 153 pairs orthogonal, the certificate (14 nonzero entries, no subset sums to 851), and a positive control. Dropping the last row (17 x 32) gives count 2. | Yes (deficit 14). |
| Rahim, Waikato PhD thesis (Feb 2023), "Row-column Factorial Designs and Mutually Orthogonal Frequency Rectangles" | p.29, citing CFLW as [11] | "H(5,12)" as printed | 7 if valid | **Not a valid partial Hadamard matrix as printed.** Rows 3 and 4 have inner product 4, not 0. | Own exact check, see "Waikato lead" below. | Vacuous. Any genuine orthogonal 5 x 12 array extends by Verheiden Thm 3.6, so no maximal 5 x 12 exists. |
| Same thesis | p.29, "Lemma 2.15(viii)" | 4 x 4s, s odd | 4s-4 | Maximal (stated, with no proof visible on the page) | Proved by me below (K x 1_s) and checked for s = 3, 5, 7. | Yes: deficits 8, 16, 24, ... |
| CFLW 2013 (as recorded in PRIOR-ART.md, not seen) | "maximal H(2^t x 2^t s), s odd > 1" | 2^t x 2^t s | 2^t(s-1) | Maximal per the predecessor's notes. Full text not seen by me. | Own proof and computation of K x 1_s. See the CFLW section. | Yes. |
| Goldberger-Strassler, J. Algebraic Comb. 2021 (secondary, search summary only) | - | - | 8 | Reported to cite Beder's conjectures and a Hall-type non-completable example with n-m = 8. Not read. | NOT VERIFIED. Paywalled behind an auth redirect. | n/a |
| "Searching for partial Hadamard matrices", arXiv:1201.4021 (authors not recorded here) | Tables 3-5, "cliques for 7 <= t <= 10 are maximal but not maximum" | (4t-bit clique vectors) | - | Heuristic cliques. Their meaning of "maximal" is clique-maximal, a weaker, search-level notion. Not checked. | Not read in depth; no deficit stated there. | n/a |

## Bulutoglu-Kaziska table section

- Accessible: bibliographic metadata only. Crossref gives 4 references (Beder 1998; Bulutoglu-Ryan 2009 "in preparation", cited as "A step down algorithm with integer programming for classifying s-level orthogonal arrays"; Sun-Li-Ye 2004, SUNYSB preprint AMS-02-13; Vijayan 1976). No abstract.
- NOT PERFORMED, paywalled or blocked:
  - ScienceDirect article page: HTTP 403 from the WebFetch tool.
  - `doi.org` redirect: HTTP 200 with an empty body.
  - One attempt was refused by the harness because it used a browser User-Agent. I did not repeat it with spoofing.
- The 13 x 32 array (deficit 19) was not seen. The table entries for n <= 64 were not seen. Every entry is UNVERIFIED.
- Beder 1998 (JSPI 72, 7-14): ScienceDirect returned HTTP 403, so no tabulated sizes were seen. Crossref lists nine references, including "Hall, M., Jr., 1979, Personal communication to Jennifer Seberry". That is probably where the deficit-8 example comes from.
- Sun et al. 2004 and Bulutoglu-Ryan 2009 classifications for n = 12, 16, 20: not accessible. Bulutoglu-Ryan appeared later as arXiv:1501.02281 (Aust. J. Combin. 70, 2018). It is a different paper on orthogonal arrays, and a grep for "maximal", "Beder" and "Kaziska" in its text found nothing relevant (full text not read). No maximal sizes obtained.

## Waikato lead resolution

- Source: Fahim Rahim, PhD thesis, University of Waikato, February 2023. The PDF is at the link in the priority review (`.../bitstreams/d7181541-.../content`), p.29 (PDF page 40), Section 2, after Lemma 2.15.
- What it states: "a partial Hadamard matrix H(m,n) is said to be maximal if it is not a submatrix of any H(m+1,n)" and "the matrix H(5,12) given below is a maximal partial Hadamard matrix [11]". [11] is Craigen-Faucher-Low-Wares (LAA 439). It then says that by Lemma 2.15(viii) any 4 x 4s array with blocks (e_s ...) of the K x 1_s form, with s odd, is also maximal.
- The printed matrix, read from the page image:
  - Row 1: ++++++++++++
  - Row 2: ++++++------
  - Row 3: +++---+++---
  - Row 4: ++-+--++-+--
  - Row 5: ++-+----+-++
- Check (`waik.py`, `waik2.py`): the Gram matrix has off-diagonal entry r3.r4 = 4, so it is NOT a partial Hadamard matrix. Rows {1,2,3,5} are orthogonal and extend (64 completions). Rows {1,2,4,5} are orthogonal and maximal (4 x 12, deficit 8, 0 completions). So the printed "H(5,12)" is a misprint of a 4-row maximal array, or an array transcribed incorrectly. I cannot say which without the CFLW source, where I could not confirm what appears.
- Why a true 5 x 12 maximal array is impossible: Verheiden 1978 Thm 3.6 completes any 7 missing rows, and a 5 x 12 array has 7 missing rows. Lemma 2.15(viii) as quoted in the thesis ("if m >= 5 and the 4-row form contains a = e then n = 0 mod 8") agrees with this. So the lead does not contradict the claim. The "five rows at width twelve" in the priority review is the thesis's error. The thesis's "four rows at lengths 4 x odd" claim is correct (my proof below, checked for s = 3, 5, 7).

## CFLW symbolic check

The full text was not accessible, so this follows the statement recorded in PRIOR-ART.md ("maximal H(2^t x 2^t s), s odd > 1"). I proved the following myself, and it does not depend on the unseen text.

**Claim.** Let K be any nonsingular m x m matrix, for example a Hadamard matrix of order m, and let s be odd. Then A = K x (1,...,1) (1 repeated s times per entry) is an m x ms array that is maximal in the sense that no ±1 vector is orthogonal to all of its rows. For a Hadamard K it is also a partial Hadamard matrix.

**Proof.** Take a ±1 vector x of length ms split into m blocks of length s, with block sums σ_j. Then Ax = Kσ. If Ax = 0 then σ = 0 because K is nonsingular. But each σ_j is a sum of s odd numbers, hence odd, hence nonzero, a contradiction. ∎

**Consequences.**
- With m = 2^t and Sylvester K, the deficit is 2^t(s-1). Since s is odd, s-1 is even, so for t >= 2 the deficit is divisible by 2^(t+1), hence by 8.
- The case 4 | n requires t >= 2, because n = 2^t s with s odd. So the deficits that arise are multiples of 8 (8, 16, 24, ...) and never lie in {1-7, 9, 10, 11, 13}.
- For t = 0 or 1, n is odd or n = 2 mod 4, so the family is outside the scope of 4 | n.
- The tensoring lemma in Bulutoglu-Kaziska (Hadamard of order n1 x a maximal m x n2 array gives a maximal n1 m x n1 n2 array) is not proved here, since I did not see it. It would only multiply deficits by n1.

**Computations** (`cflw_check.py`, all under 2 s). K = Sylvester of order 4 or 8, s odd: s = 3, 5, 7 for m = 4 and s = 3, 5 for m = 8. Results: 4x12, 4x20, 4x28, 8x24, 8x40 are all maximal. Controls with s even (4x8, 4x16, 8x16) are extendable, as expected.

**Not verified:** the exact hypotheses and theorem number in CFLW, and any statement there on other families.

## Computations run

All Python was run as `~/.venvs/claude/bin/python -I`, one core, no parallel jobs. Script paths are under `<session scratchpad>/exam-E/scripts/`.

| Script | SHA-256 | Time | Result |
|---|---|---|---|
| `mim.py` (Hall 4x12 and Waikato 5x12 as printed) | 16110f380ab9624318f816a2cbd7ae1a06357dee87abcfc37d22126819ac6990 | 0.6 s | Hall maximal; Waikato not orthogonal |
| `waik.py` | b31561f7ca96cd7d92524da43e7c123e34c2345cf3a77a38dc4c86266388a9e7 | <1 s | Gram, r3.r4 = 4 |
| `waik2.py` | bdbddd0782ca94837edbb39d37c3665e69fc76aa5fd733a32bf698e94962d634 | <1 s | 4-row subsets; {1,2,4,5} maximal |
| `mark_check.py` | 83be8b5674b80e58581a4022e52a3862e6b8b0737f4ce7c524f142183e2b569a | 0.7 s | 16x24, 12x24 and all 21 dead ends maximal |
| `ctrl_18x32.py` | 7b441f5669c5239ab2edca68459dc5fa11151ad28a989c9985f5dd5fb636e270 | 0.9 s | 18x32 maximal; controls extendable |
| `diakin_check.py` | 2c900714f480879f2ed7e744e24fa6c9098ba7c2d4073e36f11a2c1b33ba7c1e | 1.8 s | 28x36 maximal; control extendable |
| `cflw_check.py` | ff462162b553359cd3998f2891e8994ae757e62387ab203862f0b4528b95c833 | 1.9 s | K x 1_s maximal for odd s |
| predecessor `seed_check.py` (read-only, run unchanged) | 4154a118e44bae4bdd83fdfbea70c11e358c9d056b15fe1cac14ba19ac6e3d29 | 2.1 s | all asserts pass |

Input data hashes: Mark `partial24.json` 5e004866b8a44a83c0230a4b3c25133063f90af9c7d02b63e23c4a1b1d6eb449; Diakin `witnesses.json` 8fddc352f259cc798678421cef6d3bc5293f2c0b8d33441002fd1c929d756cfd; Diakin source zip 1a3a53b434219a4d4b62c468e6d838f6467cb5ff9ca07d89e5baf4ae4632c2b0; Waikato thesis PDF bd174ec622b1368bdb473764fe1d50d6cbcbdd1cdc6c4a70f8d6dc4c0744accc.

Method (`mim.py`): split the columns into halves; for each half-vector compute its partial inner products with every row; count pairs whose partial products sum to zero in every row. Exact integer arithmetic. The same code finds extensions in the controls.

## Access gaps

- Bulutoglu-Kaziska 2009, Beder 1998 and CFLW 2013: ScienceDirect 403 to WebFetch; `doi.org` returned an empty body. Not retried with spoofing. The 13 x 32 array and the n <= 64 size table are UNVERIFIED, as are Beder's tabulated sizes.
- BIRS slides (Craigen, CriticalCPH.pdf): HTTP 403, NOT PERFORMED.
- Goldberger-Strassler 2021: Springer auth redirect not followed; not on arXiv. NOT PERFORMED.
- Sun et al. 2004 and Bulutoglu-Ryan 2009 classifications for n = 12, 16, 20: no public copy found. NOT PERFORMED.
- Hall 1977/1979: not read.
- Diakin: the full paper PDF was downloaded and the source zip was used, but only Theorem 1, class 3, was checked exactly. The other 64 classes are not checked here.
- Mark: README's "exchange cost exactly three" claim was not checked; only maximality of the arrays.
- Verheiden thesis p.17 was read visually. The thesis page for Thm 3.6 was not re-read; Thm 3.6 is cited from the predecessor's PRIOR-ART.md.
