# Cold check: Table 1 and its README copy (process-separated AI review, not peer review)

Reviewer: Claude Sonnet, medium effort, fresh context, read-only, 15 December 2026. Inputs: `paper/main.tex` and `paper/main.pdf`, `README.md`, Verheiden 1978, 1979 and 1980 (JCTA PDFs supplied by the author) and the scanned thesis (Caltech 1978). It was given the claims to check but no expected verdict. Its report follows, lightly condensed; the coordinator's dispositions are at the end.

Verdict: every cited location and credit checks out against the sources; one wording problem in the lead sentence.

| Item | Claim | Source or theorem text | Verdict | Fix |
|---|---|---|---|---|
| Row 1–4 | Yes, extends to Hadamard; Hall, 1978 Thm 3.1 | 1978 p. 272: "Hall was able to deal with the case of r ≤ 4, viz.: THEOREM 3.1 ... there is a Hadamard matrix of order n with X as its first n−r rows." Thesis p. 23: "Hall proved the same result ... for r ≤ 4." | SUPPORTED | none |
| Row 5–7 | Yes, extends; 1978 Thm 3.6 and 1980 Thm 3.2 | 1978 Thm 3.6: "if r ≤ 7, there is a Hadamard matrix of order n with X as its first n−r rows" (text layer reads "<"). 1980 Thm 3.2: "X a partial Hadamard matrix of order 4a with r ≤ 7 rows to be completed. Then X has a Hadamard completion." | SUPPORTED | Thm 3.6 covers r ≤ 7, not only 5–7; harmless |
| Row 8 | No; Hall's example, thesis p. 17 | Printed p. 17 (PDF page 20) displays a 12-column array whose first four rows are ±1 rows: "they do not have a Hadamard (1,−1) completion ... No vector of 1's and −1's can be orthogonal to such a vector", introduced as "the following example from [3]". 1980 p. 344: "answered in the negative in [4] with an example for 4n = 12, r = 8". | SUPPORTED | none |
| Rows 9, 10, 11 | Yes, at least 1, 2, 3 further rows; Thm 2 | Repeated application takes 9→8, 10→9→8, 11→10→9→8 and stops at 8, outside Thm 2 | SUPPORTED | none |
| Row 12 | No; Verheiden's example, 1980 p. 344 | (3.30): "a further example of a Hadamard start with 4n = 24, r = 12 to which no further ±1 rows can be added"; next page: "a computer search of the vectors in the dual (mod 2) shows that this is indeed the case" | SUPPORTED | none |
| Row 13 | Yes, at least 1 row; Thm 2 | one application gives 12, outside Thm 2 | SUPPORTED | none |
| Row 14 and above | No; Thm 1 | every d ≥ 14 is the deficit of a maximal set of length 2^k for large k | SUPPORTED | none |
| Caption | "No" means some set of deficit d is maximal; such sets exist at every sufficiently large power of two | Thm 1 | SUPPORTED | none |
| Lead sentence | "the question Verheiden asked for deficits at most 12" | 1980 p. 344: "The question arises as to whether the above-determined integral completion for r ≤ 12 can be improved to a Hadamard completion or at least whether further ±1 rows may be added on." | IMPRECISE | the table also has rows 13 and ≥ 14; the question has two parts and the table answers the second |
| README table | row-by-row agreement with the paper | all 7 rows agree; the caption sentence matches | SUPPORTED | same lead-sentence issue |
| Conflicts with the introduction | none | abstract, *What was known*, *What is new*, README *Earlier work* consistent | SUPPORTED | none |

Not verified by the reviewer: that thesis reference [3] is Hall's paper; thesis pp. 5 and 17 for the integral-versus-±1 remark (not in the table); 1978 Theorem 3.6 read from the text layer only.

## Dispositions (coordinator)

- Lead sentence: rewritten in the paper and the README to say the table shows, for every deficit, whether a further ±1 row can always be added, and that up to deficit 12 this is the part of Verheiden's question asking for further ±1 rows rather than a Hadamard completion. Approved by the author, 15 December 2026 (`audit/approved-prose-2026-12-15.md`).
- Thesis reference [3]: checked by the coordinator on the rendered references page (printed p. 32): "3. Marshall Hall, Integral Matrices A for which AA^T = mI, to be published by Academic Press." The credit to Hall stands.
- Row 5–7 note (Theorem 3.6 covers r ≤ 7): no change; the row cites Hall separately for 1–4.
