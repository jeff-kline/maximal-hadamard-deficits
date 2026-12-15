# Cold check: Verheiden credit wording (Process-separated AI review, not peer review)

Verdict: wording is largely SUPPORTED by the 1979/1980 texts; one OVERSTATED phrase (deficit-12 example "found by a computer search"), one imprecise phrase (parity "obtained at deficits up to 7"), one UNDERSTATED credit (Theorem 3.9 vs "integral form" at 9-11), one interpretive claim ("lattice form of his parity argument") that is the author's characterization, plus a typo. Abstract = README intro verbatim (checked by diff after stripping Markdown).

| # | file:line | statement | source text | verdict | fix |
|---|---|---|---|---|---|
| 1 | main.tex:45 | 1980 Thm 3.2 gives deficit<=7 completion without computer | "Theorem 3.2 ... r <= 7 rows ... Then X has a Hadamard completion. Proof: By Theorem 3.1 above and Corollary 2.2 ... integral completion with integers of identical parity in each row. Any row of odd integral elements must be +-1's ..." no computer step | SUPPORTED | none |
| 2 | main.tex:45 | method: parity (Thm 3.1), integral (Cor 2.2), odd rows +-1, 4x4 Hadamard transform for even rows | proof: even elements in a column "exactly four in the form [+-2 0 0 0 ...]"; "Apply the orthogonal transformation H = 4x4 ... to the four even rows" | SUPPORTED (his "column" = paper's "row", transposed convention) | none |
| 3 | main.tex:45, 79 | "chose the completion so that each added row has one parity ... which he obtains at deficits up to 7" | Thm 3.1(i) gives 2^e Y integral with rows of identical parity for any r; integrality (s=1) is Cor 2.2, r<=7 | IMPRECISE (parity is general; integrality is what stops at 7) | "...one parity (Thm 3.1, any deficit); at deficit <=7 it is integral (Cor 2.2), so..." Same fix at line 79 |
| 4 | main.tex:45 | Thm 3.9: deficit<=12 has integral completions | "THEOREM 3.9 ... r rows to be completed, r <= 12. Then X has an integral completion." | SUPPORTED | none |
| 5 | main.tex:45, README 7/11 | he "asked whether further +-1 rows can then be added" (p. 344) | "The question arises as to whether the above-determined integral completion for r<=12 can be improved to a Hadamard completion or at least whether further +-1 rows may be added on." | SUPPORTED as paraphrase (two-part question; first part answered negatively by Hall [4], r=8) | optional: quote "at least whether further +-1 rows may be added on" |
| 6 | main.tex:45 | 12 rows, length 24, deficit 12, "found by a computer search" | "a further example of a Hadamard start with 4n=24, r=12 to which no further +-1 rows can be added ... not immediately obvious why ...; however, a computer search of the vectors in the dual (mod 2) shows that this is indeed the case." | OVERSTATED: the search verified non-extendability; the text does not say the example was found by search | "...to which no +-1 row can be added, a fact he verified by a computer search of the dual vectors mod 2 [p. 344]; we checked maximality exactly." |
| 7 | main.tex:45,162 | 1979 p. 205: r=9,10,11,13 give 1,2,3,1 integral | "in the cases r = 9, 10, 11, 13, we may in fact stipulate that 1, 2, 3 or 1 of the columns of W may be taken as integral" (p. 205) | SUPPORTED | none |
| 8 | main.tex:84,162; README 11,18 | "integral form at 9,10,11,13 is Verheiden's remark" | Thm 3.9 (1980) gives FULL integral completion at r<=12, so at 9,10,11 the remark is superseded; only 13 rests on the remark alone | UNDERSTATED (credit) | add "(at 9, 10, 11 his Theorem 3.9 gives a complete integral completion)" in line 162 and the "not new" sentences |
| 9 | main.tex:84 | Thm 2 answers "his question at deficits 9, 10, 11" | question concerns r<=12 and "at least" further +-1 rows; Thm 2 gives >=1,2,3 at 9,10,11 | SUPPORTED. Deficit 13 not misattributed (outside his r<=12 question; credited only via 1979 remark). Deficit 12 not answered by Thm 2 (his own example answers it) | none |
| 10 | main.tex:79, 84; README 18 | "our proof of it is a lattice form of his parity argument" / Method comparison | Verheiden: parity-normalize a whole completion (Thm 3.1), then a 4x4 transform for even rows. Paper: one norm-one vector in a lattice with characteristic vector ne_1, no transform | Interpretive, not verifiable in sources; plausible (both rest on a mod-2 parity condition) but "a lattice form of" suggests the same argument | soften: "uses the same parity idea in lattice form" or "a lattice analogue"; Method sentence at 79 is accurate on mechanics (single vector, no per-row normalization) |
| 11 | main.tex:45 | "...a $\pm1$ completion; His first proof" | typo | WRONG (capital H after semicolon) | "; his first proof" |
| 12 | README 22 | "Mark also gave a maximal 12x24 array" | Mark's array is later than Verheiden's (3.30) | SUPPORTED; "also" now has no antecedent in that sentence (Elkies precedes, Verheiden's example is earlier) | "Mark later gave another maximal 12x24 array" |

## Consistent
- Seven-row theorem: all surfaces say partly by computer first (1978 Thm 3.6), computer-free later (1980 Thm 3.2); no remaining sentence says the paper's proof is the first computer-free one.
- Deficit 12: Verheiden (1980) then Mark, in abstract, What is new, Earlier work, Section 1; no "Mark first".
- grep "computer": only "partly by computer" credit and "computer verification" (line 275). grep "obtain": Verheiden 1979/1980 no longer listed as unobtained (lines 84, README 18); Beder, B-K, Kneser still are. verheiden79 cited at 45 and 162; verheiden80 at 45, 79, 84, 162.
- Abstract/README intro identical; abstract says deficit<=12 integral completions and the question, matching body.
- Other surfaces with old wording not in scope: audit/claims-addendum.md (historic report; says 1979/1980 unread, now superseded), ADMISSION.md P1 (already updated).

## Could not check
- Corollary 2.2 and Thm 3.2 hypotheses read from OCR text ("r < 7", "r f 7"); I took them as <=7 per PRIOR-ART and the proof's "I <= 7". Did not render page images.
- Did not re-decode (3.30) or rerun the maximality check (relied on PRIOR-ART record).
- 1978 Thm 3.6 "partly by computer" relies on PRIOR-ART/thesis, not re-read here.
- Not verified that thesis p. 5/11/17 pinpoints match.
