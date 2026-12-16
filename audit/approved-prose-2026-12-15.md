# Approved prose, 15 December 2026

The author approved the title, the abstract and the README introduction below on 15 December 2026 ("1 agree. approved."), together with leaving the $E_8$ remark (reach item 3) out of this version and running the reviews as in-session fresh-context agents. Prose approval is separate from proof, priority and publication approval.

## Title

Which deficits occur for maximal partial Hadamard matrices?

## Abstract (paper/main.tex)

Beder asked which numbers of rows a maximal set of mutually orthogonal $\pm1$ rows of a given length can have; a set is maximal when no further $\pm1$ row is orthogonal to all of its rows. For a length $n$ divisible by four, call $n$ minus the number of rows the deficit. Hall showed that sets of deficit at most 4 extend to Hadamard matrices, Verheiden extended this to deficit 7 with the help of a computer search, and an example of Hall's is maximal with deficit 8. We show that, over all lengths, the positive deficits of maximal sets are exactly 8, 12 and every integer from 14 on, and that each of them occurs at every sufficiently large power of two. Beyond Verheiden's range, deficits 9, 10, 11 and 13 are excluded: at least 1, 2, 3 and 1 further rows can always be added. The proof puts the rows in a unimodular lattice whose characteristic vector forces every vector of norm one to be a $\pm1$ row. The lattice vectors orthogonal to the rows form a unimodular lattice whose rank is the deficit, and the classification of unimodular lattices of small rank gives it a vector of norm one at deficits up to 7 and at 9, 10, 11 and 13. This proves Verheiden's theorem without a computer search and turns his remark on integral completions at deficits 9, 10, 11 and 13 into a statement about $\pm1$ rows. For the other deficits we place maximal arrays in the blocks of a Kronecker product with a Hadamard matrix of order $h$: a bilinear test lets two maximal arrays share the blocks, and a two-block lift transfers an array of twice the width. Seventy-three finite certificates, checked by an exact program, supply the inputs. For every Hadamard order $h$, the deficits of maximal sets at lengths $28h$, $32h$, $36h$ and $40h$ that are at most $16h$, $19h$, $21h$ and $23h$, respectively, are exactly 0, 8, 12 and every integer from 14 to that bound. At a single length, Beder's question remains open in general.

## README introduction

Beder asked which numbers of rows a maximal set of mutually orthogonal $\pm1$ rows of a given length can have; a set is maximal when no further $\pm1$ row is orthogonal to all of its rows. For a length $n$ divisible by four, call $n$ minus the number of rows the deficit. Hall showed that sets of deficit at most 4 extend to Hadamard matrices, Verheiden extended this to deficit 7 with the help of a computer search, and an example of Hall's is maximal with deficit 8. We show that, over all lengths, the positive deficits of maximal sets are exactly 8, 12 and every integer from 14 on, and that each of them occurs at every sufficiently large power of two. Beyond Verheiden's range, deficits 9, 10, 11 and 13 are excluded: at least 1, 2, 3 and 1 further rows can always be added. The proof puts the rows in a unimodular lattice whose characteristic vector forces every vector of norm one to be a $\pm1$ row. The lattice vectors orthogonal to the rows form a unimodular lattice whose rank is the deficit, and the classification of unimodular lattices of small rank gives it a vector of norm one at deficits up to 7 and at 9, 10, 11 and 13. This proves Verheiden's theorem without a computer search and turns his remark on integral completions at deficits 9, 10, 11 and 13 into a statement about $\pm1$ rows. For the other deficits we place maximal arrays in the blocks of a Kronecker product with a Hadamard matrix of order $h$: a bilinear test lets two maximal arrays share the blocks, and a two-block lift transfers an array of twice the width. Seventy-three finite certificates, checked by an exact program, supply the inputs. For every Hadamard order $h$, the deficits of maximal sets at lengths $28h$, $32h$, $36h$ and $40h$ that are at most $16h$, $19h$, $21h$ and $23h$, respectively, are exactly 0, 8, 12 and every integer from 14 to that bound. At a single length, Beder's question remains open in general.

## Approved later on 15 December 2026 (after reviews A–E)

The author approved, in reply to the coordinator's summary ("1 approved; 2 approved; 3 ok"):

1. Shortest-extension wording in the paper introduction and README *What is new*: "some sets of these deficits have a maximal extension with exactly 1, 2, 3 and 1 more rows" (replacing "the most that can be guaranteed"); Section 5 retitled "Short maximal extensions at deficits 9, 10, 11 and 13".
2. Credit: "Theorem 2 for $d\le7$, applied repeatedly, is Verheiden's theorem"; Verheiden (1979) named as a source of the thesis sections, its full text not openly accessible at the time of writing.
3. Induction inequality written as $(h-1)(M-14)-13\ge1$; the formulas' miss of deficit 41 at $h=3$, $b=32$ recorded.

The request for the Verheiden 1979 and 1980 papers, Bulutoglu–Kaziska (2009) and Beder (1998) was not answered in that reply; P1 stays PARTIAL pending sources or explicit acceptance.

## Approved after the claims audit (15 December 2026)

The author answered "approved" to the two paragraphs shown verbatim: the Mark credit sentence in Section 1 (and its README form) and the sentence on sources not obtained (and its README form). The question whether the author will try to download the Verheiden 1979 and 1980 papers was not answered.

## Revised abstract and README introduction, approved 15 December 2026

After the Verheiden 1979 and 1980 papers were read, the author approved ("approved") this replacement for the abstract and the README introduction, which credits Verheiden's computer-free seven-row proof, his deficit-12 example and his question:

> Beder asked which numbers of rows a maximal set of mutually orthogonal $\pm1$ rows of a given length can have; a set is maximal when no further $\pm1$ row is orthogonal to all of its rows. For a length $n$ divisible by four, call $n$ minus the number of rows the deficit. Hall and Verheiden showed that sets of deficit at most 7 extend to Hadamard matrices, and maximal sets of deficit 8 (Hall) and 12 (Verheiden) are known. Verheiden also showed that sets of deficit at most 12 have integral completions, and asked whether further $\pm1$ rows can then be added. We show that, over all lengths, the positive deficits of maximal sets are exactly 8, 12 and every integer from 14 on, and that each occurs at every sufficiently large power of two. At deficits 9, 10, 11 and 13 at least 1, 2, 3 and 1 further rows can always be added. The proof puts the rows in a unimodular lattice whose characteristic vector forces every vector of norm one to be a $\pm1$ row; the classification of unimodular lattices of small rank then supplies such a vector orthogonal to the rows. For the other deficits we place maximal arrays in the blocks of a Kronecker product with a Hadamard matrix of order $h$, combined by a bilinear test and a two-block lift; seventy-three finite certificates, checked by an exact program, supply the inputs. For every Hadamard order $h$, the deficits of maximal sets at lengths $28h$, $32h$, $36h$ and $40h$ that are at most $16h$, $19h$, $21h$ and $23h$, respectively, are exactly 0, 8, 12 and every integer from 14 to that bound. At a single length, Beder's question remains open in general.

## GitHub About line and topics (approved 15 December 2026)

About: "Maximal partial Hadamard matrices: the positive deficits that occur are exactly 8, 12 and every integer from 14 on; deficits 9, 10, 11 and 13 always allow another ±1 row." (author: "you recommendation is fine")

Topics: combinatorics, experimental-mathematics, hadamard-matrices, mathematics, partial-hadamard-matrices, unimodular-lattices, discrete-mathematics (author: "ok"). Set on the private repository on 15 December 2026.

## Table 1 and its README copy (approved 15 December 2026)

After an outside reader suggested a deficit-by-deficit table for Verheiden's 1980 question, the author asked for one ("could you produce a table like that in the draft?"). The paper's Table 1, its lead sentence ("Table 1 collects the answers, deficit by deficit, to the question Verheiden asked for deficits at most 12.") and caption, and the README copy in *What is new* were shown verbatim and approved ("yes"). The reader's proposed abstract rewrite was not adopted: it dropped "over all lengths" and said "settle the remaining cases", while Theorem 2 answers only the further-row part of the question at 9, 10 and 11. The approved abstract is unchanged.

Lead sentences revised after the cold check (audit/claims-table.md) and approved ("approved"), 15 December 2026:
- Paper: "Table 1 shows, for every deficit, whether a further $\pm1$ row can always be added; up to deficit 12, this is the part of Verheiden's question that asks for further $\pm1$ rows rather than a Hadamard completion."
- README: "Table 1 of the paper shows, for every deficit, whether a further $\pm1$ row can always be added; up to deficit 12, this is the part of Verheiden's 1980 question that asks for further $\pm1$ rows rather than a Hadamard completion:"

## Certificate-count sentence (approved 15 December 2026)

An outside reader noted that "seventy-three finite arrays of widths 20 to 40" is inaccurate: 21 of the 73 records hold an array of width $2b$ (40 to 64) and 30 hold two arrays. Approved fix ("ok, fix it"): paper, "Seventy-three certified records for block widths $b$ from $20$ to $40$, each checked by an exact program, supply the inputs, and an induction on $h$ covers every interval."; README, "Seventy-three certified records for block widths 20 to 40 supply the inputs, checked by `make verify`." Documentation only; Section 6 already described the records correctly. The same inaccuracy in the README verification paragraph ("small orthogonal arrays at widths 20 to 40") was aligned under that approval: "small orthogonal arrays for block widths 20 to 40, some of twice the block width".

## Version 1.1.0 Lean text (approved 15 December 2026)

The author approved the version 1.1.0 text item by item ("1 B is better; 2 > ok. 3 > okay. 4. ok. 5. ok. 6 and 7 ok.") after two cold checks of the Lean description ([prose check](lean-prose-check.md)).

1. Abstract sentence, option B of two: "Lean~4 checks the positive deficits over all lengths, the first further row at deficits 9, 10, 11 and 13, and the deficits at lengths $32h$, assuming the lattice classification where needed."
2. Section 6, changed sentence: "Both checks concern the finite data and the coverage arithmetic. The general arguments are the proofs above; the formalization described next also checks the lattice proof and, at width $32$, the other arguments."
3. Section 6, the paragraph "Formal verification", as in `paper/main.tex` at this commit.
4. README status line for the version 1.1.0 candidate.
5. README What-is-new bullet "A Lean formalization (new in version 1.1.0)".
6. README Lean paragraph and verification-status table.
7. Records: CORRECTIONS.md 1.1.0 line, VERIFICATION.md Lean section, ADMISSION.md candidate section, CITATION.cff.

The author approved adding the same abstract sentence to the README introduction, which repeats the abstract ("yes", 15 December 2026).

## Credit correction text (approved 15 December 2026)

After a cold check ([report](kolpakov-credit-check.md)), the author approved the credit-correction wording ("approved; yes, found in our own review"): the abstract sentences crediting Kolpakov at deficits 9, 10 and 11, the introduction paragraph on Kolpakov's repository, the Correction (15 December 2026) section of the paper, README and CORRECTIONS.md, and the credit sentences in the What-is-new paragraph, Section 2, after Corollary 9, Section 5, and the README bullet, table, status line and Earlier work. The author confirmed that the error was found in our own review and not reported to us.
