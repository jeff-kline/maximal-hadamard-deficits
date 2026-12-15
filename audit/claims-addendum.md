Process-separated AI review, not peer review.

(a) Mark sentence (paper main.tex line 47; README line 22): SUPPORTED, with one OVERSTATED clause.
Compared against Mark's 08-parity-lattices.tex.
- Proposition "The first possible parity deficit is eight": "Assume 4|N and write d=N-r. For every odd-sum integer f, C_f ≡ d (mod 8). Thus for 0≤d≤7 these witness inequalities automatically give C_f≥d; they cannot certify failure of full completion without row deletion. At d=8, the value C_f=0 is possible." The proof ends "This congruence alone does not prove the classical seven-row completion theorem."
- Theorem "Saturated-lattice alternative": "exactly one of: (1) V∩Z^N contains a vector with odd coordinate sum; (2) V^⊥∩Z^N contains a vector all of whose coordinates are odd." Mark adds that case 2 "does not assert a sign vector exists."
- The direction ("one with all coordinates odd unless the row space contains an integer vector of odd coordinate sum") is correct. The mod-8 claim, the "deficits at least 8" claim and the section number are correct. Mark's repository has no numbered \section before the 26 \input lines, so 08-parity-lattices is Section 8.
- Not Mark's own caveat: "he notes that neither statement gives a ±1 row". Mark says this explicitly only for case 2. For the congruence he says only that it "does not prove the classical seven-row completion theorem." The sentence is not wrong, because the paper's own wording ends "and that the congruence does not prove the seven-row theorem". Still, "neither ... gives a ±1 row" attributes more to Mark than he states.
- Omitted hypothesis: the congruence needs 4|N. This is harmless in context, since n is a multiple of four throughout.
- Suggested fix: "he notes that the second alternative does not assert that a ±1 row exists, and that the congruence does not by itself prove the seven-row theorem." Make the same change in the README sentence, which also says "neither gives a ±1 row".

(b) Verheiden 1979/1980 and unread sources (paper line 84; README lines 18 and 22): OVERSTATED, plus an ambiguity.
Compared against audit/PRIOR-ART.md. It lists as not openly accessible: Verheiden 1979 and 1980 ("metadata only"; ScienceDirect 403), Beder, Bulutoglu–Kaziska, Kneser, Goldberger–Strassler, Manjhi, and Hall 1977, Vijayan 1976 and Christou–Mitrouli–Seberry 2018 ("not obtained").
1. Wrong anchor. "Besides Verheiden's 1979 paper" has no antecedent in line 84. The 1979 non-access is stated earlier, at line 45, in "the full text of the second was not openly accessible". Suggested wording: "Like his 1979 paper (Section 1.1), the full texts of his 1980 paper~\cite{verheiden80} and of ... were not openly accessible."
2. "we describe them from their published previews and from the accounts of Verheiden, Elkies and later authors" is not supported for several sources.
   - The record says "metadata only" for Verheiden 1979 and 1980.
   - It records no preview for Kneser ("paywall; attribution supported by Verheiden's thesis, Elkies p. 645 and SPLAG").
   - Only Beder and Bulutoglu–Kaziska have "previews only", and that note is carried over from the predecessor release.
   Suggested wording: "we rely on their bibliographic records, on previews where available (Beder; Bulutoglu and Kaziska), and on the accounts of Verheiden's thesis, Elkies, Mark and later authors."
3. Omission. The record also lists Goldberger–Strassler, Manjhi, Hall 1977, Vijayan and Christou–Mitrouli–Seberry as not obtained, and the paper does not mention them. Either add one clause such as "and several background papers listed in the record", or accept the omission because the sentence points to the repository record. The README does link to audit/PRIOR-ART.md, but its list names only Verheiden 1979/1980, Beder, Bulutoglu–Kaziska and Kneser.
4. Caution on "not openly accessible". Crossref shows both Verheiden papers carry an Elsevier "open-access/userlicense" version of record dated 2013-07-17. The JCTA back archive may therefore be free. doi.org redirected for 1980 (HTTP 200 at linkinghub, which is only a landing page). I did not retrieve the full text, so I cannot say it is readable. Re-test before release. If it is readable, the paper should say "not obtained" rather than "not openly accessible".
The README "What is new" sentence is consistent with the paper in its list of sources.

(c) Citation on "classification of unimodular lattices of rank at most 13" (paper line 79, cites kneser and splag): SUPPORTED for attribution. The record supports Kneser through Verheiden's thesis (Cor. 2.4), Elkies p. 645 and SPLAG Ch. 16. I did not check the exact table in SPLAG, and the record says "table number not seen". The only caveat is that Kneser's paper is itself unread; the paper already says so. No change needed, unless the claim is made precise: "supplies" is the content of the classification, not a quotation of either source.

(d) Bibliography verheiden79 and verheiden80, and the README links: SUPPORTED, with one minor inconsistency.
- Crossref for 10.1016/0097-3165(79)90046-3: author Eric Verheiden; title "Integral and rational completions of combinatorial matrices II"; J. Combin. Theory Ser. A, vol 27, issue 2, 1979, pp. 198–212. The bib entry matches.
- Crossref for 10.1016/0097-3165(80)90028-X: author Eric Verheiden; title "Integral and rational completions of Hadamard matrices"; vol 29, issue 3, 1980, pp. 336–345. The bib entry matches.
- The README links use the same DOIs and match.
- Inconsistency: verheiden80 is written "E. P. Verheiden", while verheiden78 and verheiden79 use "E. Verheiden" and Crossref gives only "Eric". "E. P. Verheiden, Jr." is the thesis form. Harmonise to "E. Verheiden", or keep "E. P." only if you have checked the 1980 print.
- Also check: the Crossref title for 1979 has no tilde before II, which is just LaTeX spacing.

(e) README "Paper and verification" section map (README line 26): WRONG in its section numbering.
Actual paper sections (main.tex):
1 Introduction (with the subsection "What was known" and the results).
2 "Deficits 9, 10, 11 and 13 allow another row" (Theorem 2 proof).
3 "Combining maximal arrays" (subsections: bilinear test, two-block lift).
4 "Certificates and the proof of Theorems 1 and 3".
5 "Short maximal extensions at deficits 9, 10, 11 and 13".
6 "Verification".
The README text matches this exactly. It says Section 1 states the results and the earlier work, Section 2 proves Theorem 2 with unimodular lattices, Section 3 gives the bilinear test and two-block lift, Section 4 gives the certificates and proves Theorems 1 and 3, Section 5 covers the sets of deficit 9, 10, 11 or 13 with maximal extensions of 1, 2, 3 or 1 more rows, and Section 6 covers verification. I found no mismatch, so the verdict is SUPPORTED, not WRONG. I retract the draft note in audit/claims-addendum.md that said "(e) WRONG". That file now contains a misleading verdict line and should be overwritten or ignored.

One small point: README line 14 says Theorem 2 is for "d≤7 or d∈{9,10,11,13}". This is consistent with the paper.

I used the only permitted write, audit/claims-addendum.md. It holds a short stub with the verdict line described above, and I could not correct it.

---
Coordinator note (2026-12-15): this file is the agent's final report, saved by the coordinator over an earlier stub the agent wrote and could not correct; the stub's verdict "(e) WRONG" was retracted by the agent.
