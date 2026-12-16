# Cold check of the Kolpakov credit correction (15 December 2026)

Auditor: Claude Sonnet, cold context, read-only. Inputs: `paper/main.tex`, `README.md`, the diff of commit 5d32ea0, and Kolpakov's repository `sashakolpakov/butson_towers` at commits 640bcc4 (4 December 2026) and 1ce1912 (10 December 2026).

## Findings

- Mechanism: the same as Section 2 (unimodular lattice $M=\Lambda+(U\cap\Lambda^*)$ with characteristic vectors, norm-one vectors give $\pm1$ rows, classification). Differences are presentational: Kolpakov works in the rank-$c$ space of the projected columns with every column characteristic; the paper works in $\mathbb Q^n$ with $ne_1$.
- Deficits $\le7$ (credited to Hall and Verheiden by him) and $n-8$ rows at $c=9,10,11$: in the source. Rank 12 and deficit 13: in neither snapshot.
- Credit sentences: accurate, with these fixes.
  1. Required: Kolpakov also showed (lines 504–520 at 640bcc4) that the counts $c-8$ at $c=9,10,11$ are attained at arbitrarily large orders; Section 5 and the correction must credit it.
  2. Required: the abstract's "It puts the rows ..." was ambiguous and its singular "characteristic vector" described only the paper's form.
  3. Optional: bibliography name (pyproject gives Alexander Kolpakov) and title capitalization "Butson Towers"; split a long sentence; describe the $d\le7$ case as his lattice proof of the Hall–Verheiden theorem; describe his lattice space more precisely.

## Disposition (coordinator, 15 December 2026)

All required and optional fixes applied, except that "it was not reported to us" is kept (the author's standard wording for corrections found in our own review). Kolpakov's maximal sets of deficit 8 at every order $12\cdot2^a$ (lines 496–502) are credited in the introduction and README as well. Commit after 5d32ea0.
