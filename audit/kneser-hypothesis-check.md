# Check of the Kneser hypothesis against open sources (2026-12-15)

Hypothesis used by the Lean formalization (`MaxDef.KneserNormOne r`): every positive
definite unimodular integral lattice of rank r has a vector of norm 1, for
r in {1,...,7, 9, 10, 11, 13}.

Sources (fetched 2026-12-15 by a web-fetch agent; every fetch succeeded):

- OEIS A054907, https://oeis.org/A054907, "Number of n-dimensional unimodular lattices
  (or quadratic forms) containing no vectors of norm 1." Reference: Conway-Sloane,
  SPLAG, p. 49. Data from n = 0: 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 3, ...
  So the count is 0 for n = 1..7, 9, 10, 11, 13 and 1 for n = 8 and n = 12.
- OEIS A054908 (odd lattices with no norm-1 vector): 0 for n <= 11, 1 at n = 12.
- Nebe-Sloane, "Unimodular Lattices, Together With A Table of the Best Such Lattices",
  https://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/unimodular.html: highest
  minimal norm 1 in dimensions 1-7 (Z^n), 9-11 (E8+Z^k), 13 (E8+Z^5); 2 in dimension 8
  (E8) and 12 (D12+, "The root lattice D12 glued up").
- OEIS A005136 (highest minimal norm of an n-dimensional unimodular lattice) agrees.

Verdict: the hypothesis holds at exactly the ranks used, and fails at 8 (E8) and
12 (D12+), matching deficits 8 and 12 in the paper. Conway-Sloane's book itself was
not read; A054907 cites its p. 49.
