# Lattice examination

**Overall verdict:** The proof is correct. Steps 1–5 hold as written; I found no error and no counterexample. The only outside input is the low-rank classification of unimodular lattices (Kneser 1957; Conway–Sloane, SPLAG Ch. 16). For d ≤ 7 that input can be replaced by Blichfeldt's Hermite constants. On that basis, ker A contains a sign vector for every d in {1,…,7, 9, 10, 11, 13} with d ≤ n.

## Per-step verdicts

| Step | Verdict | Reasoning |
|---|---|---|
| 1 (ambient U, c = n e₁ characteristic) | VERIFIED | I checked all six row inner products of the 4×4 matrix by hand. Each is 0 (e.g. r₁·r₂ = ab − ab + fg − gf), and each row has ordinary squared length a²+b²+f²+g² = n. Because 4 \| n, the n/4 diagonal blocks give n vectors with Q = n/n = 1, which is an orthonormal basis for (x,y) = xᵀy/n. Their sum s has Q(s) = n, and Q(c) = n²/n = n. If s ≠ c, positive definiteness gives Q(s−c) > 0. The reflection is defined over ℚ, is an isometry, and sends s to c because Q(s) = Q(c). The image basis is orthonormal and sums to c, so U ≅ ℤⁿ is unimodular. For x = Σkᵢuᵢ we have (c,x) = Σkᵢ ≡ Σkᵢ² = Q(x) mod 2, so c is characteristic. No Hadamard matrix of order n is used: only Lagrange's four-square theorem and 4 \| n. |
| 2 (L integral, full rank, c characteristic) | VERIFIED | Full rank: c and p₂,…,pₙ span ℚⁿ. Row a: Q(a) = n/n = 1, and distinct rows are orthogonal. (c,a) = a₁ = ±1. (a,pⱼ) = (n/2)(aⱼ − a₁)/n = (aⱼ − a₁)/2 ∈ {0, ±1}. (c,pⱼ) = −n/2 and Q(c) = n. (pᵢ,pⱼ) = (n²/4)(δᵢⱼ + 1)/n = (n/4)(1 + δᵢⱼ), which is an integer **because 4 \| n**. Characteristic check on generators: c gives n ≡ n; a row gives ±1 ≡ 1; pⱼ gives −n/2 ≡ n/2, since the difference n is even. On an integral lattice, Q(x+y) ≡ Q(x)+Q(y) and Q(−x) = Q(x), so the congruence passes from generators to all of L. c ∈ L, as the definition requires. |
| 3 (M = L + (U ∩ L\*) unimodular, c characteristic) | VERIFIED | Integrality: L is integral; U ∩ L\* ⊂ U is integral; cross terms lie in (L, L\*) ⊂ ℤ. The congruence holds on L (Step 2) and on U ∩ L\* ⊂ U (Step 1), and is additive on the integral lattice M. Duality: (B+C)\* = B\*∩C\* holds directly. A sum of two full-rank lattices in ℚⁿ is finitely generated with bounded denominators, so it is again a full-rank lattice. Hence (B\*+C\*)\* = B∩C, and taking duals gives (B∩C)\* = B\*+C\*. Then M\* = L\* ∩ (U∩L\*)\* = L\* ∩ (U + L). The last equality, L\* ∩ (U+L) = (L\*∩U) + L, is the modular law, which needs L ⊆ L\*. The proof does not name it, but it is immediate: if u + l ∈ L\* then u ∈ L\*. So M\* = M. |
| 4 (norm-1 vectors of M are sign vectors) | VERIFIED | x₁ = (c,x) is an integer (c ∈ M, M integral) and ≡ Q(x) = 1 mod 2. (pⱼ,x) = (xⱼ − x₁)/2 ∈ ℤ, so every xⱼ is an odd integer. Σxⱼ² = n·Q(x) = n with n terms each ≥ 1, so every xⱼ² = 1. |
| 5 (M = ℤ^{n−d} ⊥ K, K unimodular of rank d) | VERIFIED | The rows lie in L ⊂ M and are orthonormal; (x,a) ∈ ℤ because M is integral. So x ↦ x − Σ(x,a)a maps M into M ∩ R^⊥. R^⊥ under (·,·) equals ker A over ℚ, since (x,a) = aᵀx/n. The rows are independent (orthogonal), so rank K = d. det M = det(ℤ^{n−d})·det K gives det K = 1. K is integral and positive definite. K may be odd or even; Step 6 must cover both, and the cited classification does. |
| 6 (external input) | VERIFIED via external theorem | K ⊂ M, so a norm-1 vector v ∈ K is a sign vector (Step 4) with Av = 0. The required fact is that every positive-definite unimodular lattice of rank d in the set has minimum 1. Because norms are integers, "no norm-1 vector" is the same as "minimum ≥ 2". Sources are below. |

## External input, by rank

The fact needed: no positive-definite unimodular lattice of rank d has minimum ≥ 2. Equivalently, after splitting off norm-1 vectors (K = ℤᵐ ⊥ K₀, with K₀ free of norm-1 vectors), we need m ≥ 1.

- **Ranks 1–7.** There are two independent routes:
  - (a) Classification: Iₙ is the only positive-definite unimodular lattice of rank < 8. Kneser, "Klassenzahlen definiter quadratischer Formen", Arch. Math. 8 (1957) 241–250. The same fact is in Milnor–Husemoller, *Symmetric Bilinear Forms* (1973), Ch. II §6; I am quoting the location from memory and have not checked the numbering. Wikipedia's "Unimodular lattice" article states "a unique example I_{n,0} in each dimension n less than 8, and two examples (I_{8,0} and II_{8,0}) in dimension 8."
  - (b) No classification needed: a det-1 lattice with minimum ≥ 2 forces γ_d^d ≥ 2^d. The exact Hermite constants are γ₂²=4/3, γ₃³=2, γ₄⁴=4, γ₅⁵=8, γ₆⁶=64/3, γ₇⁷=64 (Korkine–Zolotarev; Blichfeldt 1935 for d = 6, 7, 8; tabulated in Conway–Sloane SPLAG Ch. 1, Table 1.2). All of these are below 2^d. The bound is tight only at d = 8 (γ₈⁸ = 256 = 2⁸), where it is attained by E₈. These values are from memory; the standard table is where to confirm them.
- **Ranks 9, 10, 11, 13.** Kneser (1957) classified unimodular lattices of dimension ≤ 16. Every one is an orthogonal sum of copies of I₁ with the lattices of minimum ≥ 2 among E₈ (rank 8), D₁₂⁺ (12), E₇²⁺ (14), A₁₅⁺ (15), E₈² and D₁₆⁺ (16). Without an I₁ summand, a sum of these components has rank 8, 12, 14, 15, 16 or ≥ 16, never 9, 10, 11 or 13. So every lattice of those ranks has a norm-1 vector.
  - Secondary confirmations:
    - Conway–Sloane, SPLAG, Chapter 16 (cited by Borcherds, arXiv math/9912236 §1, as extending Kneser's list to dimension ≤ 23). I did not see the exact table number, so I cite the chapter only.
    - Nebe–Sloane, *Catalogue of Lattices*, "Table of Highest Minimal Norm of Unimodular Lattices" (math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/unimodular.html). It lists highest minimum 2 exactly at dimensions 8 (E₈), 12 (D₁₂⁺), 14 (E₇²⁺), 15 (A₁₅⁺), 16, and minimum 1 at dimensions 1–7, 9–11 and 13.
- **Conditional cases:** none beyond reliance on that published classification. The listed set is sharp for this method within d ≤ 13: K = E₈ (d = 8) or K = D₁₂⁺ (d = 12) would block it.

## Additional assumptions

- n ≡ 0 mod 4. This is used twice: for the n/4 blocks in Step 1 and for (pᵢ,pⱼ) ∈ ℤ in Step 2.
- 1 ≤ d ≤ n. When d = n, A is empty and the claim is trivial.
- Rows of A are ±1 vectors and pairwise orthogonal, as stated.
- The cases d = 8 and d = 12 are rightly excluded; the proof makes no claim for them.

## Strongest conclusion justified

Let n be a positive multiple of 4, and let A have n − d mutually orthogonal ±1 rows of length n, with d ∈ {1,…,7, 9, 10, 11, 13} and d ≤ n. Then ker A contains a vector of {−1,1}ⁿ.

- For d ≤ 7 this rests only on the Hermite constants (or on the classification).
- For d ∈ {9, 10, 11, 13} it rests on Kneser's classification.

My own inference beyond what the proof states: for d ≤ 7 the result can be iterated, since the new deficiency d − 1 is again ≤ 7, so A extends to a full Hadamard matrix. This agrees with the known completion results: Verheiden's 1978 Caltech thesis, *Arithmetical Properties of Combinatorial Matrices*, shows the last seven rows of a partial Hadamard matrix can always be completed, extending M. Hall for ≤ 4. For d ∈ {9, 10, 11, 13} the argument yields only a single extra row, because iterating reaches deficiency 8 or 12.

## First unsupported inference

None. The only step left implicit is the modular law in Step 3, which is immediate because L ⊆ L\*.

## Counterexample

None found. I attacked each claim and found no failing case.

## Sources

- [Unimodular lattice, Wikipedia](https://en.wikipedia.org/wiki/Unimodular_lattice)
- [Nebe–Sloane, Unimodular lattices table](https://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/unimodular.html)
- [Borcherds, Classification of positive definite lattices, arXiv math/9912236](https://ar5iv.labs.arxiv.org/html/math/9912236)
- [Verheiden, Arithmetical Properties of Combinatorial Matrices (Caltech thesis, 1978)](https://thesis.caltech.edu/2899/)

Also cited, but I did not fetch them in this session: Kneser, Arch. Math. 8 (1957) 241–250; Conway–Sloane, SPLAG, Ch. 1 Table 1.2 and Ch. 16; Milnor–Husemoller (1973), Ch. II.
