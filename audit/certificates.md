# Certificate reproduction

**Verdict.** All 73 records in `code/expanded.json` verify under an independently written exact verifier that enumerates by a different method. The width-64 deficit-21 witness (43 x 64) is maximal by two independent methods. All coverage claims reproduce, and both provided checkers pass and agree with my verifier. This is a process-separated AI check, not peer review.

## Method and provenance

- **Independent reconstruction (mine):** `<session scratchpad>/exam-C/verify.py`. I wrote it from `audit/inputs/expanded.md` Sections 1-3 and the JSON layout only, before reading either checker. It is venv Python with numpy and exact integers.
- **Rerun of provided checkers:** `check-expanded.mjs` (Node 24) and `check_expanded.py`. Both print the six expected lines, identical to `code/checks/expected.txt`.
- Everything labelled "mine" is from my reconstruction. The section "Checker comparison" comes from reading and rerunning the provided code.

## Completeness of my enumeration of V(P)

V(P) = {x in {+-1}^b : Px = 0}.

1. **Full-vector meet in the middle (main method).**
   - Split the coordinates into a left half (first b/2) and a right half. Every x is uniquely (xL, xR), and Px = 0 iff P_L xL = -P_R xR.
   - I compute the integer m-vector for all 2^(b/2) left and right halves, with both signs and no balance assumption or sign fixing.
   - I match them by a 64-bit random linear hash, keep every hash collision, and filter by exact vector equality. A true solution always has equal hashes, so nothing is missed, and false candidates are removed exactly.
   - I then assert Px = 0 on every output vector.
2. **Second, independent enumeration for every distinct P (46 of them).** Exact rational RREF of P, then enumeration of all sign choices on the b - rank(P) free coordinates (2^12 to 2^25). I solve the pivot coordinates and keep vectors whose pivots are all +-1. Counts equal method 1 in all 46 cases (`xcheck.txt` in scratch).
3. **Direct brute force over all 2^b vectors** for the widths 20 and 24 P's. Counts equal methods 1 and 2.
4. **What P[0], P[1] are (checked, not assumed).** In all 73 records P[0] = 0 (all +1) and P[1] = 2^(b/2) - 1, i.e. -1 exactly on positions 0..b/2-1 and +1 elsewhere. So Px = 0 forces sum x = 0 and sum(first half) = sum(second half). Each half then sums to 0 and has b/4 negatives. This justifies both checkers' "balanced halves" reduction. My verifier does not use it.

## Per-width results

Common checks per record, all passed:
- Every mask is below 2^b.
- The rows of P, P+A, P+B, C and D are pairwise orthogonal with the right norm.
- The stated d (and e) equals the actual deficit.
- The basis is a Hadamard matrix (B B^T = bI, b rows).

| Width | Records by kind | What I verified beyond the common checks | Result |
|---|---|---|---|
| 20 | 2 solo, 6 double | Solo: no x in V(P) (40 and 180 vectors) with Ax = 0. Double: D built from P as (p,p),(p,-p) plus the mask pairs; maximal as a 20..26-row array of width 40 by the V x V meet-in-the-middle and by exact-kernel enumeration (free dimension 14..20, 0 sign solutions) | pass |
| 24 | 1 pair (8,12), 10 double | Pair: (Ax)^T T (Bx) > 0 on all 162 vectors of V(P) (both signs). Doubles with deficits 14..26: maximality by V x V and by kernel enumeration for every record, including d = 25 and 26 (2^25 and 2^26 enumerations, 0 solutions) | pass |
| 28 | 5 pair, 4 double, 7 extra | Pair positivity. Extra: D contains (p,p),(p,-p) by construction; C = P+A is orthogonal with e as stated; D is maximal (reduction for all, plus kernel enumeration for d = 22, 23, 25; d = 27 by reduction only); x -> Ax is injective on all of V(P), both signs | pass |
| 32 | 11 pair, 1 double (d = 21) | Pair positivity on V(P): |V| = 46..142, minimum form values 32..9728. Double 21: see the next section | pass |
| 36 | 13 pair | Pair positivity; |V| = 16..114 | pass |
| 40 | 13 pair | Pair positivity; |V| up to 176 | pass |

**Coverage (mine, recomputed from the stated formulas).**
- Formulas: solo i*d (0 <= i <= h); pair i*d + j*e (i+j <= h); double d (h >= 2); extra d + j*e (0 <= j <= h-2); 0 from full slots.
- At widths 28, 32, 36, 40 and h in {1,2,4,5,6,7}, every d in {8,12} union [14, M*h] is attained (M = 16, 19, 21, 23). Zero missing in all 24 cases.
- The pair chain (j, j+1) exists for every 14 <= j < M at each of the four widths.
- Induction, stated precisely: take h = 7 as the directly verified base, then cov(h) = cov(h-1) union [14h, M*h]. I checked this numerically for h = 8..299. It needs 14h <= M(h-1)+1, which holds for all h >= 8 and all four M. The binding case is M = 16, since 14*8 = 112 <= 113. A "union over all smaller slot counts without persistence" would leave a gap between M and 28, so the full-slot persistence step is essential. The note's wording matches that.
- Width 20 at h = 2: the attained set is {0, 8, 12, 14..20, 24}, which covers 8, 12 and 14..20. Width 24 at h = 2: covers 8, 12 and 14..26.

## The deficit-21 witness (width 32 record, double, 43 x 64)

- **Rows.** P has 13 rows of width 32. D has 2*13 = 26 rows (p,p),(p,-p) plus 17 rows from the 17 mask pairs. That is 43 rows of width 64, deficit 64 - 43 = 21, and D is orthogonal.
- **Reduction, justified from first principles.** y = (u,v) is orthogonal to (p,p) and (p,-p) for all p in P iff Pu + Pv = 0 and Pu - Pv = 0, i.e. Pu = Pv = 0, so u and v lie in V(P). |V(P)| = 58 (both signs, three methods agree). I tested all 58 x 58 pairs against the 17 extra rows by meet-in-the-middle, with exact verification of all hash collisions. Zero pairs are orthogonal to all of them.
- **Check independent of the reduction.** The 43 x 64 integer matrix has rank 43 (exact rational RREF) and 21 free coordinates. I enumerated all 2^21 sign assignments of the free coordinates, solved the 43 pivot coordinates exactly, and counted solutions with all 64 entries +-1. The count is **0**, so no sign vector of length 64 is orthogonal to all 43 rows and the array is maximal. This takes about 3 s.
- **Control.** Removing the last mask pair (42 rows, claimed d = 22) leaves 2 sign vectors orthogonal to all rows, found by both methods. So the maximality test does detect non-maximal arrays.
- **Transfer to 32h (h >= 2)** rests on the note's Phi argument in Section 2. I read it for the sign-valuedness and inverse claims (both patterns w1 = +-w2 occur h/2 times for orthogonal rows) and found no gap. I did not verify it by computation.

## Checker comparison (provided code)

Both checkers print the expected six lines (Node 1.0 s, Python port 5.6 s).

Checks both do, matching mine:
- basis Gram matrix;
- Gram matrices of P+A and P+B, and the deficit equations;
- |T| = |A||B|, solo, and pair positivity over V(P) modulo sign;
- double/extra orthogonality and deficit formula, and the V x (V and -V) search;
- extra injectivity over both signs;
- coverage for h = 2 (b <= 24) or h in {1,2,4,5,6,7}, the pair chain, and 7M+1 >= 112.

Differences and observations:
1. Both checkers assert "P[0] = 0 and P[1] = t-1" and then enumerate only vectors with weight m/2 on each half. The assertion is checked, so the reduction is sound. My verifier does not rely on it and enumerates V(P) in full. Both also assert V(P) is nonempty, which is stricter than needed and harmless (minimum |V| = 16).
2. The Node checker keys on a 32-bit hash with retained collisions and a final exact dot test. Python keys on the exact distance tuple. Both are complete, as argued above.
3. Neither checker verifies the induction beyond the single inequality 7M+1 >= 112. I checked the step for h = 8..299, and algebraically (M-14)h >= M-1 holds for all h >= 8.
4. Neither checker builds D from P. They test that each extra pair row is orthogonal to every p in both halves, which is equivalent to orthogonality with (p,p) and (p,-p), plus orthogonality among the extra rows. I built the full D and checked its Gram matrix.
5. Neither does a check of the 43 x 64 maximality that avoids the V x V reduction. Mine adds the kernel enumeration.
6. The JS comment bounds the form sum by "40^2 terms ... 40^2 * 10^6". The actual maximum is |A||B| <= 140 terms with max |T| = 100, so a worst-case value of about 5e6. That is far below 2^53, so the unasserted bound is immaterial. The Python port uses exact integers. My verifier asserts a bound below 2^62 and uses int64.
7. The checkers do not tie each record's P to the width's basis. This does not matter for the proofs. The theorem needs a Hadamard matrix of order b for the full slots (the basis, verified) and the arrays P+A, P+B, D as stated. P need not be a subset of the basis, and I did not test whether it is.

## Corruption tests (all rejected by my verifier)

| Copy | Change | Result |
|---|---|---|
| `c1_bitflip_d21.json` | one bit flipped in an extra row of the width-32 d = 21 record | FAIL (orthogonality) |
| `c1b_drop_pair_d22.json` | last mask pair of that record removed, d set to 22 | FAIL: 2 sign vectors orthogonal to all rows (both methods), and coverage of 21 is lost |
| `c2_T_sign.json` | T of width-32 pair (18,19) negated | FAIL: minimum form value -3584 |
| `c2b_T_zero.json` | one T entry of width-32 pair (17,18) set to 0 | FAIL: minimum form value -832 |
| `c3_drop_solo8_w20.json` | solo d = 8 dropped at width 20 | FAIL: coverage missing 8 and 16 |
| `c3b_drop_pair16_17_w32.json` | pair (16,17) dropped at width 32 | FAIL: coverage missing 33 at h = 2 and more at h = 4..7; pair chain missing 16. The verifier then aborts on an internal assertion in the induction step, after logging the failures (exit status 1). |

I also ran `check_expanded.py` on c1b and c2. It rejects both ("uncovered sign vector pair at width 32" and "non-positive form value at width 32").

## Commands and timings

All runs used one core, sequentially, with venv Python and `-I`.
- `verify.py expanded.json`: 47 s, 73 of 73 records pass, ALL OK. With kernel enumeration extended to d = 26 (`DEEPMIN=25 DEEPMAX=26`): 152 s.
- `xcheck.py` (three-way V(P) cross-check on 46 distinct P): 108 s, all agree.
- Six corrupted-copy runs: 44 to 49 s each.
- `node check-expanded.mjs`: 1.0 s. `check_expanded.py`: 5.6 s.

## Script SHA-256

- `<session scratchpad>/exam-C/verify.py`: 49368394c1248fc131e1babd4b8c553d3fc6fe024a4f8bc46fc66562939a204f
- `<session scratchpad>/exam-C/xcheck.py`: 4f638392f9b779c34ff99583a579ff3c34b6b0897b4e3cc59acd10771e908bbb
- `<session scratchpad>/exam-C/corrupt.py`: 2246b8094746f846e491c7a8c9c15508a5de933142e2ada795975cc13954a2f1

`verify.py` was edited after its first run, to fix two bugs of mine: a range check wrongly applied to the T entries, and a flawed induction test. The hash above is of the final version used for all reported results.

## Not verified

- Section 2's Phi argument and Section 1's averaging argument were read, not machine-checked.
- Maximality of D at d = 27 (two width-28 extra records) was checked by the reduction only. The kernel route needs 2^27 enumerations, which is over the time limit.
- Nothing here bears on novelty, on the existence of Hadamard matrices of order 5, 6 or 7 (the slot counts are arithmetic only), or on anything outside the 73 records.
