# Prescribing the deficit at four families of Hadamard orders

Private follow-up, 15 December 2026. Candidate theorem with finite certificates. No independent audit or priority claim. The [earlier result](spectrum.md) used a sufficient condition about a sum of kernels. The present proof is self-contained given the [finite data](expanded.json) and [their checker](check-expanded.mjs).

## The result

Call a set of mutually perpendicular sign rows maximal if no sign row of the same length is perpendicular to the entire set. Its deficit is the length minus the number of rows.

Let $h$ be **any** Hadamard order, including 1 and 2. At length $n=bh$, the following deficits occur for maximal sets.

| $b$ | Individual deficits | Every integer in this interval |
|---:|---:|---:|
| 28 | 8, 12 | $14\le d\le 16h$ |
| 32 | 8, 12 | $14\le d\le 19h$ |
| 36 | 8, 12 | $14\le d\le 21h$ |
| 40 | 8, 12 | $14\le d\le 23h$ |

At each length a full Hadamard matrix exists as well. In particular at width $32h$ the previous restrictions $h\ge16$ and $22\le d\le19h-180$ disappear. The previous list also included several isolated small deficits, but missed 21. At all four families this proof reaches every integer from 14 through the given upper endpoint.

Write $M$ for the corresponding multiplier $16,19,21,23$. Since $b^2\le M^3$, one has $(bh)^{2/3}\le Mh$ for all $h\ge1$. Consequently among the $\lfloor n^{2/3}\rfloor$ positive deficits through that bound at most 11 are missed. In this window the only cases above 7 left unsettled by our construction are those of $9,10,11,13$ that lie in the window. The [completion result cited in the earlier note](https://doi.org/10.1016/0097-3165(78)90019-5) excludes 1 through 7. No optimality of the large endpoints is claimed.

As additional finite ranges, when $h\ge2$ is a Hadamard order, the same method gives 8, 12 and every integer from 14 through 20 at length $20h$, and 8, 12 and every integer from 14 through 26 at length $24h$.

## 1. A test for mixing two maximal sets

Let $w_1,\ldots,w_h$ be the rows of a Hadamard matrix. Call the subspace of rows $v\otimes w_i$ for $v\in\mathbb R^b$ slot $i$. Different slots are orthogonal. At an ordinary slot take the rows $v\otimes w_i$ for $v$ ranging over an orthogonal sign array $C_i$ of width $b$. A full slot uses a square Hadamard matrix of order $b$. The deficits add.

For an additional sign row reshape it as a $b\times h$ matrix $X$. At ordinary slots $C_iXw_i^T=0$. If the row spaces of all $C_i$ contain the rows of a common matrix $P$, then $PX=0$ since the $w_i$ form a basis. In particular each column of $X$ belongs to
$$
 \mathcal V(P)=\{x\in\{-1,1\}^b:Px=0\}.
$$

**Bilinear test.** Suppose stacking $P$ over $A$, or $P$ over $B$, gives two orthogonal sign arrays of width $b$. Suppose there is a real matrix $T$ such that
$$
 (Ax)^T T(Bx)>0\qquad\text{for every } x\in\mathcal V(P). \tag{1}
$$
Then these two arrays and full slots can be used in any proportions. Indeed every column of a possible $X$ makes the left side positive, whereas the sum over columns is
$$
 \frac1h\sum_{i=1}^h (AXw_i^T)^T T(BXw_i^T)=0,
$$
since at least one factor vanishes at each slot. This is a contradiction. The case of one maximal array and full slots alone follows directly from $PX=0$ with that entire array as $P$.

For example, the width-32 record with deficits 18 and 19 has twelve common rows. The extra rows are two rows $a_1,a_2$ on one side and one row $b_1$ on the other. On every sign vector perpendicular to the common rows the two numbers $(-11a_1+3a_2)x$ and $b_1x$ have the same strict sign. Thus all mixtures are maximal. A single row pair from the two arrays need not have this property.

## 2. Using two slots together

Select two rows $w_1,w_2$ of the order-$h$ matrix. For a sign row $(u,v)$ of length $2b$ put
$$
 \Phi(u,v)= u\otimes (w_1+w_2)/2+v\otimes(w_1-w_2)/2.
$$
At each coordinate of the second factor, exactly one coefficient is a sign and the other is zero. Thus the result is sign-valued. Products are multiplied by $h/2$, and the image lies in the chosen two slots. The patterns $w_1=w_2$ and $w_1=-w_2$ each occur $h/2$ times.

Take a maximal width-$2b$ array $D$ in these two slots via $\Phi$, and fill every other slot fully. Any sign row perpendicular to those full slots is in the image of $\Phi$ and its inverse is sign-valued by the occurrence of both patterns. It would extend $D$. This transfers the deficit of $D$ for any $h\ge2$ without a Hadamard assumption at $h/2$. In particular the width-64 array with 43 rows supplies deficit 21 for all $32h$ with $h\ge2$.

**Allowing other incomplete slots.** The records marked 'extra' combine such a $D$ with arbitrary copies of a second array $C$ in other slots, plus full slots. The following hypotheses suffice.

* $D$ contains $(p,p)$ and $(p,-p)$ for every row $p$ of $P$.
* $C$ consists of $P$ and some additional rows $A$, and is an orthogonal sign array.
* The map $x\mapsto Ax$ is injective on $\mathcal V(P)$, including both signs of every vector.

To prove this, again suppose an extra sign row $X$ exists. The first condition supplies $PXw_i^T=0$ for both chosen indices. All other slots give the same equations, so $PX=0$. Next $AXw_i^T=0$ for $i>2$. Hence the columns of $AX$, multiplied individually by the corresponding signs of $w_1$, are constant within each of the two pattern classes defined by $w_1w_2$. By injectivity on the sign columns satisfying $Px=0$, the same holds for the columns of $X$. Consequently $X=\Phi(u,v)$ for signs $u,v$ and would extend $D$, impossible. If the two deficits are $d,e$, this realizes $d+je$ for $0\le j\le h-2$. This extra mixing step is used at $b=28$.

## 3. Finite check and induction

Run `node check-expanded.mjs` from this directory with no packages or network access. The sole input is `expanded.json`. Bit $j$ of a mask is 1 for a negative sign at position $j$, starting with bit zero. Each width includes a full orthogonal basis, checked by all row products. Every certificate gives $P$ first. The remaining lists have the following meanings.

| Record | Remaining lists | Attainable deficits |
|---|---|---|
| solo | Additional rows $A$ | $id$ for $0\le i\le h$ |
| pair | $A,B$, then the entries of $T$ in row order | $id+je$ for $i,j\ge0,\ i+j\le h$ |
| double | Successive mask pairs for the remaining rows of $D$ | $d$ if $h\ge2$ |
| extra | $A$, then the same paired encoding for $D$ | $d+je$ for $0\le j\le h-2$ |

The checker verifies the dimensions, orthogonality and deficits. It enumerates $\mathcal V(P)$ up to sign by matching the distances on two halves. The first two rows of $P$ force half of each half to be negative. The 32-bit hash only locates potential matches. All collisions are retained, and every returned vector is checked by exact dot products. For a pair the checker tests (1) on the entire resulting list, sufficient because (1) is invariant under global negation. For a double or extra record an extension of $D$ would have both halves in $\mathcal V(P)$ by adding and subtracting the equations of the paired common rows. All possible pairs of halves are tested, fixing one overall sign. For extra records both signs are included in the injectivity check.

Masks are split into halves of at most 20 bits before bitwise operations. Products in the bilinear check sum at most $40^2$ integers bounded by $40^2\cdot10^6$ in absolute value, safely within exact integer arithmetic. The verifier checks 73 records across the six widths. The exploratory search and its choice of coefficients are unnecessary to verify the result.

For $b=28,32,36,40$ the checker verifies coverage directly for slot counts $1,2,4,5,6,7$. The arithmetic tests for 5, 6 and 7 are convenient even where no such Hadamard matrix exists. Order 3 is impossible because the dot product of two length-three sign rows is odd. For each $14\le j<M$ there is also a certified pair $(j,j+1)$. Thus with $h$ slots every integer from $14h$ through $Mh$ occurs, by varying the number of copies of the second array in each consecutive pair. All earlier arithmetic representations persist with extra full slots. Since $7M+1\ge8\cdot14$, the intervals overlap or abut at the induction step for every $h\ge8$. This is induction on the allowable slot counts in the formulas alone and uses no Hadamard matrix of order $h-1$. The two supplemental ranges at widths $20h,24h$ are checked at slot count 2 and persist with any larger number of slots.

The result applies at the factorizations in the statement. It does not settle the exact window at every large multiple of four. No change to the separate two-thirds release is required.

