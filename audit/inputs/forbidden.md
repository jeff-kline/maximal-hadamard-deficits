# Four forbidden deficits for maximal partial Hadamard matrices

Private candidate proof, 15 December 2026. One bounded pass. No independent examination or priority claim. The impossibility proof below is analytical and independent of all our construction notes. For the converse see [the finite constructions](expanded.md).

## Theorem

Let $4\mid n$ and let $A$ have $n-d$ mutually perpendicular sign rows of length $n$. If
$$
 d\in\{1,2,3,4,5,6,7,9,10,11,13\},
$$
then at least one more sign row is perpendicular to all rows of $A$.

In particular **none of the four deficits 9, 10, 11, 13 can occur for a maximal partial Hadamard matrix at any such width**. Starting with deficit $9,10,11$ one can successively add at least $1,2,3$ rows respectively. Starting with deficit 13 one can add at least one row. The argument does not promise completion at these four deficits. For deficits at most seven the iteration recovers [Verheiden's completion result](https://thesis.caltech.edu/2899/).

## Proof

Use the rational space $\mathbb Q^n$ with
$$
 (x,y)=x^Ty/n,\qquad Q(x)=(x,x).
$$
View rows as column vectors. A unimodular lattice is an integral lattice equal to its dual in its span. A vector $c$ in an integral lattice is characteristic if $(c,x)\equiv Q(x)\pmod2$ for all its vectors $x$.

**1. An ambient lattice with a specified characteristic vector.** Put $c=ne_1$. There exists a unimodular lattice $U$ in this rational space with $c$ characteristic.

Indeed by the four-square theorem write $n=a^2+b^2+f^2+g^2$. The matrix
$$
 \begin{pmatrix}
 a&-b&-f&-g\\
 b&a&-g&f\\
 f&g&a&-b\\
 g&-f&b&a
 \end{pmatrix}
$$
has mutually orthogonal rows of ordinary squared length $n$. Use $n/4$ copies on the diagonal to obtain an orthonormal basis for our scaled form. Its sum $s$ has $Q(s)=n=Q(c)$. If $s\ne c$, apply the rational reflection
$$
 x\longmapsto x-2\,\frac{(x,s-c)}{Q(s-c)}(s-c).
$$
It takes $s$ to $c$. The resulting orthonormal basis sums to $c$. Its integer span is the desired $U$, since $\sum k_i\equiv\sum k_i^2\bmod2$ for integral coefficients. This step needs no Hadamard matrix of order $n$.

**2. Insert the rows and force the coordinate parities.** Let $L$ be generated over $\mathbb Z$ by $c$, the rows of $A$, and
$$
 p_j=\frac n2(e_j-e_1),\qquad 2\le j\le n.
$$
It has full rank. It is integral, with $c$ characteristic. Here are all the checks. The sign rows are orthonormal. For any such row $a$,
$$
 (c,a)=a_1=\pm1,\qquad (a,p_j)=(a_j-a_1)/2\in\mathbb Z .
$$
Also
$$
 Q(c)=n,\quad (c,p_j)=-n/2,\quad
 (p_i,p_j)=\frac n4(1+\mathbf1_{i=j}).
$$
In particular $Q(p_j)=n/2\equiv(c,p_j)\bmod2$. The characteristic congruence holds on all generators and is additive modulo two on an integral lattice.

**3. Preserve the characteristic vector while making the lattice unimodular.** Set
$$
 M=L+(U\cap L^*).
$$
Both summands are integral and their mutual products are integral. The characteristic congruence for $c$ holds on both summands and hence on $M$. For full rational lattices, duality interchanges sums and intersections. Indeed $(B+C)^*=B^*\cap C^*$ directly, and applying this to the dual lattices gives the other identity by taking duals again. Thus
$$
 M^*=L^*\cap(U+L)= (L^*\cap U)+L=M,
$$
using $U^*=U$ and $L\subseteq L^*$. This automatically preserves $c$ because we started with the *same* characteristic vector on $L$ and $U$.

**4. Unit vectors are sign vectors.** For $x\in M$ with $Q(x)=1$, the characteristic congruence gives
$$
 x_1=(c,x)\equiv1\pmod2.
$$
Also $(x_j-x_1)/2=(p_j,x)$ is integral for every $j$. Hence every coordinate is an odd integer. Their squares sum to $n$, so every coordinate is $1$ or $-1$.

**5. Split off the given rows.** Their span over $\mathbb Z$ splits off orthogonally in $M$. Indeed subtracting $\sum_{a\text{ row of }A}(x,a)a$ from $x\in M$ subtracts an integral combination and leaves a vector orthogonal to all those rows. We have
$$
 M=\mathbb Z^{n-d}\perp K,\qquad K=M\cap\ker A .
$$
The first summand is written in the orthonormal row basis. Consequently $K$ is a positive definite integral unimodular lattice of rank $d$.

The classical low-dimensional lattice classification says that every such lattice has a vector of squared norm one for $1\le d\le7$ and $d=9,10,11,13$. See [Elkies, *Lattices and codes with long shadows*, pp. 645–646](https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/1995/0002/0005/MRL-1995-0002-0005-a009.pdf#page=3) and the [Nebe–Sloane table of highest minimal norms](https://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/unimodular.html). To read the former, for ranks below 16 the minimum characteristic norm is at least the rank minus eight. Thus every lattice without a unit vector in this range falls under the equality case listed on p. 646. The only positive ranks there below 16 are $8,12,14,15$. The rank-13 exclusion uses this classification, beyond the separate argument on p. 646 for ranks 9 through 11.

Apply this result to $K$. The unit vector it supplies is a sign vector by Step 4 and lies in $\ker A$, proving the theorem.

## Consequences with the previous certificates

Let $\mathcal D$ be the set of positive deficits attained by a maximal partial Hadamard matrix at **some** width divisible by four. Combining the theorem with [the width-32 family](expanded.md) gives exactly
$$
 \boxed{\mathcal D=\{8,12\}\cup\{14,15,16,\ldots\}.}
$$
Indeed take $h$ any sufficiently large power of two, so that a Walsh matrix of order $h$ exists and $19h$ reaches the requested deficit. Each admissible fixed deficit even occurs at every sufficiently large power-of-two width. The case of deficit zero, if included, is witnessed by a full Hadamard matrix. This statement quantifies over widths. It does not assert existence at every individual multiple of four.

More precisely let $D(n)$ be the set of deficits of maximal arrays at fixed width $n$. For any Hadamard order $h$ and any pair
$$
 (b,M)\in\{(28,16),(32,19),(36,21),(40,23)\}
$$
the previous constructions and the theorem give the exact spectrum
$$
 \boxed{D(bh)\cap[0,Mh]=\{0,8,12\}\cup([14,Mh]\cap\mathbb Z).}
$$
For the window $1\le d\le\lfloor n^{2/3}\rfloor$, intersect the displayed answer with that window. Since $b^2\le M^3$ it is contained in the proved range. When $\lfloor n^{2/3}\rfloor\ge13$ the number of attainable positive deficits in it is exactly $\lfloor n^{2/3}\rfloor-11$.

The lower bound of one additional row at deficit 13, and the lower bounds of one, two and three at deficits 9, 10 and 11, are sharp at these four families of widths. Delete the corresponding number of rows from a maximal array of deficit 12 or 8 to see that a greedy extension **can stop** after that many additions. This only concerns the length of a shortest maximal extension, not the largest number of rows that could be achieved by a different extension.

## Scope and attribution

The direct connection between rational lattices and Hadamard completion goes back at least to [Verheiden's 1978 dissertation](https://thesis.caltech.edu/2899/). His [1980 article](https://doi.org/10.1016/0097-3165(80)90028-X) is a priority check still to do in full. The short literature search here does not establish novelty of the lattice argument or of the four exclusions. The constructive converse uses the earlier 73 finite certificates. No search failure enters the impossibility proof.

