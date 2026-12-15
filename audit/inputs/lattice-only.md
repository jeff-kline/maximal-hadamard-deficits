# Read-only proof examination

Work in a fresh context. Review only this mathematical argument and any independently chosen mathematical sources. Do not read the project directory, release brief, prior assessments, other reports or search logs. No edits to project files. No email or outreach. Return your full report in the final message. The coordinator will save it as audit/lattice.md in the candidate repository.

## Question

For a positive multiple of four $n$ and $0<d\le n$, let $A$ have $n-d$ mutually orthogonal rows in $\{-1,1\}^n$. Does the following proof show that $\ker A$ contains a sign vector whenever $d\in\{1,2,3,4,5,6,7,9,10,11,13\}$?

Try to refute each step. Check every scale, integrality and parity claim and the hypotheses of any result used. Separate what follows from the argument from what requires an external theorem. Independently locate and cite the precise external input or leave the affected cases conditional. State the strongest conclusion you can justify, the first unsupported inference if any, and a counterexample if found. Give a verdict for each step with line or equation references. Identify any additional assumptions.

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

**6. External input to verify.** The proof requires that a positive definite integral unimodular lattice of rank $d$ in the indicated set always contains a vector of squared norm one. If so, take such a vector in $K$ and apply Step 4.
