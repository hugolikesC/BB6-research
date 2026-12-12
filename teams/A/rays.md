# How often can a safe semilinear set be visited?

Use the positive-pair system of [the obstruction](../../deciders/ternary/obstruction.md), with guards $A(x,y)=(x-y,3y)$ for $x>y$ and $B(x,y)=(3x+1,y-x)$ for $y>x+1$. Stop at $y=x$ or $y=x+1$. Time here counts **arithmetic steps**.

**Theorem.** In any block of $N\ge1$ consecutive points of any positive trajectory, the number of visits to a fixed safe semilinear set $S$ is $O_S(\sqrt N)$, uniformly over starts and block positions. This also holds for finite unions of translates of arbitrary additive submonoids of $\mathbb N^2$ if the union is safe. For a finite trajectory use only points up to the stop.

A [separate six-visit argument](returns.md) improves the bound to $O_S(\sqrt{N/\ln(2+N)})$, with $O(N^{1/3})$ for a class of directions. It uses the return determinant estimate below.

Here is an independent derivation. The modular part gives an exact distribution in a full period. The ray bound quantifies the bounded-gap obstruction without a finite transition graph.

## Modular lifting as a balanced period

For the modular calculation use the unguarded formula for $B$. For $M\ge1$, write $e=v_3(M)$ and
$$
 L(M)=2M\prod_{\substack{p\mid M\\p\ge5\ {\rm prime}}}(p-1).
$$
For **every integer** pair $(x,y)$, the output difference (first minus second coordinate) of $B^k(x,y)$ modulo $M$ is periodic for $k\ge e$ with period $L(M)$, not necessarily minimal. Every residue occurs exactly $L(M)/M$ times in every such full period.

Indeed the iterates have coordinates
$$
 x_k=\frac{3^k(2x+1)-1}2,\qquad
 y_k=y-\frac{(3^k-1)(2x+1)}4+\frac k2 ,
$$
as follows by summing the first-coordinate recurrence. For $M=3^e$ and $k\ge e$, their difference is $-y-(2x+3)/4-k/2\bmod M$. The coefficient of $k$ is a unit when $e>0$. The case $M=1$ is trivial.

Otherwise take $p$ the **largest prime other than 3** dividing $M$, $h=v_p(M)$ and $K=L(M)/p$. Then $L(M/p)\mid K$. If $p\ge5$, $v_p(K)=h-1$ because all the factors $\ell-1$ in the product are smaller than $p$. Also $(p-1)p^{h-1}\mid K$, so $3^K\equiv1\bmod p^h$. If $p=2$, then $M=2^h3^e$ and $K=2^h3^e$. Factoring successive differences of squares from $3^2-1=8$ and using the odd multiplier gives $v_2(3^K-1)=h+2$. In either case $B^K$ fixes the first coordinate and increases the second by $K/2\bmod p^h$, with $v_p(K/2)=h-1$.

By induction, shifting $k$ by $K$ preserves the difference mod $M/p$. The $p$ shifts $0,K,\ldots,(p-1)K$ therefore give all $p$ lifts of that residue modulo $M$. Shifting by $pK$ restores the value. The first $K$ terms starting at any $k\ge e$ consist of whole periods mod $M/p$, so counting these lifts proves exact balance. In particular one can impose any prescribed output difference at any sufficiently late starting threshold $k_0\ge\max(1,e)$ using $k_0\le k<k_0+L(M)$.

### Least eventual period

The shorter argument in the revised [obstruction](../../deciders/ternary/obstruction.md) gives an alternative exact count. Let $P$ be the minimal cycle length of $x_i$ mod $M$ after its transient, $D_i=x_i-y_i$, $J=\sum_{t=1}^P x_{i+t}$ for one such turn, and $g=\gcd(J,M)$. For $M>1$ one has $g<M$. Indeed $2J+P=3(x_{i+P}-x_i)$ gives this directly if $P<M$. If $P=M$, a fixed point at $(M-1)/2$ rules out odd $M$, and for even $M$ the sum of all residues is $M/2$ mod $M$.

The least eventual period of $D_i$ mod $M$ is **$PM/g$**. Any period of $D$ is a period of $x$ on a tail since $x_{i+1}=D_{i+1}-D_i$. Each full turn shifts $D$ by $J$, whose order is $M/g$. Moreover every residue occurs exactly $P/g$ times per minimal period. To see this by induction on $M$, modulo $g$ the sequence $D$ has period $P$ on the tail. By induction it is balanced over its own least period, hence over $P$ as well since the least period divides every period. From each of those $P$ phases the next $M/g$ turns give every lift of its residue mod $g$ once. For modulus 1 the claim is immediate. This also bounds the waiting time on the eventual cycle by $M^2$.

## Strict halting rays

Fix any residue pair $s\bmod M$ and any nonempty open direction interval $I\subset(0,1)$, where direction is $x/(x+y)$. For homogeneous inverse steps, the maps $(1+2r)/(2+r)$ and $r/(3-r)$ send $[0,1]$ to $[1/2,1]$ and $[0,1/2]$ respectively. Both have derivative bounded by $3/4$. Start at an interior point of $I$ and repeatedly choose a covering interval and pull the point back. The nested cylinders have length $\le(3/4)^d$ at depth $d$. Thus some prefix $P$ in **forward execution order** has inverse cylinder closed inside $I$. Appending any further letters only shrinks it.

Apply the modular result to the unguarded image $P(s)$ to append a positive run of $B$'s. The resulting word $W$ has output difference $p x-q y+c$ vanishing at $s\bmod M$. Starting at $(p,q)=(1,1)$, prepending a letter updates the pair to $(p,p+3q)$ or $(3p+q,q)$. Both entries stay positive and $1\bmod3$. No prime $\ell\ne3$ can start dividing both since the updates are invertible modulo $\ell$. Hence $\gcd(p,q)=1$.

Solve $p u-q v=-(p s_x-q s_y+c)/M$ over the integers by Bézout. The resulting progression
$$
 z_j=s+M(u,v)+j M(q,p)
$$
has equal terminal coordinates. Its direction vector is a positive multiple of the inverse homogeneous image of $(1,1)$, since the inverse matrices preserve positivity and this preimage solves $p x-q y=0$. At every step, the intermediate direction vector is strictly positive. For an $A$ input its first minus second coordinate is the positive next first coordinate. For a $B$ input its second minus first is the positive next second coordinate. Thus **each** affine inequality $x>0$, $y>0$, $x-y>0$ on $A$ or $y-x-1>0$ on $B$ has strictly positive slope in $j$, as does terminal positivity. A single maximum over these finitely many thresholds suffices. For all sufficiently large $j$ the initial direction is in $I$ and the entire prefix is strict up to a first hit of equality. The same proof works for any prescribed initial execution word before choosing the $B$ tail if its cylinder lies in $I$.

If a component $s+\mathcal M$ of $S$ contains two independent periods $u,v$ of its additive submonoid, use $M=|\det(u,v)|$ and take the closure of $I$ strictly between their directions. All sufficiently large $z_j-s$ in the displayed progression then lie in the positive cone on $u,v$. Both basis coefficients are integers by the adjugate formula and coordinatewise divisibility by $M$. This puts halters in the component. Therefore every safe component is contained in a singleton or a rational ray $p+\mathbb N v$ with $v\ne0$ a nonnegative integer vector. One may take a primitive generator even for an infinitely generated monoid. No reachability assumption on $s$ is needed.

## A quantitative return bound

Write $S_i=x_i+y_i$, distinct from the set $S$. First, for every valid time $i$,
$$
 i\le(1+\log_{6/5} S_i)\log_3 S_i. \tag{1}
$$
In any run of $k$ equal letters the smaller input coordinate at the start increases at least by a factor $3^k$ by the end (the coordinate is tracked even after it becomes the larger one). Hence $k\le\log_3 S_i$ for any run in the first $i$ steps. Immediately before an $A$ followed by $B$ we have $x<4y$, and before $B$ followed by $A$ we have $y\le4x$ by integrality. At each such switch the first step of the two multiplies the sum by at least $6/5$. The sum increases on all other steps. There are at most $\log_{6/5}S_i$ switches, proving (1).

Suppose $p+jv$ on a fixed ray returns to that ray after $k\ge1$ steps. Let $z\mapsto Lz+c$ be the corresponding word. We claim that $\det(v,Lv)\ne0$. Otherwise $v$ is an eigenvector of $P=3^k L^{-1}$, a product of
$$
 X=\begin{pmatrix}3&1\\0&1\end{pmatrix},\qquad
 Y=\begin{pmatrix}1&0\\1&3\end{pmatrix}.
$$
Modulo 3 the two matrices have identical rows within each matrix, each row summing to 1. Thus a product reduces to its rightmost factor mod 3 and has trace $1\bmod3$. Its determinant is $3^k$. An eigenvalue on a nonnegative integral direction is rational, hence integral by the monic characteristic polynomial. It is positive because each factor increases the coordinate sum by a factor in $[2,3]$. The other eigenvalue is an integer too, so the two are powers of 3. The trace condition forces them to be $1$ and $3^k$. On $v$ the eigenvalue must be $3^k$, requiring equality in the upper factor 3 at **every** step. This requires only $X$ on the horizontal axis, or only $Y$ on the vertical axis. In the first case $A^k$ triples the positive fixed second coordinate at every step, and in the second case $B^k$ more than triples the positive fixed first coordinate. Neither can return. This proves the claim.

The determinant is thus a nonzero integer. Taking determinants with $v$ in the return equation gives
$$
 j\le|\det(v,Lp+c-p)|\le \|v\|_1(2\|p\|_\infty+1)3^k .
$$
Indeed the row-sum norm of each linear letter is at most 3 and the translation has sup norm at most 1, so $\|c\|_\infty\le(3^k-1)/2$. Consequently $S_i\le C3^k$ at the earlier visit, with $C=(2\|p\|_\infty+1)(1+\|v\|_1^2)$. Inserting this into (1) gives $i\le Dk^2$ for $D=L_0(1+L_0\log_{6/5}3)$, $L_0=1+\log_3 C$.

In a block starting at time $t$, let $i_1<i_2<\cdots$ be visits to this ray. Then $i_{j+1}-i_j\ge\sqrt{(i_j-t)/D}$. By induction $i_j-t\ge (j-1)^2/(9D)$, using distinctness for $j=2$ and $3(j-1)\ge2j-1$ for $j\ge2$. Thus there are at most $1+3\sqrt{D(N-1)}$ visits to this ray in $N$ consecutive points. Singletons occur at most once. Summing over the finite cover proves the theorem. $\square$

At the two checkpoint families the maps to pairs are affine for each Boolean label. Safe labels map to safe positive pairs by the reductions, and each nonterminal macro advance uses one or two arithmetic steps. Consequently $N$ successive such checkpoints on an infinite run map to a subset of at most $2N$ consecutive arithmetic points, with distinct indices. The same $O_S(\sqrt N)$ bound holds for semilinear safe label sets in this sampling. It makes no claim about sampling at arbitrary raw-tape times.
