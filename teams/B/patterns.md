# Repetitions and nonlinear safety certificates

All times in this file count strict arithmetic moves. Both finite prefixes and infinite paths are allowed. Put $z_i=(m_i,n_i)$, $S_i=m_i+n_i$ and
$$
H_i=33\max(m_i,n_i)+43\min(m_i,n_i)+109,\qquad R=43/33.
$$
As proved in [Orbit.lean](Orbit.lean), $33S_i\le H_i$ and $H_{i+1}\le R H_i$. Here $R^4<3$. The linear parts of the forward maps are
$$
L_A=\begin{pmatrix}1&-1\\0&3\end{pmatrix},\qquad
L_B=\begin{pmatrix}3&0\\-1&1\end{pmatrix}.
$$
Use execution order for words, so $L_{AB}=L_B L_A$. Each determinant is 3.

## An integer area test

**Theorem 1.** Suppose a block beginning at time $i$ has length $L\ge 2p$, period $p\ge1$, and both letters occur. With $j=i+L$,
$$
3^{L-2p}\ \le\ |\det(z_{j-p}-z_{j-2p},z_j-z_{j-p})|\ \le\ S_jS_{j-p}
 \ \le\ (H_i/33)^2R^{2L-p}.                                        \tag{1}
$$
If the block is constant, $3^L\le S_j$ instead. In particular **every** periodic block, including a block of length less than $2p$, satisfies
$$
 L\le4p+4\log_3 H_i.                                               \tag{2}
$$

**Proof.** Let $V$ denote the first $p$ letters, and set $v=z_{i+p}-z_i$. This is nonzero since $S$ increases strictly. The second difference is $L_V v$, as the two periods have the same translation. A mixed product $L_V$ has no rational eigenvector. To see this, put $P=3^p L_V^{-1}$. Its factors are
$$
 X=\begin{pmatrix}3&1\\0&1\end{pmatrix},\qquad
 Y=\begin{pmatrix}1&0\\1&3\end{pmatrix}.
$$
Modulo 3 both are rank one with identical rows summing to 1, so a product reduces to its rightmost factor and has trace 1 modulo 3. The column sums of a product containing both factors are strictly between 1 and $3^p$. Each factor expands the sum of a nonnegative vector by a factor in $[2,3]$, and equality at 3 throughout would require the same extremizing axis throughout. A rational eigenvector would give two rational, hence integral, eigenvalues. Their product is $3^p$, so the trace condition and positivity of the trace force $1,3^p$. But $3^p$ exceeds the maximum column sum. This is impossible. The argument is also useful in [Team A's ray analysis](../A/rays.md).

Thus $\det(v,L_V v)$ is a nonzero integer. The three points at offsets $0,p,2p$ follow the same next $L-2p$ letters. At every such step both difference vectors transform by the same matrix, multiplying the determinant by 3. This proves the first inequality. For the second, the first two points lie in the closed triangle with vertices $0,(S_{j-p},0),(0,S_{j-p})$ and the last lies in the analogous triangle of size $S_j$. Signed double area is affine in each vertex separately. Testing vertices of these triangles bounds its absolute value by $S_jS_{j-p}$. The growth bound gives the last inequality. On a constant block the coordinate being expanded grows at least as $3^L$ from at least 1. Taking logarithms and using $R<3^{1/4}$ proves (2) in both cases. $\square$

**Seed consequence.** Neither assigned start can have a prefix of length $L\ge17p/5$ with period $p$. For $p\ge1850$ and $L\ge17p/5$, (1) contradicts
$$
449^2\,43^{29\cdot370}<33^{29\cdot370+2}\,3^{7\cdot370},
\qquad 43^{29}<33^{29}\,3^7.
$$
Indeed $3^{L-2p}/R^{2L-p}$ is increasing in $L$ and at $17p/5$ equals $(3^7/R^{29})^{p/5}$. The starts have mixed first three letters. The first 6,300 moves suffice to test every smaller period, using exact integer arithmetic in [check.py](check.py). The second orbit starts with $(AB)^3$, so the analogous claim with 3 is false. No periodic tail is possible for **any** positive infinite orbit by (2). Ordinary nonperiodicity alone would give no exponent bound.

## Beyond semilinear sets

Consider a set $C$ in the positive integer quadrant described by a fixed finite Boolean combination of polynomial sign tests in $m,n$ and residue tests modulo fixed integers. Polynomial coefficients may be real. Equality, strict signs and complements are allowed. The residue tests may be arbitrary subsets of residue pairs. Assume **every member is safe**, meaning that the guarded trajectory never stops. We invoke the cone-density lemma from [the shared proof, §1](../../deciders/ternary/obstruction.md), also given in [the independent review](../A/rays.md). This is the only part of the argument here using that lemma.

**Theorem 2.** Such a set cannot cover even a bounded-gap subsequence of any infinite trajectory. There are constants $a>0,B>0$ depending on the description such that, for every sufficiently large $H_N$, **every** window from $N$ through $N+\lceil B\log_3 H_N\rceil$ existing in the trajectory contains at least $\lfloor a\log_3 H_N\rfloor$ consecutive points outside $C$. The same applies to finitely many such safe sets by taking their union.

**Directions at infinity.** For each nonconstant polynomial $P$ of degree $b$, let $g_P(r)$ be its top homogeneous part at $(r,1-r)$. A nonzero homogeneous polynomial cannot vanish on that whole line. Let $D$ consist of 0, 1, and all real roots of these univariate polynomials in $[0,1]$. Constant tests are immaterial. For $z=(m,n)$ write $S=m+n$, $r=m/S$. Uniformly,
$$
 P(m,n)/S^b=g_P(r)+O_P(1/S).
$$
If $r$ stays outside distance $K S^{-\tau}$ of $D$, where $\tau=1/\max(1,\max_P\deg P)$ and $K$ is sufficiently large, every sign equals that of its leading part. Indeed a root of multiplicity $h$ gives a local lower bound proportional to distance to the power $h$, and away from the roots the continuous absolute value is bounded below. If any large point of $C$ occurred with all these signs controlled, the same signs would hold throughout a fixed smaller open cone sufficiently far out inside its component of $[0,1]\setminus D$. Fix the point's residue pair modulo a common multiple. All those lattice points in the cone would lie in $C$, contradicting cone-density of halters. Thus each sufficiently large visit is within $O_C(H^{-\tau})$ of one of the finitely many directions in $D$, since $H\asymp S$.

**Finite windows of branch words.** This part applies to any set whose visited directions lie within $K' H^{-\tau}$ of a fixed set $D$ of $r\ge1$ real directions, with $0<\tau\le1$. Put
$$
 b=\log_3 H_N,\quad W=\lceil 10 b\rceil,\quad
 J=\lfloor\tau b/2\rfloor,\quad h=\lfloor J/(16r)\rfloor,\quad
 P=2rh,\quad L=J-h.
$$
We prove that every window from $N$ through $N+W$ contains $h$ consecutive misses once $b$ is large enough. In particular $h$ grows linearly in $b$.

For any actual length-$J$ branch word, consider the closed interval of input directions of the **homogeneous** system, using either branch at a tie. Its inverse maps on directions are
$$
 \alpha(s)=\frac{1+2s}{2+s},\qquad \beta(s)=\frac{s}{3-s}.
$$
Every derivative is between $1/3$ and $3/4$. Thus the $2^J$ intervals partition $[0,1]$ with disjoint interiors, and each has length at least $3^{-J}$. At any actual step at or after $N$ the direction of the affine output differs from its homogeneous counterpart by at most $1/S_N$, since the translation adds at most 1 to one coordinate and the sums increase. Composing the inverse maps and summing the geometric errors shows that a point realizing the word lies within $3/S_N$ in direction of its homogeneous interval.

At a visit in the window, $H_i\ge33 S_N$ and $H_N\le 43 S_N+109$. Therefore an interval used at a visit meets the neighborhood of some $\gamma\in D$ of radius $O_C(H_N^{-\tau})$, including the inverse error just estimated. This neighborhood has length strictly less than $3^{-J}$ for large $b$. It meets at most two intervals. So among visits for which the next $J$ letters exist there are at most **$2r$ possible length-$J$ words**. This argument also covers directions exactly on a partition boundary.

Suppose there were no $h$ consecutive misses. Every length-$L$ word starting at an index in
$$
 I=[N+h,N+W-J]\cap\mathbb Z
$$
is a subword of one of those $2r$ words starting at a visit at most $h-1$ indices earlier. There are at most $P$ distinct length-$L$ words on $I$. In every block of $P+1$ consecutive starts $i,\ldots,i+P$ in $I$ two length-$L$ words coincide. Subtracting their starting indices gives a period $p\le P$ for the whole interval of letters $[i+P,i+L)$. Each of these intervals has length $L-P$, and successive ones overlap by at least $2P$ since $P\le J/8$ and $h\le J/16$.

The union is periodic with the period $p$ of the first interval. Indeed when adjoining one new letter at index $j$ using an interval of period $q\le P$, its value equals that at $j-q$ by the new interval, then at $j-q-p$ by the old one, then at $j-p$ by the new one. The overlap guarantees all three comparisons. The union thus gives a periodic block of length $W-2h-2P$ starting at $i_0=N+h+P$. By (2) this length is at most
$$
 4P+4\log_3 H_{i_0}\le 4P+4b+h+P.
$$
But $h\le b/32$ and $P\le b/16$, so this is impossible. This proves the window claim and hence the theorem. $\square$

The same counting proof allows directions chosen anew for each window. It even allows $r=o(\log H_N)$ intervals of width $O(H_N^{-\tau})$, with the indicated shorter gaps of order $(\log H_N)/r$. This quantitative conclusion needs no algebraicity of the directions.

The Boolean label in each of the two shared machine reductions gives finitely many affine coordinate changes at its specified checkpoints. The inverse coordinate changes on their images are also affine, so the same exclusion applies to safe polynomial-and-congruence descriptions there, with the bounded one- or two-step sampling of live trajectories. It does not concern arbitrary raw tape samplings or auxiliary unbounded witness variables. In particular allowing existential integer quantification over polynomial predicates is outside this theorem.

## Relation to the other teams' results

The independently developed [coordinator's phase obstruction](../../cones/phase.md) also excludes bounded-gap coverage by polynomials and includes polynomial phases. The contribution above is the finite determinant bound and the **quantitative log-scale hole in every window**. That quantitative argument applies to the phase theorem as well, using its phase approximation lemma. For ordinary signs take the leading-form roots as above. For each phase endpoint, separate the real coefficients of the corresponding equality into their rational basis components as in §3 of that proof. Each nonzero nonconstant component forces direction distance $O(H^{-1/b})$ from finitely many roots at equality, where $b$ is its degree. The other components are impossible or reduce to residue tests. Outside the resulting finite collection of power-width neighborhoods, exact endpoint tests can all be preserved by a modulus. Strict comparisons have some positive margin at this one point. The phase lemma then gives a halter with the same truth values, contradicting safety. This is precisely the hypothesis used by the finite-window proof.

The [extension to real linear phase comparisons](../A/phase.md) works identically here. Its additional necessary equalities require a polynomial to be bounded by a fixed constant. For positive degree $b$ this again gives distance $O(H^{-1/b})$ from the finitely many leading roots by division by $S^b$. No quantitative equidistribution estimate is needed.
