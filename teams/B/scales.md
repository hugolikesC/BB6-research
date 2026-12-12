# A uniform restriction on strings of long runs

This note gives a different kind of restriction from the [quadratic inverse bound](runs.md). It applies to actual trajectories and to any integer inverse path from either stopping diagonal read in forward order. The proof is mathematical and uses the $p$-adic Subspace Theorem. It gives no numerical threshold.

Use $X=2m+1$, $Y=2n$, $F=X+Y$. Recall that $A$ sends $(X,Y)$ to $(X-Y,3Y)$ and $B$ sends it to $(3X,Y-X+1)$. Throughout this note $X$ is positive odd and $Y$ positive even. Put $L=\log_3 F_{\rm end}$ for the path being considered.

**Theorem.** Fix $\epsilon>0$ and $\eta>0$. In every sufficiently large path, select any string of runs of length at least $\epsilon L$ each with **at most one intervening letter** between successive selected runs. Their total length is at most
$$
                             (11+\eta)L.                               \tag{1}
$$
Here sufficiently large means that $F_{\rm end}$ exceeds a threshold depending only on $\epsilon,\eta$. Runs are maximal within the path. In particular for either stopping diagonal one can use $F_{\rm end}=4t+2d+1$.

The elementary bound $r\le L$ on each run length $r$ does not by itself bound the number in a string. Inequality (1) rules out arbitrarily many adjacent runs that each use a fixed fraction of the final digit length. The constant 11 is independent of that fraction. The argument does not cover arbitrary intervening words, or bound the number of different such strings in the path.

### Proof outline

A long run has a multiplier $3^r$. Over a sequence of proposed counterexamples we treat powers whose exponents differ by a positive fraction of $L$ as distinct monomials. The coefficients are allowed to have subexponential height. The Subspace Theorem forces a linear relation with bounded exponents between the two initial coordinates and 1. It also controls the exponents of that relation as it is carried forward. We then use the exact extent of a finite polynomial after reduction modulo 2. On a string as in (1), that extent would exceed the available range of exponents.

## 1. The limiting algebra and the run equation

Suppose (1) fails with $L\to\infty$. Take the shortest initial part of the selected string exceeding $(11+\eta)L$. Since each run costs at least $\epsilon L$, we can pass to a subsequence where the number of selected runs is fixed, say $k+1$, and all letters and intervening words are fixed. Write $r_i$ for their lengths, $0\le i\le k$. Pass to limits
$$
               r_i/L\longrightarrow\alpha_i\in[\epsilon,1],
           \qquad S=\sum_{i=0}^k\alpha_i\ge11+\eta.                   \tag{2}
$$

Use the initial counters in the order $P_0,c_0$ of major and minor at the first selected run. At each selected run $P_i,c_i$ use that run's order. Write $e_i=0$ for $A$ and $e_i=1$ for $B$. For $i<k$ let $\delta_i=0$ or 1 be the number of intervening letters. Set $\delta_k=0$ for convenience. The exact equation [derived from the run formulas](runs.md#3-a-divisibility-test-within-a-group) at interior indices $1\le i<k$ is
$$
 (Q_i-a_i)c_i
   =2Q_{i-1}c_{i-1}+2s_i c_{i+1}+d_i,\qquad
 Q_i=3^{r_i+\delta_i},                                                  \tag{3}
$$
where
$$
 a_i=1-6\delta_{i-1},\quad s_i=2\delta_i-1,\quad
 d_i=6\delta_{i-1}(1-e_i)+2e_i r_i-2\delta_i(1-e_i).
$$
In particular $a_i$ is odd, $s_i=\pm1$ and $d_i$ is even. Each $c_i$ and each $3^{r_i}c_i$ is a coordinate on the path, at the start and end of that run respectively.

**Sequences.** We work in a countable field of rational sequences, identifying sequences equal for all sufficiently large indices. Here are details to avoid any assumption that the entire space of sequences is a field. Include the coordinates, lengths, all $3^{r_i}$, and $3^{\lfloor\gamma L\rfloor}$ for $\gamma$ in the rational span $\Gamma$ of $1,\alpha_0,\ldots,\alpha_k$. Include all cuts of the selected path at a rational multiple of $L$ strictly inside its length, with the index rounded down, and the lengths and powers in the corresponding partial runs. Every exponent divided by $L$ has a limit in $\Gamma$ after taking subsequences to stabilize the segment containing each cut. Use a diagonal subsequence for the countably many rational polynomials in these data, on which each is either eventually zero or eventually nonzero. This is done successively for the first, second and subsequent conditions, always retaining an infinite subsequence, then taking the diagonal. Taking quotients by nonzero elements now gives a field $E$ of eventual sequences.

Let $K\subset E$ be those elements of rational height $3^{o(L)}$. Height is the larger absolute value of numerator and denominator in lowest terms. This is a field by the elementary height estimates for sums, products and reciprocals. In particular the lengths are in $K$. Every nonzero element of $K$ and its inverse have real and 3-adic absolute values at most $3^{o(L)}$.

**Monomials.** Write $R$ for the ring of finite sums of powers $3^{\lfloor\gamma L\rfloor}$ with coefficients in $K$, $\gamma\in\Gamma$. Combining two powers introduces only a factor in $K$. Arbitrary available powers $3^u$ with $u/L\to\gamma$ give the same monomial up to a coefficient in $K$, including the $Q_i$ at degree $\alpha_i$. A nonzero sum grouped by distinct degrees has a unique highest degree by real dominance, so these expansions are unambiguous. Let $\mathcal F$ be the fraction field of $R$.

On any finitely generated subgroup of degrees, choose a free abelian basis. This is possible since a finitely generated subgroup of the reals is torsion free. Use the displayed powers on basis elements and their exact products and inverses elsewhere. We then have coherent representatives $T^\gamma$ satisfying $T^\gamma T^\lambda=T^{\gamma+\lambda}$, still powers of 3 of size $3^{\gamma L+o(L)}$. All changes of representative are powers of 3 of height $3^{o(L)}$. In particular they have 2-adic valuation zero. Every argument below involves only finitely many degrees at a time.

## 2. Two consequences of the Subspace Theorem

We use the following rational case of Schlickewei's theorem, as stated in [Yuri Bilu, The Many Faces of the Subspace Theorem, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=6). For each of the places $\infty,3$ take a fixed independent family of $n$ rational linear forms in $n\ge2$ variables. On nonzero integer vectors $z$, if the product of the $2n$ absolute values at their respective places is less than $\|z\|_\infty^{-\rho}$ for a fixed $\rho>0$, all such vectors lie in finitely many proper rational linear subspaces. Use $|3|_3=1/3$.

We give the details of the two linear dependence arguments. In both, if a fixed list of sequence entries is rationally independent in $E$, the vectors for all sufficiently large indices avoid any fixed finite union of proper rational subspaces by the choice of subsequence. The lists contain only entries of rational height at most $3^{O(L)}$. We clear denominators by a common integer of the form $3^j D$, with $j=O(L)$ and $D=3^{o(L)}$. Indeed all nonmonomial denominators in the lists come from finitely many fixed elements of $K$. The factor $3^j$ cancels from the product of absolute values, and $D$ changes it by at most $3^{o(L)}$. Thus an upper bound $3^{-\kappa L}$ for fixed $\kappa>0$ contradicts independence. The forms and dimensions are fixed **before** taking the limit in $L$.

To treat coefficients in $K$, for a fixed finite list of them write $V_j$ for the rational span of their products of length at most $j$, including 1. Put $d_j=\dim_{\mathbb Q} V_j$. The dimensions grow at most polynomially in $j$, by counting monomials. Consequently we may make $d_{j+1}/d_j$ arbitrarily close to 1 by choosing a sufficiently large fixed $j$. Multiplication by any listed nonzero coefficient injects $V_j$ into $V_{j+1}$.

### 2.1. A relation with short support

For every rational $C$ with $4<C<S$, there is a nonzero relation
$$
                       A P_0 + B c_0 + D=0                            \tag{4}
$$
in which $A,B,D$ are in $R$ and every degree belongs to $[0,C]$.

Choose an integer $N$ with $C(1-1/N)/2>2$. Use a grid of spacing $C/N$. For each left endpoint $h=jC/N$, $0\le j<N$, let $U_h$ be the expanded coordinate just after $\lfloor hL\rfloor$ letters of the selected string. At zero use $c_0$. Thus $|U_h|\le3^L$ and $U_h$ is affine in $P_0,c_0$ with coefficients in $R$ of degrees between 0 and $h$. At degree $h$ the coefficient of $c_0$ is nonzero.

To check this last fact, in the order of any run its affine action is
$$
           (P,c)\longmapsto(P+(1-3^r)c/2+er,\ 3^r c).
$$
The highest part of a positive limiting length sends $c$ to $(-c/2,c)$ in that order, apart from its monomial. At the next run its projection to the new minor is $-c/2$ or $3c/2$ according to a zero- or one-letter gap. Both components are nonzero after the full run or after the intervening opposite letter. At a cut landing within $o(L)$ letters of a boundary, a further partial run of zero limiting length might intervene. Its expanded coordinate is a nonzero power of 3 times its input minor. If the cut ends exactly after the opposite single letter, the expanded coordinate there is three times the preceding residual. These observations also cover cuts at boundaries. They show inductively that the specified leading coefficient never vanishes.

Generate a finite-rank group from the grid and the degrees in these expressions. Its intersection with $\mathbb Q$ is cyclic with positive generator $\beta$ dividing $C/N$ in the sense of an integer multiple. The quotient by this subgroup is torsion free, so we can use a basis starting with $\beta$. Use coherent representatives as in §1. Let $\mathcal S_m$ consist of all degrees $s$ of this group in $[0,C)$ with the other basis coefficients bounded in absolute value by $m$. For each fixed tuple of those other coefficients the possible $s$ are equally spaced by $\beta$. Every half-open grid interval has exactly the same number. In particular, with $h_s$ the left endpoint of the interval containing $s$,
$$
        |\mathcal S_{m+b}|/|\mathcal S_m|\to1\quad(b\text{ fixed}),\qquad
        |\mathcal S_m|^{-1}\sum_{s\in\mathcal S_m} h_s=C(1-1/N)/2.      \tag{5}
$$
The first assertion also holds for rank one, when the set is independent of $m$.

For every $s\in\mathcal S_m$ the expression $T^{s-h_s}U_{h_s}$ has all degrees in $\mathcal S_{m+b}$ for some fixed $b$, since they are between 0 and $s$ and all shifts come from a fixed finite list. Use $V_j$ for the finite list of coefficients of the $U_h$. If (4) is false, the products
$$
     T^s w\, z,\qquad
     s\in\mathcal S_{m+b},\quad w\text{ in a basis of }V_{j+1},\quad
     z\in\{1,P_0,c_0\}
$$
are rationally independent. At 3 use the coordinate forms. At infinity use the coordinate forms except for the following replacements. For each $s\in\mathcal S_m$ replace $d_j$ of the $c_0$ forms at $s$ by
$$
           w T^{s-h_s} U_{h_s},\qquad w\text{ in a basis of }V_j.
$$
The replacement forms have fixed rational coefficients in the indicated coordinates. At their highest $c_0$ degree $s$ the coefficient space has rank $d_j$ by injectivity of multiplication. Choose pivot columns there, keeping the other coordinate forms. Ordering by $s$ gives a triangular independence check. Terms involving $1,P_0$ do not affect that check.

For an unaltered coordinate the product of the two bounds costs $3^{o(L)}$ on 1 and at most $3^{L+o(L)}$ on each initial counter, because the powers cancel and the counters are integers. At a replaced real form we save $h_s L$ in the base-3 exponent, using the upper bound on $U_{h_s}$ and the same 3-adic coordinate bound. The product is bounded by 3 raised to
$$
       L\left(2|\mathcal S_{m+b}|d_{j+1}
                    -d_j\sum_{s\in\mathcal S_m} h_s+o(1)\right).
$$
First choose $m$, then $j$, by (5) and the dimension bound to make the limiting coefficient strictly negative. This proves (4).

### 2.2. Controlling just the variable coefficient

Suppose $x$ is either initial coordinate and $1,x$ are independent over $\mathcal F$. If $P,Q\in R$, $P\ne0$, and
$$
                    |P x+Q|\le3^{K_0 L+o(L)},
$$
then $\deg P\le K_0$, with degree referring to the **largest** exponent. We need this when $K_0>0$.

Here use all shifts $s$ in the box $[-m,m]$ in a free basis for the group of exponents of $P,Q$. Use coordinates $T^s w\, z$ for $z=1,x$, a basis $w$ of $V_{j+1}$ built from the coefficients of $P,Q$, and the box enlarged by a fixed amount to contain all shifted supports. Again all entries are independent over $\mathbb Q$. If $D=\deg P>K_0$, replace $d_j$ of the $x$ forms at degree $s+D$ at infinity by $w T^s(Px+Q)$ for each shift of the original box and basis $w$ of $V_j$. The same triangular argument works, since all pure constant coordinates are left in place even when $Q$ has higher degree. At 3 keep the coordinates.

The cost per enlarged shift is $d_{j+1}$ in units of $L$ in the base-3 exponent. The saving per original shift is $(1+D-K_0)d_j$ in the same units. The ratio of the two box sizes tends to 1. Again these inequalities would contradict the Subspace Theorem. This proves the claim.

## 3. Reduction to two polynomial cases

By (4) the dimension of the span of $1,P_0,c_0$ over $\mathcal F$ is at most two.

**Dimension two.** Choose an initial coordinate $x$ independent of 1 and write $y$ for the other one. In (4) the coefficient $B_*$ of $y$ must be nonzero. Multiply every coordinate on the path by $B_*$ and express the result as $P x+Q$ using (4). For the run endpoints all coefficients are in $R$ with nonnegative degrees by the forward formulas. They are uniquely determined by independence. From §2.2 the coefficient of $x$ has degree at most $C+1$, since the real size after multiplication is at most $3^{(C+1)L+o(L)}$.

Let $f_i$ be the coefficient of $x$ in $B_* c_i$. These polynomials satisfy
$$
       (Q_i-a_i)f_i=2Q_{i-1} f_{i-1}+2s_i f_{i+1}.                    \tag{6}
$$
The scalar translation disappeared. The coefficient vector at the first run is nonzero and remains nonzero by invertibility over $\mathcal F$. There cannot be two adjacent zero $f$'s. Indeed, if a minor coefficient vanishes, the major coefficient is nonzero, and becomes the next minor coefficient up to a sign across a gap of length zero or one. Each $f_i$ has support in
$$
                              [0,H-\alpha_i],\qquad H=C+1,            \tag{7}
$$
because the coefficient of $x$ at the expanded endpoint is $3^{r_i} f_i$.

**Dimension one.** Every coordinate in the argument belongs to $\mathcal F$. An integer sequence $z\in\mathcal F$ with $|z|\le3^L$ actually belongs to $R$ with degrees in $[0,1]$. For clarity, write it as $P/Q$ and extract the highest monomial of $Q$, including its coefficient. What remains in the denominator is $1+V$ with $V$ either zero or of strictly negative degree. Expand its inverse geometrically far enough that the remainder after multiplication by the numerator and the extracted factor has real magnitude $O(3^{-\xi L})$ for some fixed $\xi>0$. Discard terms of negative degree as well, reducing $\xi$ if needed. The retained polynomial has rational denominator of height at most $3^{o(L)}$ since its exponents are nonnegative. Its difference from the integer $z$ is exponentially small, forcing exact equality eventually. Real dominance gives the degree bound.

Thus now take $f_i=c_i$ in (3). These nonzero polynomials satisfy (7) with $H=1$. The translation $d_i$ at degree zero remains. In both cases we may fix coherent monomials for all the supports and powers involved.

## 4. Width after reduction modulo 2

At every sufficiently late index of the original sequence, evaluate the **coefficients** as rationals, keeping the degrees formal. The finitely many identities above hold coefficient by coefficient and all listed nonzero coefficients remain nonzero. Every $Q_i$ is a monomial at degree $\alpha_i$ with a 2-adic unit coefficient. We make the following arguments for such an index. They do not require the valuations to have limits.

For a nonzero $f_i$ put $\nu_i$ equal to the smallest 2-adic valuation of its coefficients. Put $\nu_i=+\infty$ for a zero polynomial. After dividing by $2^{\nu_i}$ and reducing modulo 2, the remaining nonempty support has extent $w_i$ equal to its largest degree minus its smallest. In particular
$$
                              w_i\le H-\alpha_i .
$$
Multiplying $f_i$ by $Q_i-a_i$ preserves the smallest valuation and increases this extent by exactly $\alpha_i$. The extremal terms cannot cancel since $a_i$ is odd and $\alpha_i>0$. Multiplication by $Q_i$ alone just shifts the degrees.

### 4.1. The homogeneous case

For (6), if $\nu_i\le\nu_{i-1}$ at an interior index, then $f_i\ne0$ because zeros are not adjacent. The term $2Q_{i-1}f_{i-1}$ has strictly larger valuation than the left side. Hence
$$
              \nu_{i+1}=\nu_i-1,\qquad w_{i+1}=w_i+\alpha_i .
$$
The same argument works towards the left when $\nu_i\le\nu_{i+1}$. Consequently, on either side of a maximum of the $\nu_i$ the valuations cannot increase as one travels away from that maximum. To see this, a weak decrease forces strict decreases at all subsequent interior steps by the formula. This includes a possible zero at a maximum.

Choose a maximizing index $j$. Starting just to its right, the extents accumulate the $\alpha_i$ at the interior centers there. At the last index $k$ use $w_k+\alpha_k\le H$. Thus the sum of all $\alpha_i$ to the right of $j$ is at most $H$, including when that side has at most one index. The same applies on the left. The single uncounted $\alpha_j$ is at most 1. This gives $S\le2H+1=2C+3$. Since $C$ can be arbitrarily close to 4 from above, $S\le11$.

### 4.2. The affine case

When the term $d_i$ is present it can affect the smallest valuation. We first show that at any interior $i$ with $\nu_i\le\nu_{i-1}$ we still have
$$
                              \sum_{j=i}^k\alpha_j\le1.               \tag{8}
$$
Run (3) forward by solving for $f_{j+1}$. In this expansion of $f_k$, separate the contributions of the initial pair $f_{i-1},f_i$ from those of the scalars $d_j$ for $i\le j<k$. For the initial pair alone the homogeneous argument shows that at each step the highest degree among terms at the smallest valuation grows by $\alpha_j$. Indeed the top term is shifted by $Q_j$, and the other input of the recurrence has strictly higher valuation after the factor 2. Hence the part of $f_k$ coming from the initial pair has a nonzero term at degree at least $\sum_{j=i}^{k-1}\alpha_j$.

No translation can affect that term. The first enters $f_{i+1}$ at degree zero. Each subsequent transfer to $f_{j+1}$ can add $\alpha_j$ from $f_j$ or $\alpha_{j-1}$ from $f_{j-1}$, so even the earliest translation has maximum degree at most $\sum_{j=i+1}^{k-1}\alpha_j$. This follows by induction, including for the two-index jump which skips one multiplier. Since $\alpha_i>0$, the specified high term survives. Now (7) at $k$ proves (8).

Let $p$ be the last index with $\sum_{j=p}^k\alpha_j>1$. Such an index exists under (2), and $p<k$. By (8), the valuations increase strictly from 0 through $p$. In fact $p\ge5$ under (2) since every $\alpha_i\le1$.

We must have $\nu_{p-2}\le2$. Otherwise the three minor coordinates at $p-2,p-1,p$ would all be even, since their actual monomials are powers of 3 and their coefficient valuations all exceed 2. Hence all three runs would be $A$, with both intervening gaps equal to 1. At the middle index $d_{p-1}=4$, contradicting (3) since the remaining terms have valuations exceeding 2.

It follows that $\nu_{p-4}\le0$. At centers $1\le j\le p-4$, the translation $d_j$ has valuation at least 1 (or is zero), so at the smallest valuation the homogeneous argument towards the left applies unchanged. Thus $w_{j-1}=w_j+\alpha_j$. This gives $\sum_{j=0}^{p-4}\alpha_j\le1$ by (7). Only four more indices up to $p$ remain, and the tail after $p$ costs at most 1. In this case $S\le6$.

Both cases contradict (2), proving the theorem. $\square$

## Checks and limitations

[scales_check.py](scales_check.py) checks the powers, finite polynomial recurrences and deductions about reduced supports on concrete data, including an adversarial translation with very low valuation relative to the supplied coefficients. The argument from the Subspace Theorem and the limiting sequence construction are written mathematics. The tests do not establish them.

One obstruction to extending this proof is already visible with a two-letter gap. Across the opposite letter twice, the next minor is $Z-4U+2(1-e)$ in the notation of [runs.md](runs.md). The factors in (6) need no longer have the same 2-adic valuations. In particular the argument forcing strict decreases towards either end would need additional ideas.
