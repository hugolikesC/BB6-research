# Excluding the sparse case

Use the map and notation in [the ternary automaton theorem](automatic.md). We prove that a nonempty inductive safe set $C$ cannot have a ternary automaton whose live states have no two different loops of the same length. Only the first and last parts of this argument need the automatic representation. In between we use a bound on the number of powers of 3 required to express the entries.

## 1. Two consequences of a sparse language

All cyclic live strongly connected components are simple cycles, as explained in [§3](automatic.md#3-even-a-variable-family-on-a-single-ray-is-impossible). A path passes through each component at most once, possibly traversing its cycle many times. Thus the accepted words lie in finitely many patterns
\[
 w_0 u_1^{j_1} w_1 \cdots u_r^{j_r} w_r
\]
with fixed words and nonnegative exponents. A repeated block of length $p$ and value $a$ contributes $a(3^{pj}-1)/(3^p-1)$ before the subsequent place shift. Clearing a fixed denominator yields constants $D,K$ and a finite set $F\subset\mathbb Z^2$, with $3\nmid D$, such that for all $z\in C$
\[
                    Dz=\sum_{\nu=1}^K f_\nu 3^{e_\nu},
 \qquad f_\nu\in F,\quad e_\nu\ge0.                              \tag{1}
\]
We include zero in $F$. In particular each coordinate, and each fixed linear combination, has only $O((j+1)^K)$ possible residues modulo $3^j$. Also the 3-adic closure of the vectors in (1) is a countable set of rational pairs, since in a converging subsequence each individual exponent can be taken fixed or tending to infinity.

**Bounded consecutive $B$ steps.** On any such run from $(m,n)$ the second coordinate satisfies
\[
             4n_i=4n+2m+1-(2m+1)3^i+2i.
\]
For $j\le i<j+3^j$ this visits all residues modulo $3^j$. For large fixed $j$ that contradicts (1). Hence there is an absolute bound $M$ for the lengths of all $B$ runs in $C$.

**Leading terms of families.** Consider a family
\[
                  z_L=3^L v+w\in C                                \tag{2}
\]
for an unbounded sequence of integers $L$, with $v,w$ rational and fixed within the family. Then $Dv$ is a sum of at most $K$ terms as on the right in (1), allowing **negative** exponents. Here is a detail about cancellation. Order the finitely many exponents in (1) and include $L$ as a marked scale. Pass to a subsequence on which all coefficients are fixed and each consecutive gap is constant or tends to infinity. Group terms separated by constant gaps. Each group is a fixed integer vector times a power of 3. Any nonzero group strictly above the group containing $L$, with a gap tending to infinity, would dominate the entire sum after division by $3^L$. Thus all such groups vanish. The group at $L$ gives the assertion, or zero if there are no terms there. In particular for a positive leading entry $h$, put
\[
                 H(h)=h\,3^{-\nu_3(h)} .
\]
Then $DH(h)$ is a positive integer. Crucially, the bound $H(h)\ge 1/D$ is uniform across **all** the families (2), even if their $w$ and their denominators change.

## 2. A positive leading ray must reach a homogeneous tie

Suppose the homogeneous orbit of a positive rational $v$ in (2) stays strictly positive and avoids a tie forever. Each finite prefix is realized by the actual family for sufficiently large $L$. Its length is arbitrary, so the homogeneous orbit has the same uniform bound $M$ on consecutive $B$ steps. Its successive vectors $L_{w[0,i)}v$ are themselves leading terms of families (2) with the same $D,K,F$.

Multiply the initial vector by a fixed positive integer so that the homogeneous orbit is integral and the multiplier is a multiple of $D$. The resulting sequence has countable **rational** 3-adic closure. Indeed the representation of its leading coefficients in §1 after the fixed rescaling has integral coefficients and possibly negative exponents. All terms with negative exponents have a bounded total in real absolute value and that total must be integral. They can be replaced by a single term from a fixed finite set. This gives the same countability and rationality argument as for (1).

After an initial part we may divide the whole remaining homogeneous orbit by a fixed power of 3 so that the coordinate difference is always a 3-adic unit. When the difference is divisible by 3 both outputs are divisible by 3 on either branch. Removing a common 3 at such a step strictly decreases the sum since the homogeneous sum grows by at most a factor $3/2$. The difference is unchanged modulo 3 once it is a unit. The rescaling does not affect the countability and rationality assertion.

There must be infinitely many $B$ steps, because $A$ alone triples the smaller coordinate until it crosses the other. Record $v_i$ just before the $i$-th $B$ in this rescaled homogeneous trajectory and $a_i$ the number of $A$ letters between it and the next $B$. We have
\[
 v_{i+1}=L_A^{a_i} L_B v_i.
\]
Take the closure of all shifts of the one-sided sequence of pairs $(v_i,a_i)$ in the product of the compact 3-adic state space and $\mathbb N\cup\{\infty\}$. A sequence of gaps converges to infinity if it eventually exceeds each fixed bound. Every sequence in the closure satisfies the same transition rule extended by
\[
        L_A^\infty(x,y)=(x+y/2,0)
\]
since $3^a$ tends to zero 3-adically. All state vectors are rational with unit difference. Runs of consecutive zero gaps are uniformly bounded.

There is a sequence in this closure with an **exactly repeated** state vector at distance greater than $M$. For completeness, take a minimal nonempty compact forward shift-invariant subset. It exists by compactness and the nested-intersection property applied to a chain of such sets. Its projection to the first state vector is a nonempty countable compact metric space, hence has an isolated point. Otherwise one can repeatedly split disjoint small neighborhoods into two, constructing uncountably many limit points. In the minimal subsystem every forward orbit, and every tail of it, is dense since its closure is a nonempty compact forward invariant subset. It therefore enters the open set defined by this isolated state arbitrarily late.

An exact return is impossible. The equations are rational equalities and may now be considered over the reals.

* If all gaps on the return are finite, its word contains both letters, by the choice of distance and the bound on $B$ runs. Its matrix cannot fix a nonzero rational vector by [the mixed-product argument](patterns.md).
* If an infinite gap occurs, repeat the finite list of equations cyclically starting immediately after such a gap. The state there is $(u,0)$ for some $u\ne0$. Between consecutive infinite gaps there is a finite word containing $B$, followed by projection $L_A^\infty$. Applied to $(1,0)$ the finite word keeps the first coordinate $x$ positive and the second nonpositive. The quantity $2x+y$ stays fixed under $L_A$ and increases by $3x$ under $L_B$. Thus each projection cycle multiplies the axis coordinate by a real factor strictly greater than 1. This also precludes return.

We conclude that every positive leading ray of (2) reaches a homogeneous tie in finite time.

## 3. Producing a family at a tie

If $C$ is nonempty it contains an infinite strictly sum-increasing trajectory. In particular it has arbitrarily long words without leading pairs of zeroes. Repeating a cycle after the first nonzero digit on a sufficiently long accepting path gives a family (2) with $v$ nonnegative and nonzero. A vertical leading direction is impossible since it would yield arbitrarily long $B$ runs from a fixed positive first coordinate. For a horizontal one write the family as $(3^L h+c,q)$ with $q>0$ fixed. Apply $L+j$ consecutive $A$ steps for a sufficiently negative fixed $j$. They are legal for all large $L$ and the leading vector becomes $(h-3^j q/2,3^j q)$, which is positive. We can therefore apply §2. Taking the finite prefix to a tie gives a family of the form
\[
                 (3^L h+a,3^L h+b),\qquad h>0.                     \tag{3}
\]
Write $\Delta=b-a$, an integer. The stopping values 0 and 1 contradict safety. A negative $\Delta$ would use $A$ and then give a vertical leading direction. Hence always $\Delta\ge2$.

## 4. Transfer to the next tie

Use a subscript $i$ for successive families (3). At one such family perform the forced $B$, so the second coordinate becomes $\Delta_i$. Choose the least integer $c$ such that
\[
                   3^c\Delta_i\ge2h_i .
\]
It also satisfies $3^c\Delta_i<6h_i$. Perform $L+c$ consecutive $A$ steps. The strict inequalities up to the last input follow from the minimality of $c$ and the geometric sum, for all sufficiently large $L$. The new vector is exactly
\[
 3^L(3h_i-Y/2,Y)+(u_i,0),\qquad
     Y=3^c\Delta_i,\qquad u_i=3a_i+1+\Delta_i/2.                 \tag{4}
\]
Its leading vector is positive with first component at most the second. By §2 it reaches a tie after a finite homogeneous word $W_i$, empty or starting with $B$. The corresponding actual finite word is legal on the family for sufficiently large $L$, producing the next family (3). We only ever need arbitrarily large $L$ for each **finite** number of transfers.

Let $p=|W_i|$ and take $(s,t)^t=3^p L_{W_i}^{-1}(1,1)^t$ (the superscript denotes transpose). Both entries are positive integers congruent to 1 modulo 3, by prepending a letter with
\[
        P_A(x,y)=(3x+y,y),\qquad P_B(x,y)=(x,x+3y).
\]
The leading vector in (4) is $\rho(s,t)$ with
\[
       \rho=\frac{6h_i}{2s+t},\qquad h_{i+1}=3^p\rho,\qquad Y=\rho t.
\]
Put $G_i=(2s+t)/3$. For the empty word it equals 1. If $W_i$ starts with $B$ it equals the sum of the two entries obtained from the remaining word. Thus $3\nmid G_i$, $G_i=2$ for $W_i=B$ and $G_i\ge5$ whenever $|W_i|\ge2$. Writing $H_i=H(h_i)$ gives
\[
 \boxed{\quad H_{i+1}=\frac{2H_i}{G_i},\qquad
       \frac{\Delta_i}{3^{\nu_3(\Delta_i)}}=\frac{2t}{G_i}H_i\le6H_i.\quad}      \tag{5}
\]
In particular $1/D\le H_i\le 2^i H_0$.

## 5. The lower terms grow faster

Under the **unguarded** affine word $W_i$, the lower term $(u_i,0)$ gives $(a_{i+1},b_{i+1})$. There must be some $u_i\le-1$. Otherwise the empty word is impossible since it would give $\Delta_{i+1}=-u_i<1$. All $G_i\ge2$, and $G_i\ge5$ can occur only finitely often by (5) and the uniform lower bound. Thereafter $W_i=B$. But then
\[
 \Delta_{i+1}=-4u_i-1\ge2,\qquad u_{i+1}=7u_i+7/2\le-7/4,
\]
a contradiction.

From such an $i$ onward put $U_i=-2u_i-1\ge1$. In the lower-term coordinates $U=-2x-1,V=2y$, the affine word begins at $(U_i,0)$ and uses
\[
          A:(U+V,3V),\qquad B:(3U,V+U+1).
\]
It keeps $U\ge U_i,\ 0\le V\le2U$. If the resulting pair is $(U,V)$, then
\[
 \Delta_{i+1}=\frac{U+V+1}{2}\ge U_i/2,\qquad
 U_{i+1}=\frac{5U-V-1}{2}.
\]
For the empty word this last quantity is $(5U_i-1)/2$. For a nonempty word $U\ge3U_i$, so $U_{i+1}\ge(9U_i-1)/2$. In either case $U_{i+1}\ge2U_i$ and, once $U_i\ge2$, even $U_{i+1}\ge(9/4)U_i$.

Comparison with (5) forces $\nu_3(\Delta_i)\to\infty$. In particular all sufficiently late discrepancies are multiples of 3. The lower term $a_i$ is 3-adically integral since $3^Lh_i+a_i$ is an integer for arbitrarily large $L$. Equation (4) gives $u_i\equiv1\pmod3$ for large $i$. Now $A$ preserves $x-y$ modulo 3 and $B$ increases it by 1, also on 3-adically integral rationals. Thus
\[
               0\equiv-\Delta_{i+1}\equiv1+\#B(W_i)\pmod3 .
\]
Every sufficiently late word has at least two letters $B$. Hence $G_i\ge5$ thereafter, and (5) forces $H_i\to0$, contradicting $H_i\ge1/D$.

This finishes the sparse case. None of the arguments assumes that an unguarded word on a lower term is itself an admissible orbit of positive counters.
