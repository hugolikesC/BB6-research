# Synchronized digits in every integer base

**Theorem.** Let $g\ge2$ be an integer. A nonempty set of positive counter pairs recognized by a finite automaton on their synchronized base-$g$ expansions cannot be both closed under the strict map and disjoint from the two stopping diagonals.

The [base-3 proof](automatic.md) gives the more delicate sparse argument when the digit base is a power of 3. Here we give the modifications for all other bases and the implications for the two raw machines. This argument is for the same base and common place alignment on both counters.

## 1. Complete components in base $g$

Use [the proof for lines](automatic-lines.md) with blocking base $b=g^l$ instead of $3^l$, where $l$ still makes the zero digit idempotent. Use $\mathbb Z_b$, the compact ring of compatible residues modulo the powers of $b$. Its additive group has no torsion. In particular a relation $i+j\beta=0$ with integers $j\ne0$ would require the same rational value in every prime component. We call an element rational if it satisfies such a relation.

The arguments in §§2–6 of that proof use only the following slope conditions.

* The real limit $\alpha$ is positive irrational. The primitive vectors $v_n=(t_n,p_n)$ satisfy $\gcd(t_n,b)=1$.
* The slopes $p_n/t_n$ converge in $\mathbb Z_b$ to a $\beta$ with no relation $i+j\beta=0$ for a nonzero integer pair $(i,j)$.

Indeed the residue prescribing step uses only the unit $t_n$, and the box-averaging argument needs $i+j\beta$ to be nonzero modulo $b^k$ for all sufficiently large $k$. Neither requires $b$ to be prime. We keep the same state construction and the modulus $M=(b-1)b^{|S|}$.

To construct the lines, start with the real cone and address of [§1](automatic-lines.md#1-blocking-and-the-family-of-lines). If $3\mid b$, also choose the address with irrational 3-adic limit as in that proof. Let $b_0$ be the part of $b$ coprime to 3. After the $n$-th long prefix append a word so the whole affine transformation so far is the identity modulo $b_0^n$. This is possible by repeating the prefix, since the two affine maps are permutations of this finite module. If $b_0=1$ no extension is necessary. The homogeneous part is also the identity there, as seen by subtracting values at the coordinate unit vectors and at zero.

Pass to a subsequence so that the images of $z_*$ at this stage agree modulo $M$. The shared modular lemma gives arbitrarily long final strings of $B$ making the output difference zero modulo $M$. By eventual periodicity on this finite module the lengths can be chosen arbitrarily large in one fixed arithmetic progression $L=L_0+jD$, $D>0$. This final string has homogeneous direction vector
$$
 P_B^L(1,1)=(1,(3^{L+1}-1)/2).
$$
Consequently $t_n\equiv1\bmod b_0^n$, since the preceding inverse numerator matrix is the adjugate of a matrix congruent to the identity. Also $t_n\equiv1\bmod3$ always. These suffix choices do not disturb the real or the 3-adic address limit. A convergent subsequence for the other components exists by compactness.

If $3\nmid b$, fix a prime $\ell\mid b$. We may force the second component of the displayed vector to tend to an irrational in $\mathbb Z_\ell$. Indeed the closure of the powers of $3^D$ in the $\ell$-adic units is uncountable. The orders modulo $\ell^k$ divide the next orders and are unbounded, since a fixed positive power of $3^D$ cannot equal 1 as an integer. Each residue in the cyclic group at one level has at least two continuations at the next level where the order increases, giving uncountably many compatible sequences. Every such limit can be approximated by arbitrarily late positive powers. Multiplication by $3^{L_0+1}$, subtraction of 1 and division by 2 preserve uncountability, also at $\ell=2$ by using one additional bit of precision. The earlier congruence modulo $b_0^n$ transfers the limit to the actual slopes. A subsequence then converges in $\mathbb Z_b$ with the required irrational component.

The affine output equation and the final shift by integer multiples of the primitive vector now give the congruent halting rays exactly as in the base-3 argument. This proves the complete-component lemma in all bases.

**Consequence without inductivity.** Even for a merely safe automatic set, a finite factor of the digit words is missing. If it has length $s$, the number of pairs up to $X$ in both coordinates is
$$
                    O\left(X^{\log_g(g^{2s}-1)/s}\right).
$$
Indeed pad all words to length $\lfloor\log_g X\rfloor+1$ and partition into disjoint $s$-digit blocks leaving a bounded remainder. Each complete block has at most $g^{2s}-1$ choices. The exponent is strictly below 2.

## 2. The two-loop argument in other bases

Here $b=g^l$ denotes the base of a loop of length $l$. Use the same two-loop construction as in [the base-3 proof](automatic.md), with powers of $g$ for digit places. The dynamical matrices of course still contain the factor 3. The direction-mass estimate and the positive upper switch density are unchanged. We give a selection argument that replaces the need for homogeneous inverses in the residue ring.

From a length-$K$ prefix with at least $\varepsilon K$ switches, take indices $k$ at the beginning of occurrences of $AB$. There are at least $\varepsilon K/3$ of these for large $K$. Between any two such indices the word contains both letters. Write $V_k=L_{w[0,k)}\delta$ with the nonzero loop difference $\delta$ as before.

There is a fixed residue ball around zero in $\mathbb Z_b^2$ that $V_k$ avoids for all large $k$. If $3\mid b$, the common 3-adic valuation of the entries eventually stabilizes by the mixed-pair contraction argument of [§1](automatic.md#1-two-loops-and-a-family-of-real-directions). If $3\nmid b$, every product is invertible modulo every $b^j$, so choose a fixed $j$ for which $\delta$ is nonzero modulo $b^j$.

Enumerate all nonzero rational pairs in $\mathbb Z_b^2$ as $r_1,r_2,\ldots$. For each $i$ choose a large $N_i$ with $\sum_i N_i^{-1}<\varepsilon/30$. There is a residue neighborhood of $r_i$ such that two chosen $AB$ indices landing in it must be at distance greater than $N_i$. In fact none of the finitely many mixed products of length $\le N_i$ fixes $r_i$, by the real rational eigenvector argument. Choose a residue modulus distinguishing those images from $r_i$ and use integrality of the linear parts. Thus removing the first $J$ neighborhoods costs at most $\sum_{i=1}^J(K/N_i+1)$ indices.

We can also require that for each $j\le\lfloor\varepsilon K/20\rfloor$ the $j$-th subsequent $AB$ is at distance at most $Cj^3$. Omit the last $\lfloor\varepsilon K/20\rfloor$ occurrences first. For each $j$ all the distances sum to at most $jK$, so the further exclusions cost at most $K\sum_{j\ge1}1/(Cj^2)$ indices. For large fixed $C$, and then $K$ sufficiently large compared with $J$, positive linearly many choices remain.

Let $J$ increase and take a convergent subsequence of residues and future words at chosen indices tending to infinity. The limit $v_*$ is nonzero and its two coordinates are **not both rational**. The limiting future has infinitely many switches. As before, for any fixed nonzero frequency $f$, at most one of $fM_jv_*$ is rational on a list of times separated by mixed words. Two independent rational rows with rational values would force a rational pair by the adjugate formula, valid also for this meaning of rational in $\mathbb Z_b$. Two dependent rows would give a rational left eigenvector of a mixed product. Choose $j$ avoiding all exceptional times for the finite list of frequencies in a rectangle test. The cosine product in [§2](automatic.md#2-forcing-every-digit-block) tends to zero on each frequency. In any base, an eventually all-zero or all-maximal tail represents an ordinary integer. The digit argument therefore applies verbatim.

Collinearity of all accessible two-loop families follows. The argument bounding the number of possible directions, and the number of directions with uncountably many amplitudes, uses only the finite automaton and works for these digits too.

If $g$ is not a power of 3, then $\log_g3$ is irrational by prime factorization. In this case a constant-ray family along an axis still forces uncountably many directions, with a small change to the scaling. Write the leading scale as $g^N$. In place of $N+h$ steps in [§3](automatic.md#3-even-a-variable-family-on-a-single-ray-is-impossible), take $\lfloor N\log_3 g\rfloor+h$ steps. Pass to a subsequence on which $3^{\lfloor N\log_3g\rfloor}/g^N$ has a positive limit, independent of the freely chosen loop digits. Use that limit times $3^h$ in the two displayed coordinates there. Taking a sufficiently negative fixed $h$ again ensures positivity. Every non-axis rational leading direction either reduces to this case at a tie or gives infinitely many distinct directions with uncountably many amplitudes. Both are impossible.

## 3. Sparse case for bases that are not powers of 3

For a power of 3, expand each digit into its fixed number of trits and allow zero padding to recover a ternary automaton. For every other base, the sparse case is shorter. Once equal-length distinct loops are excluded, (1) of [the sparse proof](automatic-sparse.md) holds with $g$ in place of 3. Every positive limit of a coordinate divided by an integral power of $g$ belongs to a countable set of rationals. The same holds with a fixed rational offset added before division. This follows by the separated-exponents argument there. In particular the fractional parts of the base-$g$ logarithms of any of these positive quantities have at most countably many limit points on the circle.

Both pure run lengths must be bounded uniformly. Otherwise on arbitrarily long $A$ runs the second coordinate is multiplied by 3 at each step, or on arbitrarily long $B$ runs the first coordinate plus $1/2$ is multiplied by 3 at each step. After passing to a convergent subsequence of initial logarithmic phases, the limit set contains every forward translate of one phase by multiples of $\log_g3$. This is dense in the circle by irrationality, contradicting countability of the closed limit set.

An infinite orbit then has a countable compact set of limiting directions, all rational. Divide each vector by a power of $g$ keeping its sum between 1 and $g$ to see this from the coordinate statement. Every limiting direction has a homogeneous continuation with the same bounds on run lengths. This follows by taking converging subsequences of the finite letter prefixes and letting the sums tend to infinity. Axes are impossible since an axis forces an infinite constant word. A tie is impossible since its two possible homogeneous outputs are axes. On this compact set the homogeneous map is therefore continuous and sends the set into itself. A minimal nonempty compact forward invariant subset has an isolated point by countability, hence a periodic point by the recurrence argument in [§2 of the sparse proof](automatic-sparse.md#2-a-positive-leading-ray-must-reach-a-homogeneous-tie). A rational periodic direction with both letters contradicts the mixed-product lemma.

This proves the theorem in every integer base.

## 4. Consequences for lines 446 and 468

A synchronized automaton can check any fixed affine equation on finitely many counters by reading from the least significant digit and carrying a bounded integer. For an equation $\sum a_i x_i+c=0$ start with carry $c$, add the digit contributions, require divisibility by $g$, and divide by $g$ at each step. The absolute carry is bounded by a fixed quantity since it is at most its old absolute value divided by $g$ plus $\sum |a_i|$. Require zero final carry. Order comparisons, intersections, projections with padded leading zeroes, and finite unions are regular by direct product and nondeterministic choice. Thus the flag-specific affine images of the checkpoint parameters and the image of a set under one strict update preserve automaticity.

Suppose a safe inductive raw invariant containing blank had automatic sets of parameter pairs on each of the two flags of its designated checkpoints. Use the maps $\phi_p$ or $\psi_p$ in [the shared proof, §§5–6](../../deciders/ternary/obstruction.md). Their union $S$ is nonempty since the blank reaches such a checkpoint. Its members are positive and safe by the raw checkpoint equivalences in [Line446.lean](../../deciders/ternary/Line446.lean) and [Line468.lean](../../deciders/ternary/Line468.lean). At each member the next checkpoint is one or two arithmetic steps away, so either $Tz\in S$ or $T^2z\in S$. Then $S\cup T(S)$ is automatic, nonempty, safe and inductive, contradicting the theorem.

The same argument applies if the checkpoint invariant is given directly with a finite control tag and the corresponding one- or two-step closure. It does not apply to unbounded auxiliary certificates, distinct bases on the two counters, or an arbitrary safe set visited occasionally without closure.

For a proposed invariant on the arithmetic pair itself, [a finite product construction](witness.md) bounds the length of the shortest local failure in terms of the number of automaton states. The [witness finder](digit_witness.py) locates such an error directly.
