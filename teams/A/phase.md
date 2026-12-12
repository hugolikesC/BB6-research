# Review of the phase argument

This note reviews the [direction and phase theorem](../../cones/phase.md). Line numbers refer to the 82-line version read on 12 December 2026 UTC.

**Verdict.** The theorem survives the review. One sentence in the earlier line 20 understated the expressive power of the tests. There is also a direct extension to arbitrary real linear comparisons of the tuple.

## A correction and a simplification

The earlier qualifier “only in special cases” concerning comparisons of two fractional parts was unnecessary. The correction appears at line 20 of the revision with SHA-256 prefix fe8c2140e517710d. For $u=\{P\}$ and $v=\{Q\}$ split $[0,1)$ at $1/2$ into half-open halves. If the halves differ then the first-half value is smaller. Within one half $-1/2<u-v<1/2$, so $u<v$ exactly when $\{P-Q\}>1/2$. Equality is $\{P-Q\}=0$. These tests cover half-integers and all endpoint conventions.

More generally take any rational normal and clear denominators, obtaining a comparison between $a\cdot u$ and $c$ with $a\in\mathbb Z^l$, $c\in\mathbb R$, $u=\{P\}$ coordinatewise. Use a grid of half-open coordinate intervals with common length $1/q$ and $q>2\sum|a_i|$. In each box either the sign is constant or the closure meets $a\cdot u=c$. In the latter case $|a\cdot u-c|<1/2$ throughout the box, so the sign is recovered from the fractional part of the single polynomial $a\cdot P-c$. Thus the original interval-test theorem already implies the rational-normal extension. This avoids a separate continuity argument at those extra boundaries.

## Verification of the proof

* **Lines 26–37.** The differences $w_i=v_{i+d}-v_i$ for an eventually periodic word have positive sum. A negative component stays negative in its original coordinate under either letter, forcing descent on a fixed residue class of indices mod $d$. A zero first component turns negative under the next A, a zero second component under the next B. Both letters recur. Positive homogeneous vectors following the same itinerary agree in direction by contraction. The primitive-height proof works. Alternatively a mixed word has no invariant nonnegative rational direction by the trace computation in [rays.md](rays.md).
* **Lines 39–41.** For a finite accumulation set, compactness makes nearest labels unambiguous eventually. At $1/2$ retain both successors and do not try to select a limiting branch before passing to a subsequence. Both successors are trapped on axes with a fixed letter. Away from the tie the label graph is deterministic. An eventual cycle would force an eventually periodic word, including the case of a single axis. For a bounded-gap subsequence extract a constant offset to the earlier sample and a fixed intervening word on a further subsequence. Positivity ensures the normalized homogeneous denominators stay nonzero, so all limits are among finitely many images.
* **Lines 45–55.** The ray needed is stronger than mere density of isolated halters. The construction in [obstruction.md](../../deciders/ternary/obstruction.md) supplies a single affine progression whose **limiting direction lies in the interval**. A direction tending to a boundary would be insufficient.
* **Lines 57–68.** The peak polynomial has nonnegative Fourier coefficients and a polynomially large constant term. Its mean is taken only after $N$, the enlarged modulus and the ray have all been fixed. For every nonrational mode take the **highest degree with an irrational coefficient**. Expanding that homogeneous part in a rational basis with 1 gives a nonzero rational polynomial in direction, with finitely many zeros. Choose the interval away from all those zeros for the finite frequency list. Higher degrees give only rational additions to the relevant coefficient on the ray. Splitting a univariate index modulo their common denominator preserves the highest irrational degree. The stated differencing induction then works. A claim of joint uniformity on the entire torus would be false, e.g. for $(P,2P)$.
* **Lines 72–78.** In the endpoint test use a basis for all coefficients of $P-c$ together with 1. Every component except that of 1 vanishes at a solution. A nonzero constant component prevents equality. Any nonconstant such component restricts limiting directions to finitely many zeros of its top homogeneous part. With all components except that of 1 identically zero, the condition is periodic on integer pairs. This covers phase zero, including the wrap at 1, with all endpoint conventions. The accuracy can depend on the single chosen large point $s$. No assertion about a uniform margin over an infinite subsequence is needed.

## Further extension to real coefficients

**Claim.** In addition to the tests in the theorem one may use finitely many comparisons
$$
 a\cdot\{P(x,y)\}\ \bowtie\ c
$$
with arbitrary fixed real $a,c$ and any ordinary order or equality relation. The same conclusion of arbitrarily late arbitrarily long gaps holds for every safe set so defined.

**Proof.** Put $z=(x,y)$, $u_i=\{P_i(z)\}$, $k_i=\lfloor P_i(z)\rfloor$ and $R(z)=\sum_i a_iP_i(z)-c$. Choose a basis $\lambda_j$ over $\mathbb Q$ of the span of all coefficients of $R$ together with the $a_i$. Ignore the trivial all-zero case. Write $R=\sum_j\lambda_j R_j$ and $a_i=\sum_j\lambda_j b_{ji}$ with $R_j\in\mathbb Q[x,y]$ and rational $b_{ji}$. At integer $z$, equality in the comparison is equivalent to
$$
 R_j(z)=\sum_i b_{ji} k_i\quad\text{for all }j,
 \quad\text{or equivalently}\quad
 \sum_i b_{ji}u_i=E_j(z):=\sum_i b_{ji}P_i(z)-R_j(z)
 \quad\text{for all }j.
$$
If any $E_j$ is nonconstant, its absolute value at an equality is bounded by $\sum_i|b_{ji}|$. Exclude the finitely many zeros of its highest homogeneous part in the direction interval. On every small closed interval away from those directions, equality is impossible at sufficiently large radius. If all $E_j$ are constant, equality reduces to a finite conjunction of rational-normal comparisons, already covered above. Include their extra interval tests, and the phase-zero tests of every individual coordinate, in the original proof.

At a sufficiently large point $s$ away from the excluded directions, each exact comparison boundary met by $s$ is now preserved by the original phase argument. Each comparison off the boundary is preserved by taking sufficiently accurate approximations, since every fractional coordinate either stays exactly zero or is separated from the wrap for this particular $s$. Finitely many tests require only a positive minimum of finitely many tolerances at $s$. Thus the same contradiction with the strict halting rays applies. $\square$

This also handles expressions made from real polynomials using addition, multiplication by **fixed real scalars**, and any fixed finite nesting of floors or fractional parts. On finitely many comparison regions each expression is a polynomial plus a constant plus a real linear combination of basic polynomial fractional parts. For a floor of $Q(z)+b\cdot u+c$, write it as $Q(z)-\{Q(z)\}+\lfloor\{Q(z)\}+b\cdot u+c\rfloor$. The last floor has bounded argument, hence finitely many outcomes distinguished by allowed comparisons. Ordinary sign tests on these expressions reduce to polynomial dominance away from the finitely many leading-form zeros, or to the preceding comparison when the polynomial is constant. For instance $\{\sqrt2\lfloor\sqrt3 x\rfloor\}$ fits this extension. Products of two nonconstant fractional parts, multiplication by variable coefficients after taking a floor, or a depth growing with the counters are not covered by this argument.

## Related check of the Antihydra rotation lemma

The [Antihydra rotation argument](../../dynamics/rotations.md) uses the same Subspace Theorem at lines 91–135 (SHA-256 prefix b14b79699a95f036). It survives the same checks. With a bounded number of pieces the product of denominators is $\exp(o(n))$. Grouping cuts at normalized distance $o(1)$ preserves this bound. The common power of 2 must multiply **both** sides of (3), including the denominator of the reference terms. The integer product bound is then $(3/4)^n\exp(o(n))$. The dimension and forms stay fixed on the subsequence. The cut terms here are exponentially ordered in ordinary magnitude. One fixed nonzero rational relation is impossible. If all groups vanish the positive integer $D(x_n-q_{\rm first})$ is smaller than $2^n$ and divisible by it.

The two exceptional slopes at lines 212–259 do not require simultaneous good denominators. Only the first needs a sequence of scales with a lower bound from rational approximation. The last is handled on each remaining interval by **bounded** successive gaps. For the moving roots at lines 270–338, the credit cutoff may depend on the fixed gap bound $H$. Choose $H$ from the number of large-credit labels before introducing the finitely many extra constant targets at bounded credit.

**Consequence.** In that theorem the bound of two exceptional irrational slopes can be read as two exceptional **classes** modulo the relation $\alpha\sim\beta$ iff $\alpha=r\beta+s$ with $r,s\in\mathbb Q$ and $r\ne0$. A single sign polynomial may even mix several fractional parts from the same class. This is a direct reduction to the stated theorem.

For each class choose a representative $\beta$ and a common positive denominator $D$ so every slope used in that class is $(u_i\beta+v_i)/D$ for fixed integers $u_i,v_i$. For $x\equiv j\bmod D$, put $z=\{\beta x/D\}$. Then
$$
 \{\alpha_i x\}=\{u_i z+v_i j/D\}.
$$
For $0\le z<1$, each right side is piecewise affine on a **finite** partition by rational breakpoints. Split by the exact floor value using half-open inequalities, also for negative $u_i$. After substitution every branch is a sign test using just the single slope $\beta/D$ and fixed congruences. The finite irrationality bound is preserved because $|A\beta/D+B|=|A\beta+DB|/D$. Rational slopes, if present, require only the congruence split. Thus the original hypothesis applies to the reduced list. This corollary concerns the Antihydra test language only. A polynomial mixing fractional parts from genuinely distinct classes remains outside the reduction.

[Finite arithmetic checks](test_phases.py) cover wraparound, ties, half-turns, rational bounding boxes, signed rational affine transforms of an irrational slope and a nested floor. They use fractions, integer squares and exact square roots. The irrational-phase approximation and the conclusions about infinite orbits require the written proof.
