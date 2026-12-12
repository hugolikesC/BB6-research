# Arbitrarily many irrational slopes

This extends [the obstruction for rotation tests](rotations.md) in a
different direction. The proof permits a finite list of **arbitrary**
irrational slopes and arbitrary real polynomial coefficients. It places
a growth bound on the periodic predicates. A large rational approximation
of exceptional accuracy need not be excluded. On suitable scales, it
allows us to keep the signs of the polynomial tests unchanged.

## Theorem

Keep the orbit, credit sequence, safety definition and class of tests in
[the preceding note](rotations.md). Replace the restriction on the slopes
by the requirement that each periodic predicate has, at credit \(a\), a
period at most \(\exp(C(a+1))\). Keep the polynomial bound on its onset
of periodicity. Then a set of safe points described by any finite Boolean
combination of those tests cannot contain \((x_i,a_i)\) at indices with
bounded gaps on a tail.

In particular, one can include periods \(2^a\) and separately test
polynomials in \((x,a,\{\alpha x\})\) for each of finitely many Liouville
numbers. As before, a single polynomial mixing distinct fractional parts
is outside this theorem. None of these results settles the safety of the
seed \((8,0)\).

Throughout, \(\log\) is natural, \(\rho=\log(3/2)\), and
\(\|u\|\) denotes distance to the nearest integer.

## 1. A choice of scales

**Lemma.** Fix \(v\in\mathbb R^m\) and \(0<c<D\). Let \(J=m^2+1\).
Suppose \(n_1<\cdots<n_J\), \(n_{i+1}\ge (3D/c)n_i\), and
\[
  m h n_J < c n_1/(100J).
\]
Provided \(n_1\) is sufficiently large, at least one \(n=n_i\)
has the following property. For any two nonzero values of integral
linear forms at \(v\) with coefficient maximum at most \(e^{hn}\),
the ratio of their absolute values avoids
\[
   [e^{-Dn},e^{-cn}].
   \tag{1}
\]

**Proof.** Otherwise choose a violating pair at each scale. Sort the
\(2J\) logarithms of the absolute values. Begin a new group at each
successive gap greater than \(cn_1/(20J)\). Each group has diameter
less than \(cn_1/10\). There are at most \(m\) groups. Indeed, one
representative from each of \(m+1\) groups would give \(m+1\)
integer coefficient vectors in dimension \(m\). A minimally dependent
subset admits an integer dependence with coefficients of magnitude at
most \(m! e^{mh n_J}\), by the minor formula for a null vector.
The term of largest absolute value before multiplication then dominates
the sum of all others after multiplication, which is impossible.

Every chosen pair belongs to two different groups. Differences of the
logarithms between the same two groups vary by less than \(cn_1/5\).
The intervals \([cn_i,Dn_i]\) are separated from one another by at
least \(2Dn_1\), so each pair of groups accounts for at most one
scale. There are fewer pairs of groups than scales. \(\square\)

We will need two simultaneous versions of (1), at very different
coefficient sizes. Fix vectors \(v_1,v_2\), a constant \(A>1\), a
small \(c>0\), and a factor \(W>1\). Choose \(B\) sufficiently large
in terms of \(A,W,v_1\), and put \(D=WB\). There is \(h>0\) and
an unbounded sequence of integers \(n\) on which both conditions hold.

* For \(v_1\), coefficient maximum \(e^{An}\), the forbidden band is
  \([e^{-Dn},e^{-Bn}]\).
* For \(v_2\), coefficient maximum \(e^{hn}\), the forbidden band is
  \([e^{-Dn},e^{-cn}]\).

Indeed, apply the lemma to blocks of \(J_1\) scales with ratio \(4W\),
using \(J_i=(\dim v_i)^2+1\) and rounding scales up. The condition
on \(B\) is possible since the largest to smallest scale ratio in a
block is bounded solely in terms of \(W,J_1\). Take \(J_2\) such
blocks, spacing the first scale of each at a factor \(4D/c\) from the
last of its predecessor. Choose one successful scale per block for
\(v_1\). For sufficiently large starting scale these choices have
successive ratios at least \(3D/c\), and their largest to smallest
ratio has a fixed bound. We can therefore choose \(h>0\) small enough
for the lemma on this selected sequence for \(v_2\). Increasing the
first scale gives the desired sequence.

## 2. Parameters independent of the chosen scales

Suppose for contradiction that the described safe set is visited with
bounded gaps. Let the slopes be \(\alpha_1,\dots,\alpha_p\), with
\(p\ge1\), and let \(d\ge1\) bound the total degrees of all sign tests.
With no slope tests the progression argument in the earlier note suffices.
For \(n\le i<2n\), fix \(K\) with \(a_i\le Kn\) and \(R_0>1\)
large enough that the product of all prescribed periods and up to \(p\)
integers at most \(e^n\) is bounded by \(e^{R_0 n}\).
For \(0\le j<p\) set
\[
  R_{j+1}=5R_j+K+4p+3,\qquad A=4R_p+K+10p+20 .
\]
Use \(v_1=(1,\alpha_1,\ldots,\alpha_p)\). For \(v_2\) include all
its entries, together with every real coefficient of every polynomial
test multiplied by the powers \(0,\ldots,d\) of the corresponding slope.
Here multiplication by power zero means the coefficient itself.
This is a fixed finite vector.

Put \(c_0=\rho/8\), \(c_1=c_0/(2d)\), and choose \(0<c<c_1/4\).
Apply the simultaneous selection above with \(W=100(d+1)\) and
\(B>A+10p+20\) sufficiently large. Fix
\(0<\eta<\min(1,h/(2d+2))\).

At each selected scale call a slope **separated** if every integer pair
\(u,w\) of absolute values at most \(e^{\eta n}\), other than
\((0,0)\), satisfies
\[
 |u\alpha+w|>e^{-cn}.
 \tag{2}
\]
If it is not separated, comparison with the constant value 1 in the
second band condition gives integers \(q>0,P\) with
\[
 q,|P|\le e^{\eta n},\qquad
 0<|q\alpha-P|<e^{-Dn}.
 \tag{3}
\]
Irrationality guarantees the strict lower bound. Pass to an unbounded
subsequence on which the set of separated slopes is fixed.

## 3. A visit where the separated slopes have stable signs

Expand each test involving a separated slope in powers of \(x\) as
\(\sum_j x^j L_j(a,z)\), with \(z=\{\alpha x\}\). Add the auxiliary
coefficient tests \(z,1-z\) for these slopes. On arbitrarily large
selected scales, there exists a visit \(i\in[n,2n)\) to the supposed
safe set such that every coefficient not identically zero as a polynomial
in \(z\) at that credit satisfies
\[
 |L_j(a_i,\{\alpha x_i\})|>e^{-c_0 i}.
 \tag{4}
\]
If no slopes are separated, this just requires a visit.

Here are the details localizing the earlier argument. If (4) always
failed at those visits on arbitrarily large selected scales, then the
small-coefficient hits would have bounded gaps on those intervals up
to bounded end pieces. [Lemma 3 of the earlier note](rotations.md)
reduces these to bounded-gap hits within \(e^{-c_1 i}\) of finitely
many constant targets. The exponent follows by factoring polynomials
of degree at most \(d\) and using the lower bound on their nonzero
leading coefficients. The exclusion of repeated moving labels uses
only a fixed gap bound, so it applies unchanged inside the intervals.
Likewise the fixed-length pigeonhole argument at the start of Lemma 2
gives a bounded-gap subset of labels with rational references
\(\tau=q_0\alpha+r_0\). All these reductions cost at most bounded
intervals at either end.

For any such label at two indices in the interval with gap
\(l\le\kappa n\), the error in (6) of the earlier note, after clearing
fixed denominators, is \(O(3^l e^{-c_1n})\). The integer coefficients
of the slope and constant term are \(O(3^l)\), since the parity word
has \(0\le P_l\le 3^l\) and the integer in (5) is also \(O(3^l)\).
Choose \(\kappa\log 3<\min(\eta/2,c_1/4)\). Then (2) forces exact
equality. The first-to-last segment argument of Lemma 2 gives a partition
of \([n,2n)\) into a bounded number of pieces of bounded period,
including the bounded end pieces, contradicting Lemma 1. This proves (4).

Fix such a visit and put \(x=x_i,a=a_i\). At any \(x'\ge x\) with
\(\|(x'-x)\alpha_j\|\le e^{-n}\) for all slopes, every separated
test has its original sign. Indeed the auxiliary tests exclude any
wrap of the fractional part. Changes of the coefficients are bounded
by \(\mathrm{poly}(n)e^{-n}\), while the lower powers after division
by the highest relevant power have size at most
\(\mathrm{poly}(n)e^{-\rho n}\). Both bounds are negligible compared
with \(e^{-2c_0 n}\), by (4) and the orbit growth estimate.

## 4. The remaining signs on a finite progression

For a slope satisfying (3), write \(\alpha=P/q+\delta\). If
\(x'\equiv x\pmod q\) and \(x\le x'\le e^{3Bn}\), then
\[
  \{\alpha x'\}=\tau+\delta x'
\]
for a fixed \(\tau\in[0,1]\) of denominator dividing \(q\).
Use \(\{Px/q\}\), replacing 0 by 1 when \(\delta<0\).
This works because \(|\delta x'|<1/q\).

Substitute that expression in the polynomial test at credit \(a\),
and multiply by \(q^d\). The result is a polynomial in \(x'\).
Its coefficients are integral linear forms at \(v_2\) of height at
most \(\exp(hn)\) for large \(n\). Indeed a monomial of fractional
degree \(k\) gives a factor
\[
 q^{d-k}\big(q\tau+(q\alpha-P)x'\big)^k
\]
with the other credit-dependent factors bounded by a polynomial in
\(n\). Hence the integer coefficients are at most
\(O(\mathrm{poly}(n)e^{d\eta n})\).

If all coefficients vanish there is nothing to prove. Otherwise let
\(M_0\) be the largest absolute coefficient. By the second band
condition, every coefficient has absolute value either below
\(M_0 e^{-Dn}\) or above \(M_0 e^{-cn}\). Choose the highest power
in the latter class. Relative to its term, the lower powers have total
size at most \(d e^{cn}/x'\), and the higher powers have total size
at most \(d e^{-(D-c)n}(x')^d\). Both tend uniformly to zero since
\(\rho>c\) and \(D>3Bd+c\). Thus the sign is constant throughout
this part of the progression, even when the original polynomial
coefficients have arbitrarily strong rational approximations.

## 5. Finding an unsafe point with the required phases

Start with a modulus \(Q\) equal to the product of all periods at credit
\(a\) and all denominators from (3). By construction \(Q\le e^{R_0 n}\).
We will enlarge it by multiples. For each choice of \(Q\), let
\(l=v_2(Q)\). The parity coding argument of the earlier note selects
an unsafe progression
\[
 x'=x+t_0+Sk,\qquad
 S=\operatorname{lcm}(Q,2^{a+3l+1}),\quad 1\le t_0\le S,\quad Q\mid t_0 .
 \tag{5}
\]
Specifically the first \(l\) parities are fixed, and we prescribe
\(a+2l+1\) odd parities immediately after them. The resulting binary
residue agrees with \(x\) modulo \(2^l\), giving (5) by the Chinese
remainder theorem. If \(Q\le e^{R_j n}\) then
\(S\le e^{(4R_j+K+1)n}\).

Set \(N=\lceil e^{4n}\rceil\), and consider all
\(u\in\mathbb Z^p\) with \(\max |u_i|\le N\).
For \(j\le p\) the integer coefficients in the distance
\(\|S u\cdot\alpha\|\), including the nearest integer, are bounded
by \(e^{An}\) for large \(n\). By the first band condition applied to
\(v_1\) and comparison with the constant 1, the distance is either
greater than \(e^{-Bn}\) or below \(e^{-Dn}\). This includes exact
zero in the second alternative. Call the latter frequencies resonant.

Maintain a linearly independent list of frequencies over \(\mathbb Q\),
initially empty. Each records the step \(S_i\) at which it was resonant.
If every resonant frequency is already in the span, finish. Otherwise
extend the list maximally with current resonant frequencies, and choose
a nonzero minor of full row rank of the list. Let \(\Delta\) be its
absolute determinant. Replace \(Q\) by \(QS\Delta\) and repeat.
As \(\Delta\le p!N^p\le e^{(4p+1)n}\), the next modulus is below
\(e^{R_{j+1}n}\). There are at most \(p\) enlargements.

At termination every resonant \(u\) is a rational combination of list
members \(u_i\). If the list is empty only zero is resonant. Otherwise
the last minor gives
\[
 u=\frac1\Delta\sum_i b_i u_i,\qquad
 |b_i|\le p!N^p
\]
by Cramer's rule. Importantly, \(\Delta S_i\mid Q\) for *every*
stored step, since all previous steps divide the modulus before the
last enlargement. Hence for every multiple \(t\) of the final \(Q\)
with \(0<t\le e^{3Bn}\),
\[
 \|t u\cdot\alpha\|
 \le \sum_i\frac{t|b_i|}{\Delta S_i}\|S_i u_i\cdot\alpha\|
 \le p e^{(3B+4p+1-D)n}.
 \tag{6}
\]
Thus even the starting offsets of all final resonant frequencies are
close to integers. The enlargement is needed because merely bounding
the final step frequencies would leave those offsets uncontrolled.

Take \(L=\lceil e^{2Bn}\rceil\) consecutive terms of (5), beginning at
\(k=0\), and write \(t=x'-x\). Each satisfies \(x'\le e^{3Bn}\)
by the step bound, \(B>A+1\), and \(x\le x_0 e^{2\rho n}\).
Average the nonnegative function
\[
  f(t)=\prod_{j=1}^p \cos^{2N}(\pi t\alpha_j)
\]
over these terms. The binomial expansion gives a sum over the
frequencies above of \(e^{2\pi i t u\cdot\alpha}\) with nonnegative
coefficients summing to 1. The coefficient at zero is at least
\((2N+1)^{-p}\), since the central binomial coefficient is maximal
in each factor. By (6), all resonant contributions have nonnegative
real part. For each nonresonant frequency the magnitude of its mean
is at most \(1/(2L\|S u\cdot\alpha\|)\le e^{-Bn}\), by summing
the geometric progression and using
\(|\sin\pi z|\ge2\|z\|\). The average of \(f\) is consequently
at least \((2N+1)^{-p}-e^{-Bn}\).

If every term had some \(\|t\alpha_j\|>e^{-n}\), then
\(f(t)\le (1-4e^{-2n})^N\le\exp(-4Ne^{-2n})\) throughout. This is
smaller than the lower bound for sufficiently large \(n\).
Some term therefore has the required closeness for every slope.
By Sections 3 and 4 and the choice of the original periods, this
unsafe point gives all the same test outcomes at credit \(a\) as
the chosen visit. That contradicts the safety of the set and proves
the theorem. \(\square\)

The proof is qualitative. It uses the earlier Subspace Theorem argument
through the parity rigidity lemma. It supplies no numerical cutoff and
makes no claim about an unrestricted description of the orbit.
