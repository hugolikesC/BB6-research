# Why adding irrational rotations to the two counters still misses Antihydra

## Statement

Let \(x_0\ge2\) be any positive integer and \(x_{n+1}=\lfloor3x_n/2\rfloor\).
A point \((x,a)\), with integer \(x\ge2\) and nonnegative integer \(a\), is
*safe* if starting the arithmetic process there with credit \(a\) never makes
the credit negative. An even value earns two units and an odd value spends
one. The [machine reduction](README.md) identifies the blank-tape question
with the safety of \((8,0)\).

**Theorem.** Suppose that a set \(I\) of such points is described by a finite
Boolean combination of the following tests.

* For the chosen \(a\), a predicate may be completely arbitrary provided
  that, as a function of \(x\), it is periodic beyond a threshold at most
  \(C(1+a)^C\). The period may depend on \(a\) without any bound.
* A sign test (including equality) on \(P(x,a,\{\alpha x\})\), for a real
  polynomial \(P\). Braces denote fractional part. Each test uses one
  irrational slope, but distinct tests may use distinct slopes.

Assume that, with at most two exceptions, each distinct slope has
**finite irrationality measure**, in the form
\[
 |A\alpha+B|\ge c |A|^{-v}\qquad
 (A,B\in\mathbb Z,\ A\ne0)
 \tag{1}
\]
with some constants \(c,v>0\) depending on the slope. This includes every
algebraic irrational. The two exceptional slopes can be arbitrary irrationals,
including Liouville numbers.

If \(I\) consists only of safe points, it cannot contain \((x_n,a_n)\) for
all sufficiently large \(n\) for any nonnegative integer sequence satisfying
\(a_n=O(n+1)\) and \(|a_{n+1}-a_n|=O(1)\). In fact, the gaps between indices
with \((x_n,a_n)\in I\) cannot be bounded on a tail.

In particular there is **no inductive safety invariant** of this form
containing the Antihydra seed. Forward closure through successful rounds
would imply safety and would include all successive checkpoints. The theorem
also excludes any proof by a set of safe checkpoints met with bounded gaps
in the arithmetic clock. For example, the definition permits polynomial
comparisons involving \(\lfloor\sqrt2 x\rfloor\), and separately comparisons
involving \(\lfloor\sqrt3 x\rfloor\), after substituting
\(\lfloor\alpha x\rfloor=\alpha x-\{\alpha x\}\). A single polynomial mixing
both irrational fractional parts lies outside the stated scope.

This extends the fixed-credit arithmetic-progression obstruction discussed in
[earlier work on polynomial and floor-division tests](https://sciscape.io/p/1156364e3dde0329530ba3379075cb022ed9df907366dca74b85e96228248606).
Uniformly periodic predicates are covered directly by the first bullet.
The second bullet permits aperiodic sets, including shrinking intervals
whose widths can decrease as inverse powers of \(x\). The proof below
uses no theorem on the classification of the earlier test language.
It does not determine whether \((8,0)\) is safe.

## 1. Rigidity of the parity word at large scales

Write \(e_n=x_n\bmod 2\), \(\lambda=3/2\) and
\[
 P_h(w)=\sum_{j=0}^{h-1}2^j3^{h-1-j}w_j .
\]
For a word \(w=e_i\ldots e_{i+h-1}\) the recurrence gives
\[
 2^h x_{i+h}=3^h x_i-P_h(w),\qquad
 1+(x_0-1)\lambda^i\le x_i\le x_0\lambda^i.
 \tag{2}
\]
The bounds follow by induction from \(H(x)\le \lambda x\) and
\(H(x)-1\ge\lambda(x-1)\). Binary words of the same length have distinct
\(P_h\) modulo \(2^h\), by the least differing digit.

**Lemma 1.** Fix an integer \(J>0\). For all sufficiently large \(n\), the
word on \([n,2n)\) cannot be partitioned into at most \(J\) segments, each
of which is a prefix of a periodic word of period at most \(J\). The same
holds along a sequence \(n\to\infty\) with at most \(J\) segments whose
maximum period is \(o(n)\).

**Proof.** On an infinite periodic word with block \(w\) of length \(h\),
the rational number \(q=P_h(w)/(3^h-2^h)\) is returned to itself by the
\(h\) affine maps \(u\mapsto(3u-w_j)/2\) in order. All intermediate values
are the corresponding rational numbers for cyclic rotations, by the same
fixed-point identity. They lie in \([0,1]\). Thus a segment of length \(d\)
following this word has endpoints satisfying
\[
 2^d(x_{i+d}-q_{\rm end})=3^d(x_i-q_{\rm start}).
\]
The rational numbers have denominators at most \(3^h\).

Suppose there were partitions as in the second assertion for infinitely
many \(n\). Here and below \(\exp(o(n))\) bounds positive factors with
logarithm sublinear in \(n\). With a bounded number of segments, their
endpoint denominators have common multiple \(D=\exp(o(n))\), for instance
their product. Telescope the identities, retaining at each interior cut
\(t\), measured from \(n\), the jump between the consecutive rational
references. The result is
\[
 A+\sum_t 3^{n-t}2^t b_t=2^n D(x_{2n}-q_{\rm last}),\qquad
 A=3^n D(x_n-q_{\rm first}),
 \tag{3}
\]
where \(b_t\) is \(D\) times the left endpoint reference at the end of the
preceding segment minus the reference at the beginning of the next segment.
All coefficients are integers of magnitude at most \(D\).

Pass to a subsequence with fixed cut count and convergent normalized cuts
\(t/n\). Group cuts with the same limit. For each group, replace its terms
by \(V_i=3^{n-t_i}2^{t_i}B_i\) at the *last* cut \(t_i\) of that group,
temporarily allowing denominators that are powers of 2 of size \(\exp(o(n))\).
Indeed the factor for a cut \(t\le t_i\) is
\((3/2)^{t_i-t}\). Clear all such denominators by multiplying the whole
identity by a common power of 2 of size \(\exp(o(n))\). Continue to denote
the new main term and common denominator by \(A,D\). Discard zero groups
and pass to a subsequence with fixed remaining indices. Now
\(1\le |B_i|\le\exp(o(n))\) and consecutive remaining cuts differ by
\(\Omega(n)\). If no groups remain, (3) forces \(2^n\mid D(x_n-q_{\rm first})\),
impossible because this is a positive integer of size
\(O(\lambda^n)\exp(o(n))<2^n\).

Otherwise, on the integer vector \((A,V_1,\ldots,V_j)\), use the coordinate
forms at infinity and 3, and at 2 replace the first coordinate by
\(A+\sum_i V_i\). The product of their normalized absolute values is at most
\[
 |A|3^{-n}2^{-n}\prod_i |B_i|
  \le (3/4)^n\exp(o(n)).
\]
Here (3) guarantees divisibility by \(2^n\) and each \(V_i\) contributes
at most \(|B_i|\) across the three places. The sup norm is at most
\(\exp(O(n))\). By the rational \(p\)-adic Subspace Theorem
([Varjú, Theorem 7](https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf#page=6),
also stated in [the projection proof](horizon.md)), an infinite subsequence
satisfies one fixed nonzero integral linear relation. But \(|A|\) exceeds
every \(|V_i|\) by an exponential factor, by (2), and
\(|V_i|/|V_{i+1}|\to\infty\) with groups ordered by cut position. The first
nonzero term in the relation dominates all the rest, a contradiction.
\(\square\)

## 2. Exponentially close hits to constant targets

Call a set of indices **syndetic on a tail** if there exists a fixed
\(G\) such that every sufficiently late interval of \(G\) consecutive indices
contains a member.

**Lemma 2.** For finitely many pairs \((\alpha_j,\tau_j)\) with slopes as
in the theorem and arbitrary fixed real targets, and any \(c_0>0\), the
indices satisfying at least one of
\[
 |\{\alpha_j x_i\}-\tau_j|\le \exp(-c_0 i)
 \tag{4}
\]
are not syndetic on a tail.

**Proof under (1).** Suppose they were, and give each hit one of its
possible labels. Every sufficiently long fixed-size interval contains two
hits of the same label, by the pigeonhole principle. For two such hits at
\(i,i+h\) let \(w\) be the parity segment between them and write
\(z_i=\{\alpha_j x_i\}\). By (2), for some integer \(K\),
\[
 3^h z_i-2^h z_{i+h}=\alpha_j P_h(w)+K.
 \tag{5}
\]
For any *fixed* bound on \(h\), the labels, words and possible integers
\(K\) form a finite list. Hence (4) and (5) force the exact identity
\[
 (3^h-2^h)\tau_j=\alpha_j P_h(w)+K
 \tag{6}
\]
for all sufficiently late repeated hits within that bound. In particular
there is a syndetic subset of hits whose labels satisfy
\(\tau_j=q_j\alpha_j+r_j\) with rational \(q_j,r_j\), and each \(q_j\)
comes from one fixed short periodic block as in Lemma 1. Retain only these
labels. The decomposition is unique since \(\alpha_j\) is irrational.

Now compare any two retained hits of the same label in an interval
\([n,n+\kappa n]\) for large \(n\), or in any interval of this length starting
later. The error in (6) is at most \(2\cdot 3^h\exp(-c_0 n)\). After
multiplying by a fixed common denominator of \(q_j,r_j\), its left side
minus its right side is \(A\alpha_j+B\) with \(|A|=O(3^h)\) and integer
\(A,B\). By (1) and the integer bound when \(A=0\), a nonzero difference
has magnitude at least \(c'3^{-v h}\), with constants uniform over the
finite labels. Choose \(\kappa>0\) so that
\((v+1)\kappa\ln3<c_0\). For all sufficiently large \(n\), (6) must
hold exactly throughout this gap range. Irrationality now gives
\(P_h(w)=(3^h-2^h)q_j\).

The intervening parity word is therefore a prefix of repetitions of the
fixed short block for that label. To check this, repeat the intervening word
and the short block up to a common multiple of their lengths. Both repeated
words have the same fixed point \(q_j\) and hence the same \(P\) value.
Uniqueness of binary coding makes them identical.

Partition \([n,2n)\) into a bounded number of subintervals of length at most
\(\kappa n\). In each, the segment from the first hit up to, but excluding,
the last hit of a retained label is periodic with bounded period.
Cutting at these finitely many endpoints partitions their union into a
bounded number of periodic pieces. The complement has a bounded number of
intervals. Each such interval contains at most one hit per retained label,
since no first-to-last segment covers any of its indices. Syndeticity
therefore bounds each remaining length by a constant. Splitting those
intervals into singletons contradicts Lemma 1.

**Proof for a single arbitrary irrational slope.** All hits now refer to
the same \(z_i\). If consecutive hits have bounded gaps, (5), with possibly
different targets at the two ends, gives the exact target relation
\(3^h\tau_j-2^h\tau_k=\alpha P_h(w)+K\) eventually, by the same finite-list
argument. The actual errors therefore obey
\(z_{i+h}-\tau_k=\lambda^h(z_i-\tau_j)\). Expansion and boundedness force
all sufficiently late errors to vanish exactly. The strictly increasing
integers \(x_i\) have pairwise distinct fractional parts under an irrational
slope, so they cannot hit finitely many exact targets infinitely often.
\(\square\)

**Proof with up to two arbitrary exceptional slopes.** Start with the
finite-list argument (5)–(6), which uses no measure assumption. Retain
the syndetic set of labels with rational references
\(\tau_j=q_j\alpha_j+r_j\) supplied by that argument. Their references
\(q_j\) come from fixed periodic words. Designate one exceptional slope
\(\beta\) as the last slope, and denote the other, if present, by
\(\alpha\).

If \(\alpha\) is present, take arbitrarily large coprime pairs \(P,Q\),
\(Q>0\), with \(|\alpha-P/Q|\le Q^{-2}\). Such pairs follow by
pigeonholing \(N+1\) multiples of \(\alpha\) modulo 1 into \(N\)
equal intervals, then reducing the resulting fraction and letting
\(N\to\infty\). Irrationality forces the reduced denominators to
be unbounded. For \(0<|A|\le Q/2\) and integral \(B\), one therefore has
\[
 |A\alpha+B|\ge Q^{-1}-|A|Q^{-2}\ge (2Q)^{-1}.
\]
Choose \(n=\lceil 4\log Q/c_0\rceil\). Then choose \(\kappa>0\)
small enough to satisfy both the requirements under (1) above and
\(4\kappa\log 3/c_0<1/2\). For \(h\le\kappa n\), the integer
coefficient \(A\) from the proof under (1) is \(O(Q^{1/2})\) and the
error is \(O(Q^{-7/2})\). Thus (6) holds exactly for all the retained
labels of slope \(\alpha\) on these scales too. If this slope is absent,
use any sequence \(n\to\infty\).

The first-to-last segment argument under (1), applied to all labels
except those of slope \(\beta\), gives a bounded number of periodic
pieces on \([n,2n)\). Each complementary interval contains only a
bounded number of hits of retained labels other than \(\beta\), so split
at each of these hits and isolate it as a singleton. On each remaining
interval the hits of slope \(\beta\) have bounded successive gaps and
bounded distances to the ends by syndeticity, with a bounded-length
interval allowed to have no hit.

Between successive such hits, of labels \(j,k\) at gap \(h\), the
finite-list argument now gives
\[
  3^h q_j-2^h q_k=P_h(w)
\]
by comparing the coefficients of \(\beta\). The affine composition for
the parity word \(w\) therefore takes the rational reference \(q_j\)
to \(q_k\). Equal labels at any two hits in this interval give a
composition fixing the first reference, by concatenation. The common
multiple argument under (1) forces the segment between them to agree
with the fixed periodic word for that label. Cover the interval by
first-to-last segments of these labels as before. This leaves a bounded
number of gaps of bounded length. In all, \([n,2n)\) has a partition
as forbidden by Lemma 1 for arbitrarily large \(n\). \(\square\)

For completeness, any algebraic irrational \(\alpha\) satisfies (1).
Take its irreducible integer polynomial of degree \(d\) and evaluate at
\(-B/A\). Its nonzero absolute value is at least \(|A|^{-d}\). In a fixed
unit interval about \(\alpha\), the mean value theorem and a derivative
bound give (1) with \(v=d-1\). Outside this interval the assertion is
immediate after decreasing the constant.

## 3. Moving targets from a polynomial in the credit

We need a small elementary fact about polynomials in two variables. Given
a nonzero polynomial \(R(a,z)\) with real coefficients, consider its complex
roots in \(z\) with \(|z|\le2\) as the nonnegative integral parameter \(a\)
grows. Discard exceptional \(a\) for which the polynomial vanishes identically
in \(z\). There are only finitely many. For all sufficiently large \(a\) the
roots can be given finitely many labels of two types, either fixed constants
\(T\), or
\[
 z=T+(b+o(1))a^{-r},\qquad b\ne0,\quad r>0,
 \tag{7}
\]
where \(T,b,r\) are fixed for each label and the error is uniform in that
label.

To prove this, divide by the largest power of \(a\) occurring in \(R\).
Every accumulation point of bounded roots is a root of its nonzero leading
polynomial, so there are finitely many possible values \(T\) and distance
to that finite set tends to zero. Use the nearest such \(T\), and write
\(w=z-T\). If \(w\ne0\), expand as \(\sum c_{ij}a^i w^j=0\) with like powers
combined. Two largest terms in absolute value are within a fixed factor of
each other, since the smaller terms must cancel the largest. For large
\(a\) they have different \(j\). Therefore \(|w|\) is within fixed positive
constant multiples of \(a^{-r}\) for one of finitely many positive rational
slopes \(r\). Divide by \(a^M\), \(M=\max(i-rj)\). Every limit of
\(a^r w\) is a nonzero root of \(\sum_{i-rj=M}c_{ij}Y^j\), a nonzero
polynomial. Label by the nearest such root. Compactness proves the uniform
error in (7).

**Lemma 3.** Let \(a_i\) have the growth and increment bounds from the
theorem. For any finite collection of nonzero real polynomials
\(R_j(a,z)\) and slopes as above, the set of indices at which
\[
 R_j(a_i,\cdot)\not\equiv0,\qquad
 |R_j(a_i,\{\alpha_j x_i\})|\le \exp(-c_0i)
 \tag{8}
\]
for some \(j\) is not syndetic on a tail.

**Proof.** A nonzero coefficient of such a polynomial, as a function of the
integer \(a\), has absolute value bounded below away from zero wherever it
does not vanish. This follows from its polynomial growth at infinity and
the finiteness of the remaining nonzero values on bounded integer inputs.
Thus constant polynomials in \(z\) cannot give late hits. Factoring each
nonconstant polynomial at \(a_i\) over \(\mathbb C\), (8) implies that
\(z_i=\{\alpha_j x_i\}\) is within \(\exp(-c_1 i)\) of some root \(t_i\)
with \(|t_i|\le2\), for a fixed \(c_1>0\) after discarding finitely many
indices.

Give each such hit one label from the preceding root description, including
the identity of the polynomial. Fix a bound \(H\) on the gap. The same
nonconstant label cannot occur twice at gap \(h\le H\) arbitrarily late
with arbitrarily large credit at the first occurrence. Otherwise, pass to
a subsequence with fixed \(h,w,K\) from (5) and with
\(a_i\to\infty\). Bounded increments imply \(a_{i+h}/a_i\to1\). Taking
limits in (5) gives \((3^h-2^h)T=\alpha_j P_h(w)+K\).
Subtract this identity from (5), divide by \(a_i^{-r}\), and use (7).
The approximation errors vanish after division since \(a_i=O(i+1)\).
The result is \((3^h-2^h)b=0\), impossible.

If the hits were syndetic, take \(H\) large enough that each sufficiently
late length-\(H\) interval contains more hits than the number of large-credit
labels. Choose a fixed credit cutoff large enough for the preceding
nonrepetition statement at this \(H\) and for the root description.
Every sufficiently late such interval has either a hit below this cutoff
or a hit to a constant-type root, by pigeonhole. The former also uses a
finite set of roots, as the credit is then bounded. Nonreal constant roots
cannot be approximated by real inputs to this precision indefinitely.
This gives a syndetic set of exponentially accurate hits to finitely many
constant real targets, contradicting Lemma 2. \(\square\)

## 4. Completion by arithmetic progression witnesses

At fixed \(a\), every infinite arithmetic progression of positive seeds
contains a subprogression of unsafe seeds. Indeed let its step have
2-adic valuation \(d\). Its first \(d\) parities are fixed by the residue
bijection after (2). Extend them by \(a+2d+1\) consecutive odd parities.
The corresponding seed residue modulo \(2^{d+a+2d+1}\) agrees with the
progression modulo \(2^d\), so the Chinese remainder theorem gives the
subprogression. The chosen odd run exhausts even the maximum possible
credit after \(d\) steps.

We can simultaneously approximate all the original phases of a chosen
seed \(x\) as closely as desired along a suitable unsafe subprogression.
Take a rational basis \(1,\beta_1,\ldots,\beta_u\) of the span over
\(\mathbb Q\) of 1 and all slopes, and clear denominators by \(D\).
For a progression through \(x\) with step a multiple of \(D\), take the
unsafe subprogression just constructed. Along it \((x'-x)/D\) ranges over
an arithmetic progression of integers. Its multiples of the vector of
\(\beta\)'s are dense modulo 1 by [Kronecker's theorem](https://link.springer.com/article/10.1007/s00605-022-01785-z)
since rational independence with 1 persists after multiplication by a
positive integer. Thus the differences \((x'-x)\alpha_j\) can simultaneously
approach integers. No phase of the fixed positive \(x\) is at a discontinuity
of the fractional part because every slope is irrational.

Suppose now that \(I\) is safe and that its hits are syndetic. At any such
hit take \(x=x_i\), \(a=a_i\), and fix one sign-test polynomial, written as
\(\sum_{d=0}^l x^d R_d(a,z)\). If every coefficient at this credit is
identically zero in \(z\), it never changes on that credit slice. Otherwise
take the highest \(d\) whose coefficient is not identically zero there.
All coefficients on \(0\le z\le1\) have sizes at most polynomial in
\(i+1\). By (2), the lower powers, after division by \(x^d\), have total
magnitude at most \(\mathrm{poly}(i+1)\lambda^{-i}\).
Fix \(0<c_0<\ln\lambda\). If every nontrivial test has
\(|R_d(a,\{\alpha x\})|>\exp(-c_0 i)\), then for large \(i\) each sign is
its leading sign and remains the same for all sufficiently large \(x'\)
at that same credit with all phases sufficiently close. This uses only
continuity at the chosen point and finitely many tests.

The other predicates have passed their thresholds for large \(i\), by (2).
Choose the progression through \(x\) with step a common multiple of their
periods and \(D\). The preceding construction gives arbitrarily large unsafe
points at the same credit on that progression with all phases as close as
needed. They satisfy the same Boolean formula, a contradiction. Therefore
every sufficiently late hit of \(I\) forces (8) for one of finitely many
coefficient polynomials. Lemma 3 forbids syndetic hits and proves the
theorem. \(\square\)

## What this leaves open

The proof rules out a bounded-gap set of safe checkpoints expressible in
the stated language. It does not exclude unbounded-gap checkpoints,
unrestricted functions of the full parity history, or generally interacting
multiple phases inside one polynomial. In particular, an argument tracking
the entire orbit with arbitrary exponential-size auxiliary variables lies
outside its scope. The Subspace Theorem here is used qualitatively. No
effective cutoff for the onset of rigidity or formal proof of this theorem
is claimed.
