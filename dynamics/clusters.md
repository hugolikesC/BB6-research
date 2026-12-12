# Zero density of safe checkpoints defined by algebraic rotations

## 1. Statement and scope

Put \(\lambda=3/2,\ \rho=\ln\lambda\). Start with **any** integer
\(x_0\ge2\), and define \(x_{i+1}=\lfloor\lambda x_i\rfloor\).
An even value earns two credits and an odd value spends one. A pair
\((x,a)\) of integers with \(x\ge2,\ a\ge0\) is *safe* if starting
at \(x\) with credit \(a\) never produces negative credit.
The [machine reduction](README.md) identifies the blank-tape
Antihydra problem with safety at \((8,0)\).

**Theorem.** Fix a finite list of real algebraic slopes. Let \(S\)
be a set of safe pairs described by a finite Boolean combination
of the following predicates.

* At each fixed credit \(a\), arbitrary predicates periodic in \(x\)
  after a threshold at most \(C(2+a)^C\). There is no bound on the
  period as a function of \(a\).
* Sign tests, including equalities, on polynomials
  \(P(x,a,\{\alpha x\})\) with real algebraic coefficients, each
  using one of the listed slopes \(\alpha\). Braces denote fractional part.

No independence assumption on the slopes is required. For any
nonnegative integer sequence \(a_i\) with \(\ln(2+a_i)=o(i)\),
put
\[
     V=\{i:(x_i,a_i)\in S\}.
\]
Then
\[
                    \#(V\cap[0,N])=o(N).
 \tag{1}
\]
In fact there is a fixed integer \(J\) such that for all large \(N\)
the indices in \(V\cap[N,2N]\) lie in \(J\) intervals of lengths
\(o(N)\). Consequently every fixed positive fraction of this dyadic
range contains a proportional gap between visits, in the sense that
each subinterval of length \(\epsilon N\) has a visit-free
subinterval of length at least \(\epsilon N/(2J+2)\) for all
sufficiently large \(N\).

If all slopes belong to one real quadratic field, the covering
intervals may have length
\[
              O\left(\max_{N\le i\le2N}\ln(2+a_i)\right).
\]
In particular polynomially bounded credit gives only
\(O((\ln N)^2)\) visits up to \(N\), and bounded credit gives
\(O(\ln N)\). This quadratic case has an elementary proof below.

The main theorem permits the following generalization. At fixed
credit \(a\), the tests may consist of any finite collection of
signs of polynomials in \(x,\{\alpha x\}\), each of degree at most a
fixed \(d\ge1\). Their real algebraic coefficients may depend on
\(a\), with bounded degree over \(\mathbb Q\) and naive height at
most \(C(2+a)^C\). The height is the maximum absolute coefficient
of the primitive integral minimal polynomial. Choose any Boolean
formula at each \(a\), also using finitely many periodic predicates
with the same uniform cutoff bound. Only the list of slopes and
these degree and size bounds need be fixed. There is no bound on the
number of tests in the formula.

A single polynomial test may also combine several phases if the
slopes in *that test*, together with 1, span a space over
\(\mathbb Q\) of dimension at most two. Indeed choose a generator
\(\gamma\) so that each slope is an integer multiple of \(\gamma\)
plus a rational. Split into finitely many residues to fix the
rational parts modulo one. In each residue the phases are piecewise
affine in \(\{\gamma x\}\) with finitely many rational branch tests.
Substitution gives the stated form. Only finitely many such generators
are needed. Rational slopes alone reduce to residue tests followed by
polynomial signs in \(x\).

This improves the upper density \(\ln(3/2)/\ln3\) in
[the polynomial phase theorem](mixed.md) for the class just stated.
The more general polynomial phase theorem also covers synchronized
digit automata, nonlinear phase polynomials and some tests mixing
independent phases. Those additional tests are outside this proof.
The conclusion here concerns each individual orbit. It rules out
permanent certification by such safe points even at a positive
upper density of checkpoints. It leaves safety of \((8,0)\) open.

## 2. Small targets on an arithmetic progression

For the general case we use the Subspace Theorem in the forms given
by [Bilu, Theorems 2.2 and 2.3](https://arxiv.org/pdf/0907.2098#page=4).
At each of a finite set of places including infinity, take a fixed
basis of linear forms in \(r\ge2\) variables with algebraic coefficients.
For any fixed \(\eta>0\) the nonzero integer vectors of sup norm
\(H\) with product of the absolute values of all these forms at the
specified places at most \(H^{-\eta}\) are contained in finitely
many proper rational subspaces. We will need the real place alone,
then the real place and 2 with \(|2|_2=1/2\).

Let \(1,\xi_1,\ldots,\xi_p\) be rationally independent real
algebraic numbers. Write \(\|u\|\) for distance to the nearest
integer. For each \(\eta>0\) there is \(c_\eta>0\) with
\[
 \|h\cdot \xi\|\prod_{j=1}^p\max(1,|h_j|)
       \ge c_\eta (1+\max_j|h_j|)^{-\eta}
        \qquad(0\ne h\in\mathbb Z^p).
 \tag{2}
\]
For a proof suppose the estimate fails, and use vectors
\((w,h)\) with \(w\) the nearest integer to \(-h\cdot\xi\).
Pass to a fixed nonempty support of \(h\) along an unbounded
sequence witnessing failure. Choose a rational linear subspace of
smallest dimension containing infinitely many of these vectors.
The form \(L(w,h)=w+h\cdot\xi\) has no nonzero rational zero.
On a subspace of dimension \(r\), choose \(r-1\) independent
coordinate functions among the \(h_j\) on the fixed support.
Such a choice is possible since projection to the \(h\) coordinates
has kernel of dimension at most one. These forms together with
\(L\) are independent, since a rational vector spans the common
kernel of the \(r-1\) coordinates and \(L\) is nonzero there.
The absolute product of the chosen forms is at most the left side
of (2). Use an integral basis of the lattice in the subspace, or
clear a fixed denominator after taking independent coordinate
projections. The sup norm changes by bounded factors. For \(r>1\)
the real Subspace Theorem, with exponent \(\eta/2\), contradicts
minimality. For \(r=1\) the absolute value of \(L\) grows linearly
in the sup norm, again impossible. This proves (2).
For a single quadratic irrational (2) follows with \(\eta=0\)
by taking the norm of an integer multiple of \(w+h\xi\) clearing
its fixed algebraic denominator.

**Box lemma.** Fix an arithmetic progression of positive integers.
For each large \(X\), take a box in the \(p\)-dimensional torus
whose \(j\)-th side has length at least \(cX^{-r_j}\) with fixed
\(c>0\), \(r_j\ge0\), and \(\sum r_j<1\). For all sufficiently
large \(X\), some member \(x\) of the progression in \([X,2X]\)
has \((\{\xi_j x\})_j\) in the box. Its center may vary with \(X\).

Write \(x=b+Mu\) for the progression. The vector \(M\xi\) also
satisfies (2). Use a product of translated, scaled nonnegative
smooth bumps supported in the box, with widths proportional to
\(X^{-r_j}\). For example one can scale a fixed nonzero infinitely
differentiable function of compact support inside \((-1/2,1/2)\)
and periodize. Dividing by its positive integral, its Fourier
coefficients have absolute value at most 1, and by repeated
integration by parts at most
\[
              C_A\prod_j(1+|h_j|X^{-r_j})^{-A}
\]
for each fixed positive integer \(A\).
Choose \(\delta>0\) so small that
\(\sum r_j+(p+2)\delta<1\). The sum of these latter bounds outside
\(|h_j|\le X^{r_j+\delta}\) is
\(O_A(X^{\sum r_j-\delta(A-1)})=o(1)\) for large fixed \(A\).

Inside the frequency box, the points \(h\cdot M\xi\bmod1\),
including zero, have mutual spacing at least
\[
             c' X^{-\sum r_j-(p+2)\delta}
\]
by (2) on differences with exponent \(\eta=\delta\).
The mean of each nonconstant Fourier mode over the consecutive
values of \(u\) is at most
\(O(1/(X\|h\cdot M\xi\|))\) in absolute value by the geometric
series. Ordering the points by distance to zero, their total
contribution is \(O(X^{-1+\sum r_j+(p+2)\delta}\log X)=o(1)\).
The constant term is 1, proving the box lemma. With \(p=0\)
use the progression itself.

Any fixed residue class has an entire subprogression of unsafe
points at any fixed credit \(a\). If its step has 2-adic valuation
\(l\), it fixes the first \(l\) parities. Continue with \(a+2l+1\)
odd parities. The first \(j\) parities are determined by the seed
modulo \(2^j\), and increasing the seed by \(2^j\) toggles the next
parity since it raises that iterate by \(3^j\). Hence the desired
continuation can be imposed by a finer dyadic residue, consistent
with the original progression by the Chinese remainder theorem.
The extra odds force failure. We will apply the box lemma to such
a subprogression with \(a\) and all its other parameters fixed,
even if the required progression has extremely large step.

## 3. Heights and phase distances at a visit

Write \(L_i=\ln(2+a_i)=o(i)\). We will call quantities *controlled*
at \(i\) if they are algebraic numbers of bounded degree and height
at most \(\exp(C L_i)\), with fixed constants. Only a bounded
number of controlled numbers need be combined in any one operation.
A nonzero controlled number and every nonzero conjugate are between
\(\exp(-C' L_i)\) and \(\exp(C' L_i)\) in absolute value. These
bounds follow from the elementary polynomial root bound applied
also to the reversed polynomial.

For clarity, control persists under any bounded number of field
operations with nonzero divisors, conjugation, and adjoining any
root of a nonzero polynomial of bounded degree with controlled
coefficients. For the field operations, multiplying a number by its
leading integral polynomial coefficient makes it an algebraic integer.
In a bounded-degree compositum clear these denominators, and use the
integer norm for inverses. Bounds on all conjugates bound the
coefficients of the resulting polynomial. For adjoining a root,
first clear the coefficients to algebraic integers and take the
product of the polynomial over all field embeddings. The result
is a nonzero integer polynomial of bounded degree and controlled
coefficient size. Its roots have the required control, since the
leading coefficient bounds that of a primitive minimal polynomial
by Gauss's lemma and the conjugates are among the roots. These
arguments also work with \(L_i+L_j+\ell\) replacing \(L_i\).

At the given credit first specialize the periodic predicates and
all rational slopes on the residue of \(x_i\), using the common
period and rational denominators. The remaining distinct irrational
slopes are \(\alpha_1,\ldots,\alpha_p\). Put
\[
       z_j(i)=\{\alpha_j x_i\},\qquad
       x_0\lambda^i\ge x_i\ge 1+(x_0-1)\lambda^i .
 \tag{3}
\]
The inequalities follow by induction from the update. For each
test in phase \(j\) write its nonzero polynomial as a polynomial
in \(x\) with polynomial coefficients in a variable \(z\). Collect
the real roots of its leading coefficient in \(x\) for all such
tests and also the endpoints 0 and 1. Call this finite set \(T_j\).
Identically zero tests require no decisions. Pick a closest
\(\beta_j\in T_j\) to \(z_j(i)\), breaking ties arbitrarily.
The \(\beta_j\) are controlled uniformly, and any two distinct
candidates have separation at least \(\exp(-C L_i)\). A nonreal
root has imaginary part of at least that order by comparison with
its conjugate.

For all sufficiently large \(i\), the distance to \(\beta_j\)
is nonzero. If \(z_j(i)=\beta_j\), an embedding moving
\(\alpha_j\) would give a conjugate of \(\beta_j\) of size at
least a positive constant times \(x_i\), contradicting control and
(3). Write
\[
         d_j=z_j(i)-\beta_j,\qquad
         s_j=-\ln |d_j|/\ln x_i .
\]
These quantities depend on \(i\). We suppress the argument when
working at one index. Put \(r_0=1/(4d)\). Form a finite set
\(\mathcal R\) consisting of \(r_0\) and all positive quotients
\(u/v\) for integers \(1\le u,v\le d\). These are the only
positive crossing exponents for distinct monomial powers used
below, together with an extra cutoff \(r_0\).

Choose a sufficiently large fixed constant \(A\) and put
\(\delta_i=A L_i/\ln x_i=o(1)\). Say there is a tie if some
\(|s_j-r|\le\delta_i\) for \(r\in\mathcal R\). At such a visit
retain the label \((j,r)\) of one such tie. Otherwise call \(j\)
active if \(s_j>r_0\). In the absence of a tie, every active
\(s_j\) belongs to an open component of
\((r_0,\infty)\setminus\mathcal R\). The last such component is
unbounded.

For an inactive coordinate every nonzero polynomial test has,
for all sufficiently large \(i\), the sign of its leading coefficient
evaluated at the current phase. Indeed the leading coefficient
has absolute value at least
\(\exp(-C L_i)x_i^{-d r_0}\) by factorizing it. All coefficients
on \(0\le z\le1\) are bounded by \(\exp(C L_i)\), and
\(d r_0=1/4\). The same conclusion for a test in \(x\) alone
follows directly. For an active \(j\), expand the test at its
chosen center \(\beta_j\), in monomials \(x^u(z-\beta_j)^v\).
Each nonzero coefficient is between \(\exp(-C L_i)\) and
\(\exp(C L_i)\) in absolute value. The largest exponent
\(u-vs_j\) among its terms is unique and exceeds every other by
at least \(\delta_i\). Indeed the positive crossing exponents
are all included, and zero is at distance at least \(r_0\).
Thus the sign is that of the largest term. The constants here are
uniform over all tests since \(d\) and the control bounds are fixed.
One can choose \(A\) so that \(\exp(A L_i)\) exceeds the product
of the number of possible monomials and twice every coefficient
ratio bound. Enlarge it further for the finitely many fixed linear
relations used in the next section.

## 4. What safety forces when there is no tie

Process the slopes in decreasing order of \(s_j\), adjoining a
slope to a list \(B\) whenever it is rationally independent of 1
and those already adjoined. Let \(B_*\) be the active part of
this basis. For every large visit without a tie we claim that
\[
                    \sum_{j\in B_*}s_j\ge1.
 \tag{4}
\]
In particular \(B_*\) is nonempty. The claim is the main use of
safety. Its proof also explains the role of rational dependences.

For each slope write
\[
       \alpha_l=c_l+\sum_{j\in B} r_{lj}\alpha_j
\]
with rational coefficients. For basis rows use the identity
representation. There are only finitely many possible coefficient
arrays, with a fixed positive integer \(D\) clearing the denominators
of all \(c_l,r_{lj}\). If \(r_{lj}\ne0\) then \(s_j\ge s_l\).
At an active \(l\) this implies that all terms come from \(B_*\),
and
\[
                     d_l=\sum_{j\in B_*} r_{lj} d_j .
 \tag{5}
\]
Indeed the difference of the two sides is a controlled number.
The expression \(z_l(i)-\sum r_{lj} z_j(i)\) is rational of
denominator dividing \(D\), bounded independently of \(i\).
The remaining terms are controlled centers. Yet the absolute
difference is \(O(x_i^{-r_0})\). It must vanish for large \(i\).
Also every active \(\beta_l\) belongs to \([0,1]\), since 0 and
1 were among the candidates.

Suppose the sum in (4) were less than one. Fix this index \(i\)
and all its data. For each occupied component of
\((r_0,\infty)\setminus\mathcal R\) choose one exponent in that
component, no greater than the smallest present exponent there.
Write \(t_l\) for the chosen exponent of each active coordinate.
Then \(\sum_{j\in B_*}t_j<1\). For every active \(l\) the sum
\[
        D_l=\sum_{j\in B_*:\ t_j=t_l} r_{lj}d_j
\]
has the same sign as \(d_l\), with \(|D_l|\ge |d_l|/2\).
In (5) every removed term with nonzero coefficient has
\(s_j\ge s_l+2\delta_i\), since a crossing exponent separates
their components. Such a \(|d_j|\) is at most
\(|d_l|\exp(-2A L_i)\). A sufficiently large fixed \(A\) gives
the assertion simultaneously for every possible coefficient array.

Use the residue class of \(x_i\) modulo all prescribed periods,
all rational denominators already used, and \(D\). At the fixed
credit choose an unsafe subprogression as in Section 2. The phase
coordinates used for the box lemma will be
\[
                 w_j(x)=\{\alpha_j x/D\},\qquad j\in B .
\]
They satisfy its independence assumption. At \(x_i\) write
\(D w_j(x_i)=k_j+z_j(i)\) with \(0\le k_j<D\) integral. On this
progression,
\[
 z_l(x')\equiv z_l(i)+
           \sum_{j\in B} r_{lj}D\big(w_j(x')-w_j(x_i)\big)\pmod1 ,
 \tag{6}
\]
where \(z_l(x')\) here denotes \(\{\alpha_l x'\}\).
The denominator \(D\) in the argument of \(w_j\) keeps track of
all branches in this formula.

For large \(X\), impose on the active basis coordinates the boxes
\[
 D w_j(x')\in k_j+\beta_j+
         [d_j-\eta,d_j+\eta] X^{-t_j},
 \qquad j\in B_* .
 \tag{7}
\]
Here \(\eta>0\) is arbitrarily small but fixed after choosing \(i\).
For inactive basis coordinates require \(|D(w_j(x')-w_j(x_i))|<\eta\).
All intervals can be kept inside the required branches. In particular
if \(\beta_j=0\) or 1 then \(d_j\) points into the unit interval.

For active \(l\), substituting (7) in (6) and using (5) gives
the representative
\[
          \beta_l+X^{-t_l}\big(D_l+O(\eta)+o_X(1)\big).
\]
Take \(\eta\) sufficiently small, and then \(X\) sufficiently
large. The displacement has the required sign and its magnitude
is between two fixed positive multiples of \(X^{-t_l}\). This
representative is therefore inside \((0,1)\), including when its
center is an endpoint. For \(X\le x'\le2X\) the sign of each
nonzero test on this coordinate is eventually that of the same
monomial as at \(i\). Indeed the ordering of powers is unchanged
within the selected component.

For inactive \(l\), the change in (6) in ordinary absolute value
is bounded by a constant times
\(\eta+\max_{j\in B_*}|d_j|\), with the maximum taken as zero if
empty. The active distances are smaller than every inactive
distance by a factor at most \(\exp(-2A L_i)\). By our fixed choice
of \(A\) and then a sufficiently small \(\eta\), the change
is less than half the distance to every real leading root and
to both endpoints. This keeps the phase inside \((0,1)\) and the
leading coefficient signs fixed. The leading signs determine all
these tests for sufficiently large \(x'\), by the fixed positive
distance from their roots. Polynomial tests in \(x\) alone also
retain their signs. The original orbit point is beyond all periodic
cutoffs for large \(i\) by (3).

By the box lemma an \(x'\) satisfying every constraint exists on
the unsafe subprogression for all sufficiently large \(X\).
Its acceptance would contradict safety. This proves (4). The same
argument without active coordinates covers a formula consisting
only of periodic predicates and polynomial signs in \(x\).

For a visit without a tie keep the label \(B_*\) of the selected
active basis. Together with the tie labels from Section 3 there
are only finitely many possibilities. For a tie keep the single
selected phase, and otherwise keep all phases in the label. In
both cases all retained distances are bounded by
\[
                       |d_l|\le x_i^{-r_0/2}
 \tag{8}
\]
for large \(i\). At an untied visit the stronger product bound
\(\prod_{l\in B_*}|d_l|\le1/x_i\) follows from (4).

## 5. Transport between nearby visits

Consider two large visits \(i<j\) in \([N,2N]\) with the same
label. Set \(\ell=j-i,\ B=\lambda^\ell\), now using \(B\) for a
number. For each retained slope \(\alpha_l\) write, at the two
times,
\[
 \alpha_l x_i=f_l+\beta_l+d_l,\qquad
 \alpha_l x_j=f'_l+\beta'_l+d'_l
\]
where \(f_l,f'_l\) are the corresponding floors. Put
\(b=x_j-Bx_i,\ q_l=f'_l-B f_l\).
Both are rational with denominator dividing \(2^\ell\) and
absolute value \(O(B+1)\). This follows by summing the rounding
errors in the orbit, and then by the definition of the floors.

There exists a fixed \(\epsilon_0>0\) such that whenever
\(\ell\le\epsilon_0 N\) the following equalities hold for all
sufficiently large \(N\) as displayed below.
\[
            \beta'_l-B\beta_l=\alpha_l b-q_l,\qquad
            d'_l=B d_l .
 \tag{9}
\]
In fact the difference of the sides of the first equality is
\(B d_l-d'_l\), of size at most
\(O(\exp(\rho\ell-\rho r_0 N/2))\) by (3) and (8). As an algebraic
expression it is either zero or of size at least
\(\exp(-C(\ell+L_i+L_j))\), by Section 3. First choose
\(\epsilon_0\) sufficiently small and then use \(L_i+L_j=o(N)\).
This proves both equalities.

For a tie label \((l,r)\), at both points
\(\ln|d_l|=-r\ln x_i+O(L_i)\) and the corresponding primed
formula holds. Equation (9) gives
\[
                (1+r)\rho\ell=O(L_i+L_j)
 \tag{10}
\]
by (3). Thus a tie cannot recur at a distance much larger than the
logarithmic credit scale within this range.

For an untied label assume from now on that
\(\ell>C_0(L_i+L_j)\) for a sufficiently large fixed \(C_0\).
Otherwise the desired short separation already holds. We claim
\[
                  \beta_l=A_l\alpha_l+C_l,\qquad
                  \beta'_l=A'_l\alpha_l+C'_l
 \tag{11}
\]
with rational coefficients of height
\(\exp(O(L_i+L_j))\). To prove this work for one \(l\) in a
normal closure containing \(\alpha_l,\beta_l,\beta'_l\), of bounded
degree. For any automorphism fixing \(\alpha_l\), subtract its
image of (9) from (9). A nonzero conjugate difference for
\(\beta_l\) would have magnitude at least \(\exp(-C L_i)\),
and after multiplication by \(B\) would equal a difference of
magnitude at most \(\exp(C L_j)\). Our choice of \(C_0\) rules this
out. Thus both centers are in \(\mathbb Q(\alpha_l)\).

In a fixed power basis of this field, all rational coordinates of
the centers have the stated height bound. For instance, solve the
linear system given by their conjugates in the fixed invertible
embedding matrix and use the control rules of Section 3. In each
basis direction beyond \(1,\alpha_l\), (9) would again multiply
a nonzero controlled coordinate by \(B\) to give another controlled
coordinate. Enlarge \(C_0\) if necessary. This proves (11).
Comparing coefficients now gives exact rational equalities
\[
          x_j-A'_l=B(x_i-A_l),\qquad
          f'_l+C'_l=B(f_l+C_l).
 \tag{12}
\]
All \(A_l\) agree. Indeed, subtract two first equalities in (12)
and apply the same size comparison to the controlled differences.
Write \(A\) for the common value.

Choose a common positive denominator \(D_1=\exp(O(L_i+L_j))\)
clearing all coefficients in (11) at both times. Define integers
\[
       X=D_1(x_i-A),\qquad Y_l=D_1(f_l+C_l).
\]
All of them are divisible by \(2^\ell\), since the corresponding
primed values equal \(B\) times these integers. Also
\[
 \begin{split}
 &X=\exp(\rho i+O(L_i+L_j)),\qquad Y_l/X\ \longrightarrow\alpha_l,\\
 &|X|\prod_l|\alpha_l X-Y_l|
             =|X|D_1^{\# B_*}\prod_l |d_l|
             \le \exp(O(L_i+L_j)).
 \end{split}
 \tag{13}
\]
The last bound uses the full force of (4).

## 6. Counting visits

Suppose for a fixed \(\epsilon>0\) there are pairs of equally
labelled visits at distances
\(\epsilon N\le\ell\le\epsilon_0 N\) for arbitrarily large \(N\).
Keep a label occurring infinitely often. By (10) it must be an
untied label, and (11)–(13) apply. Use the Subspace Theorem on
the integer vector \((X,(Y_l)_l)\). At infinity take the independent
forms \(X,\alpha_l X-Y_l\). At 2 take the coordinate forms.
The dimension is at least two. By (13) and the divisibility in
(12), their absolute product is at most
\[
             \exp(O(L_i+L_j))\,2^{-\ell}.
\]
This is exponentially small in \(N\), and the vector has sup norm
\(\exp(O(N))\). Hence infinitely many of these vectors would lie
in one proper rational subspace. Divide a nonzero fixed rational
relation by \(X\) and take limits in (13). The resulting relation
among 1 and the retained slopes contradicts how the basis was chosen.
This proves that for sufficiently large \(N\) no such pairs exist.

Partition \([N,2N]\) into a fixed number of intervals of length
at most \(\epsilon_0 N\). Inside each interval, visits of each
fixed label have diameter \(o(N)\) by the assertion just proved
for every \(\epsilon>0\). Taking their convex hulls gives the
claimed bounded number of short covering intervals. This gives
\(o(N)\) visits in \([N,2N]\), hence (1) by summing over dyadic
scales. Removing the covering intervals from any interval of length
\(\epsilon N\) leaves at most \(J+1\) intervals of total length
at least \(\epsilon N-o(N)\), giving the gap statement.

When all slopes lie in one quadratic field, any nonempty retained
basis has a single slope \(\alpha\). The box lemma used only its
elementary quadratic case. In (13) the integer pair \(X,Y\) has
\(2^\ell\) dividing both coordinates. For a positive integer \(q\)
making \(q\alpha\) an algebraic integer, the nonzero norm of
\(q(\alpha X-Y)\) is divisible by \(2^{2\ell}\). Its absolute
value is at most \(O(|X|\cdot|\alpha X-Y|)\) since \(Y/X\to\alpha\).
Equation (13) therefore gives \(\ell=O(L_i+L_j)\) for all equally
labelled visits in one of the partition intervals. This bound
also holds for ties by (10). It proves the stated quantitative
version by the same covering and summation, using no Subspace
Theorem in the quadratic case.

## Example of the conclusion

One may require, in any Boolean combination, bounds on
\(\{\sqrt2 x\}\) shrinking like a fractional power of \(x\),
an equality involving \(\lfloor (3+\sqrt2)x\rfloor\), and arbitrary
residue conditions at each credit, for example modulo \(2^a3^{a^2}\).
If every accepted point is safe, its visits along an orbit with
polynomial credit satisfy the logarithm-squared bound. Additional
separate polynomial tests on \(\{\sqrt3 x\}\) or
\(\{\sqrt2 x+\sqrt3 x\}\) still permit the zero-density conclusion.
In particular this applies on any nonhalting Antihydra trajectory,
whose genuine credit is at most twice elapsed arithmetic time.
The theorem would rule out such a safety proof even if long but
bounded gaps were allowed between certified checkpoints.
