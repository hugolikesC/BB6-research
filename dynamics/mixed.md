# Polynomial phases, rational projections and limits on safe checkpoints

## Result

Let \(x_0\ge2\) be any integer and \(x_{i+1}=\lfloor3x_i/2\rfloor\).
A pair \((x,a)\), \(x\ge2\) and \(a\ge0\), is safe if the credit
starting at \(a\) never becomes negative under the rule that an even
\(x\) earns 2 and an odd \(x\) spends 1. The [machine reduction](README.md)
identifies Antihydra's blank-tape nonhalting with safety at \((8,0)\).
In this note put
\[
 \lambda=3/2,\quad \rho=\log\lambda,\qquad
 \mu=\frac{\log(3/2)}{\log3}=0.369070\ldots .
\]

**Theorem 1.** Let \(S\) consist entirely of safe points. Suppose it
is described by a finite Boolean combination of these tests.

1. At each fixed credit \(a\), any predicate periodic in \(x\) beyond
   \(C(1+a)^C\). There is no bound on the period as a function of credit.
2. Sign tests, including equalities, on
   \[
    P(x,a,\{Q_1(x)\},\ldots,\{Q_b(x)\})
   \]
   for an arbitrary real polynomial \(P\) and real algebraic-coefficient
   polynomials \(Q_j\). Braces denote fractional parts. Different phases
   may be multiplied or otherwise combined in the same polynomial.
3. The same sign tests with \(Q_j(x,a)\) now allowed, provided that
   \(P\) also has algebraic coefficients.
4. Synchronized finite automata on the digits of \(x,a\) in a common
   integer base, padded by leading zeros and read most significant first.

Take any nonnegative integer sequence \(a_i\) with
\(\log(1+a_i)=o(i)\). Let \(V=\{i:(x_i,a_i)\in S\}\). Then
\[
 \limsup_{N\to\infty}\frac{\#(V\cap[0,N])}{N}\le \mu.
 \tag{1}
\]
Moreover, for some \(\delta>0\) and every sufficiently large \(N\)
there is an interval of length at least \(\delta N\) in \([N/2,N]\)
with **no visits** if there are no automata. With automata there is
such an interval with at most \(O(N/(\log N)^\kappa)\) visits for
some \(\kappa>0\). In particular the gaps between visits cannot be
bounded in either case. These assertions also hold for finite unions of
such safe sets, each with its own base.

This excludes inductive safety invariants in this language, since
induction from a safe seed would force every successive checkpoint into
the invariant and the genuine credit grows at most linearly. The result
is also relevant to certificates sampled at a subset of checkpoints.
Floors of the permitted phase polynomials are included by substitution.
For instance a single test can use a product of
\(\lfloor\sqrt2 x^2\rfloor\) and \(\lfloor\sqrt3 x\rfloor\). We
place no restriction on the degree, beyond each formula being fixed.

The simpler [rotation theorem](rotations.md) permits some
transcendental slopes. Here all the phase polynomials have algebraic
coefficients. The new issue is that the locus of a small polynomial in
several phases can have positive dimension. The proof transports a
space of polynomial constraints between nearby times. Two coefficients
of a polynomial of smallest weighted degree then give a rational
projection of the degree-one coordinates. The projections can vary
between time intervals. A weighted application of the Subspace Theorem
bounds the total length of intervals on which such projections exist.

This is an obstruction to a class of proofs. It does not decide whether
the seed \((8,0)\) is safe. The argument below is mathematical and
separate from the Lean verification of the machine reduction.

## 1. A theorem about small polynomial values

Fix a real vector \(\alpha=(\alpha_1,\ldots,\alpha_p)\) of algebraic
numbers with \(1,\alpha_1,\ldots,\alpha_p\) linearly independent over
\(\mathbb Q\). Take a fixed positive integer \(d\) and put
\[
 z_{r,j}(i)=\{\alpha_j x_i^r\}\quad(1\le r\le d,\ 1\le j\le p),
 \qquad f_i=(\lfloor\alpha_j x_i\rfloor)_j,\quad X_i=(x_i,f_i).
\]
Let \(Z=(Z_{r,j})\) denote formal variables. Write \(z(i)\) for the
whole vector of phases. The height of a rational number is the maximum
of the absolute numerator and positive denominator in lowest terms.

**Theorem 2.** At selected indices \(i\) suppose there is a polynomial
\(R_i(Z)\) of uniformly bounded degree such that

* each coefficient is a rational linear combination of a fixed finite
  list of real constants, with rational multipliers of height
  \(\exp(o(i))\),
* at least one coefficient has absolute value \(\ge\exp(-o(i))\),
* \(|R_i(z(i))|\le\exp(-c i)\) for some fixed \(c>0\).

Then the selected indices have upper density at most \(\mu\), and for
all sufficiently large \(N\) some interval of length \(\delta N\)
in \([N/2,N]\) contains no selected index, for a fixed \(\delta>0\).

The polynomials and multipliers can depend on the index, with no
computability assumption. All little-oh conditions along the selected
indices are uniform over the bounded number of coefficients. The proof
of Theorem 2 occupies Sections 2–6.

## 2. Two scales and the fields used in the proof

We use a nonprincipal ultrafilter on the positive integers \(N\).
It suffices to use any such ultrafilter containing a given infinite
subsequence under consideration. Call a set of \(N\) *large* if it
belongs to this ultrafilter. Equalities of sequences mean equality on
a large set. Limits, including little-oh statements in the proof, are
taken along this ultrafilter. The facts needed are that finite
intersections of large sets are large, one cell of every finite
partition is large, and a bounded real sequence has a limit in this
sense. The last fact follows by successively bisecting a compact interval
and retaining a half containing the sequence on a large set.

We will use a diagonal observation. Suppose that for each \(l\) a
particular finite list of conditions holds on a large set \(B_l\).
For each \(N\) one can select a list numbered \(l(N)\) tending to
infinity along the ultrafilter such that its conditions hold. On
\(B_1\) take the largest \(l\le N\) with
\(N\in\bigcap_{j\le l}B_j\), using an arbitrary default elsewhere.
In particular, sizes bounded by \(e^{N/l}\) on list \(l\) become
\(\exp(o(N))\) after selection.

Let \(k\) be the field of rational sequences of height
\(\exp(o(N))\), with the equality just specified. It is a field since
arithmetic and inversion of nonzero terms preserve the height bound.
For real sequences of size at most \(\exp(o(N))\) take the quotient
by sequences with absolute value at most \(e^{-cN}\) for some fixed
\(c>0\) on a large set. This gives a field \(F\). Indeed, the
discarded sequences form an ideal, and any representative outside the
ideal has reciprocal of size \(\exp(o(N))\) on a large set. Values
where a reciprocal is undefined can be given any default. The field
\(k\) embeds in \(F\) because a nonzero rational of height \(H\)
has absolute value at least \(1/H\).

A useful device for handling **arbitrary real constants** is the
following. For a fixed finite list of constants \(\beta\), let
\(E_D\subset F\) be the span over \(k\) of monomials of ordinary
degree at most \(D\) in these constants. Choose once and for all a
basis from these monomials and fix the coordinates in \(k\) of every
listed monomial in that basis. For any polynomial expression of
degree at most \(D\) in the constants with coefficients in \(k\),
vanishing in \(F\) is equivalent to *exact* vanishing of every
rational coordinate on a large set. This includes products before
expansion, provided the total degree bound is respected. The basis
is for the chosen quotient field. It need not be a basis over ordinary
rational numbers.

We apply this device to the constants in Theorem 2 and the entries of
\(\alpha\). When taking a diagonal selection with such expressions,
we retain all specified zero or nonzero coordinate tests on \(B_l\),
as well as the height bounds on all the input rational sequences.
Each coordinate is computed by fixed finite rational operations from
these sequences and the fixed monomial coordinate table. Thus all the
specified tests still hold in \(k\) after selection. In contrast, a
mere bound \(e^{-c_l N}\) on the original real value would not suffice
if \(c_l\) tended to zero.

## 3. Transport of the observations

Fix \(0<\gamma<1\). We consider indices \(\gamma N\le i\le N\).
The orbit obeys
\[
 x_i=A\lambda^i+O(1),\qquad A\ge x_0-1>0 .
 \tag{2}
\]
Indeed \(x_i\lambda^{-i}\) decreases to a limit and the accumulated
future rounding error is bounded by
\(\sum_{j\ge0}1/(2\lambda^{j+1})=1\).
For indices \(i,j\) at distance \(o(N)\), put
\[
 B=\lambda^{j-i},\qquad b=x_j-Bx_i .
\]
Both are in \(k\). For example, for \(j\ge i\) the denominator of
\(b\) divides \(2^{j-i}\), and \(|b|=O(1+B)\) by (2). For
\(j<i\) invert the affine map. The same argument gives
\(f_j-B f_i\in k^p\).

The phase vector evolves by a triangular affine map \(T_{ij}\)
satisfying \(T_{ij}z(i)=z(j)\). Its entries are
\[
 (T_{ij}Z)_{r,l}
  =\sum_{h=1}^r {r\choose h}B^h b^{r-h} Z_{h,l}
      +\alpha_l b^r + c_{r,l},\qquad c_{r,l}\in k .
 \tag{3}
\]
To verify this, expand \(\alpha_l(Bx_i+b)^r\). Replacing the powers
times \(\alpha_l\) by their fractional parts adds an explicit
rational correction from their floors. Its denominator has height at
most \(\exp(o(N))\). Its absolute value has the same bound because
the other terms of (3), evaluated at \(z(i)\), do. Hence the full
rational correction is in \(k\). The maps compose exactly. Their
linear parts compose by substitution of the affine maps in one
variable, and the constants are then fixed by the actual phase
vectors. In particular the first-level translation is
\[
 v=\alpha b-(f_j-Bf_i).
 \tag{4}
\]

Give \(Z_{r,l}\) weight \(r\). Substitution (3) preserves the space
of polynomials of weighted degree at most \(D\) and multiplies every
top weighted part of degree \(a\) by \(B^a\). Fix \(D\) large
enough for all observations and write \(M\) for the number of
monomials of weight at most \(D\). Order these monomials by decreasing
weight, breaking ties in a fixed way.

For each real \(t\in[\gamma,1]\) let \(m=\lfloor tN\rfloor\).
Form a subspace \(W_t\) of this polynomial space over \(F\) by
taking the span of
\[
 R_i\circ T_{mi}
 \tag{5}
\]
over all sequences of selected indices \(i\in[\gamma N,N]\) with
\(i/N\to t\). The span is zero if there is no such sequence.
Every row of (5) vanishes at \(z(m)\) in \(F\), by the exponential
bound on the observation and \(i\ge\gamma N\). Every row is
nonzero, by the coefficient lower bound and invertibility of the
transport. In particular \(1\notin W_t\). Write \(r(t)=\dim W_t\).

All computations involving rows of (5), their minors and the products
of two such minors times one entry of \(\alpha\) use a single fixed
monomial coordinate table from Section 2. Indeed the entries of
(5) have degree at most \(D+1\) in the chosen real constants with
coefficients in \(k\), by (3). Thus the bound
\(2M(D+1)+1\) suffices for this table.

**Closed rank sets.** The sets \(\{t:r(t)\ge r\}\) are closed.
Given \(t_l\to t\) with \(r(t_l)\ge r\), choose \(r\) rows and
a nonzero minor at each \(t_l\). Pass to a subsequence to keep the
minor columns fixed. For list \(l\) in the diagonal observation,
require all the indices to be selected, within \(N/l\) of their
local anchor, all input rational bounds to be \(e^{N/l}\), and the
minor to have a nonzero rational coordinate. These are large-set
conditions. The selected rows remain independent at the new sequence
of local anchors. These anchors differ from \(\lfloor tN\rfloor\)
by \(o(N)\), so transporting to this last anchor preserves rank.
This proves the assertion.

## 4. From maximal rank to an exact rational projection

Call \(t<t'\) *linked* if, with
\(m=\lfloor tN\rfloor,\ m'=\lfloor t'N\rfloor\), there are
\(u\in k^{p+1}\setminus\{0\}\) and \(c,c'\in k\) for which
\[
 u\cdot X_{m'}+c'=\lambda^{m'-m}(u\cdot X_m+c)
 \tag{6}
\]
holds as an **exact rational equality** on a large set. The two sides
can be exponentially large. Equation (6) is not an equality taken in
\(F\).

**Lemma.** In any closed subinterval \(J\subset[\gamma,1]\)
where the maximum rank is \(r>0\), all sufficiently close distinct
points of rank \(r\) are linked.

First consider two sequences of local anchors \(m,m'\) with
\(m/N,m'/N\to t\). Suppose we have \(r=r(t)>0\) independent
observation rows at each anchor from the same limiting time \(t\).
By (3) and composition, the span at \(m'\) pulled back to \(m\)
is exactly the span at \(m\). To see the link in this situation,
write the rows in reduced echelon form in the monomial order of
Section 3. Let \(R,R'\) be the last pivot rows at the two anchors.
The affine substitution scales each monomial and adds terms of
strictly smaller weight. Therefore the pivot columns agree, and
\[
 R'(T_{mm'}Z)=B^a R(Z),\qquad B=\lambda^{m'-m},
 \tag{7}
\]
where \(a\) is the weight of the last pivot. Indeed the transformed
last row has no entry in an earlier column, and its pivot becomes
\(B^a\). The weight \(a\) is positive since neither span contains 1.

Write \(H\) for the common part of weight \(a\) and \(L,L'\)
for the respective parts of weight \(a-1\). Comparing weight
\(a-1\) in (7), then dividing by \(B^{a-1}\), gives
\[
 L' + b\sum_{h=2}^d\sum_l h Z_{h-1,l}
                 \frac{\partial H}{\partial Z_{h,l}}
     +\sum_l v_l\frac{\partial H}{\partial Z_{1,l}}
       = B L .
 \tag{8}
\]
This follows by taking exactly one loss of one unit of weight in the
top part of (3). Equations (3)–(4) define \(b,v\).

Some coefficient of the translation terms in (8) is a **nonzero
linear form** in the formal arguments \(b,v_1,\ldots,v_p\).
Otherwise every derivative in \(Z_{1,l}\) vanishes, so \(H\)
is independent of the first level. In the coefficient of \(b\),
the terms involving the first level then show independence of the
second level. Inducting in this fashion gives a constant \(H\),
contrary to \(a>0\). The linear change from the formal variables
\((b,f_{m'}-B f_m)\) to \((b,v)\) is invertible. Consequently at
least one monomial coefficient of (8) takes the form
\[
 U\cdot(X_{m'}-B X_m)+C'-B C=0,\qquad U\ne0 .
 \tag{9}
\]
This is initially in \(F\), where the differences really are small
rational sequences in \(k\). Use Cramer's rule for the last pivot
rows and multiply (8) by both pivot determinants. In this version of
(9), \(U,C,C'\) are in the space \(E_{2M(D+1)+1}\) described in
Section 3. Their expressions use the two local row matrices, without
the transport *between* those matrices. Expand them in the fixed
basis over \(k\). Every basis coordinate gives an exact equality
in \(k\), and at least one has nonzero coefficient vector \(u\).
Thus the corresponding equality is (6).

We now justify why this local calculation applies to points separated
by a small **fixed** positive fraction of \(N\). Suppose the lemma
fails. Take unlinked rank-\(r\) pairs \(t_l<t'_l\) in \(J\) with
difference tending to zero and common limit \(t\) after passage to
a subsequence. The closed rank assertion gives \(r(t)=r\).
For every pair choose \(r\) observation rows giving a basis at each
point. Pass again to a subsequence to fix both pivot patterns.

For each pair consider the following finite list of rational data
computed separately at the two anchors or from their two local
matrices.

* Include the zero and nonzero tests on the maximal minors giving
  the pivot patterns. These patterns can be read off from the
  lexicographically first independent set of \(r\) columns.
* If the two last pivots have equal weight, form the coefficient
  expressions \(U,C,C'\) from (8)–(9) for **all** monomials of
  weight one less. In the translation terms use the top part of
  the last pivot row at the second anchor. Multiply by the two local determinants as above.
  This construction makes sense without assuming (7) or any
  transport identity between the two anchors.
* For every monomial and basis coordinate giving
  \(u,c,c'\in k\) in this construction, record that either
  \(u=0\) or the rational equality (6) **fails**. This is true
  on a large set since the pair is unlinked.

Make the diagonal selection of Section 2 with all these tests,
the same local height and distance requirements as in the proof of
closedness, and the requirement that both sets of rows come from
selected indices. The last test in the list is an ordinary exact
test at each \(N\). It makes no small-height demand on
\(\lambda^{m'-m}\) for a fixed pair.

After selection both anchors have limiting time \(t\), so
\(m'-m=o(N)\). The two matrices retain their ranks and pivot
patterns by the rational coordinate tests. Both therefore give the
full rank-\(r\) span at \(t\) upon transport. The local argument
(7)–(9) applies. In particular the two pivot patterns agree. The
basis coordinates of the cleared expressions are obtained by the
same fixed rational operations used in the lists, so the last set
of tests still rules out every nonzero coordinate link (6). This
contradicts (9). The lemma follows.

**Finite covering consequence.** For every \(\varepsilon>0\),
the set \(K=\{t:r(t)\ge1\}\) is covered by finitely many linked
intervals with disjoint interiors and finitely many extra intervals
of total length less than \(\varepsilon\). To see this, induct on
the maximum rank in a closed interval. At rank zero nothing is
needed. Otherwise cut the interval into finitely many closed cells
shorter than the distance provided by the lemma. In each cell the
convex hull of its maximum-rank points, when present, is either a
linked interval or a singleton, by closedness. Here maximum rank
refers to that of the original interval. Cover singletons and trim
open ends in the remaining pieces by extra intervals of arbitrarily
small total length. The finitely many residual closed intervals
have smaller maximum rank. Apply induction, splitting the allowed
error between them.

## 5. The total length of linked intervals

This section uses Schlickewei's Subspace Theorem in the form of
[Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4).
For each of the places \(\infty,2,3\), take a fixed basis of linear
forms in \(q\ge2\) variables with algebraic coefficients. In our
application the coefficients at 2 and 3 are rational. If the product
of the absolute values of all the forms at the specified places is
at most \(\|y\|_\infty^{-\eta}\) for \(\eta>0\), the nonzero
integer vectors \(y\) satisfying the inequality lie in finitely
many proper rational subspaces. We use \(|2|_2=1/2,|3|_3=1/3\).

**Lemma.** The sum of lengths of any finite family of linked intervals
with disjoint interiors is at most \(\mu\).

Suppose their sum were \(\ell>\mu\). Order the intervals from left
to right, numbering them \(j=1,\ldots,m\). Write \(a_j,b_j\) for
the integer times obtained by taking floors of \(N\) times the
respective endpoints. Thus
\[
 L_N=\sum_j(b_j-a_j)=\ell N+O(1),\qquad
 0\le a_j<b_j\le a_{j+1}\le N
\]
where applicable. For each integer \(i\) define
\(s_i=3^{N-i}2^i=3^N\lambda^{-i}\). The links give rational
sequences
\[
 Y_j=s_{a_j}(u_j\cdot X_{a_j}+c_j)
     =s_{b_j}(u_j\cdot X_{b_j}+c'_j)
 \tag{10}
\]
with the indicated vector and scalar coefficients in \(k\).
Let \(\theta=(1,\alpha)\) and \(w_j=u_j\cdot\theta\).
By (2),
\[
 Y_j=3^N A w_j + O(s_{b_j}e^{o(N)}).
 \tag{11}
\]
All \(w_j\) are nonzero, and \(|w_j|\ge e^{-o(N)}\).
For the bound, clear denominators of the rational multipliers, and
multiply by a fixed positive integer making the entries of \(\theta\)
algebraic integers. The nonzero field norm is a nonzero integer and
the other conjugates have size at most \(e^{o(N)}\). This proves
the bound and hence \(Y_j\ne0\), since \(b_j\ge\gamma N-O(1)\).

The Subspace Theorem requires fixed forms. We therefore enlarge
the vector of variables to absorb the varying coefficients \(u_j\).
Let \(U_d\subset k\) be the rational vector space spanned by all
monomials of degree at most \(d\) in the finitely many entries of
all \(u_j\). For this section only, \(d\) is an auxiliary degree.
Write \(h_d=\dim_{\mathbb Q} U_d\). It grows at most polynomially
in \(d\), since the number of variables is fixed. Consequently
\[
 h=h_d,\qquad D=h_d-h_{d-1}
\]
can be chosen with \(D/h\) arbitrarily small. Otherwise the positive
sequence \(h_d\) would grow at least geometrically. Fix such a
degree, to be specified below.

Work in the space of rational sequences up to large-set equality,
without a growth restriction. Form the rational vector spaces
\[
 V_j=Y_j U_d,\qquad V=\sum_j V_j.
\]
Each \(V_j\) has dimension \(h\). Choose a basis of \(V\) and use
its evaluations at \(N\) as a vector of \(q=\dim V\) rational
numbers. Each element of \(V\) gives a fixed rational linear form in
those coordinates. The same interpretation works over the number
field \(K_0=\mathbb Q(\alpha_1,\ldots,\alpha_p)\) after scalar
extension. Indeed a rationally independent family of rational sequences
remains independent over \(K_0\), by expanding any relation in a
fixed rational basis of \(K_0\). In particular we can regard the
extended spaces as spaces of sequences taking values in \(K_0\).

Let \(r_j\) be the dimension added by \(V_j\) when adjoining them
in increasing order of \(j\), and \(r'_j\) the corresponding dimension
in decreasing order. Both totals are \(q\).

**At 3 and 2.** At 3 choose a basis by successively taking \(r_j\)
independent new forms from \(V_j\) in increasing order. By the left
expression in (10), their product of absolute values at 3 is at most
\[
 e^{o(N)}\prod_j 3^{-(N-a_j)r_j}.
\]
At 2 use decreasing order and the right expression in (10), getting
the corresponding bound
\[
 e^{o(N)}\prod_j2^{-b_j r'_j}.
\]
The losses allow for the subexponential denominators.

**At infinity.** Again proceed in increasing order. For the first
interval use any basis of \(V_1\), whose elements have size at most
\(3^N e^{o(N)}=s_{a_1}\lambda^{a_1}e^{o(N)}\). For \(j\ge2\)
consider the forms
\[
  g(w_{j-1}Y_j-w_jY_{j-1}),\qquad g\in U_{d-1}.
 \tag{12}
\]
These are fixed algebraic linear forms after scalar extension since
each \(g(u_i)_l\) belongs to \(U_d\). For any fixed choice of
\(g\), the value of (12) has size
\(O(s_{b_{j-1}}e^{o(N)})\) by (11). Modulo the preceding spaces,
the forms in (12) are represented by \(g w_{j-1}Y_j\). Before
passing to that quotient these latter forms span a subspace in the
extension of \(V_j\) of dimension \(h_{d-1}\), by independence
after scalar extension and nonvanishing of \(w_{j-1}Y_j\).
Its codimension is \(D\). Thus the quotient of dimension \(r_j\)
can be filled with forms of type (12) and at most \(D\) ordinary
forms from \(V_j\). Use independent forms at every step.

Each ordinary form has size at most \(3^N e^{o(N)}\). Relative
to the factor \(s_{a_j}\), a form of type (12) costs at most
\(\lambda^{a_j-b_{j-1}}e^{o(N)}\) and an ordinary form costs at
most \(\lambda^N e^{o(N)}\). Since
\[
 a_1+\sum_{j\ge2}(a_j-b_{j-1})=b_m-L_N\le N-L_N,
\]
the full product at infinity is at most
\[
 e^{o(N)} \bigg(\prod_j s_{a_j}^{r_j}\bigg)
     \lambda^{h(N-L_N)+mDN}.
 \tag{13}
\]

**Combining the three places.** The key dimension inequality is
\[
 \sum_j b_j r'_j-\sum_j a_j r_j\ \ge\ h L_N .
 \tag{14}
\]
For each cut \(v\in[0,N)\) take the sum of the spaces with
\(a_j\le v\), and separately the sum with \(b_j>v\). The two
sums together span \(V\), so the dimension of their intersection is
\[
  \sum_{a_j\le v} r_j+\sum_{b_j>v} r'_j-q .
\]
It is at least \(h\) throughout \([a_j,b_j)\), because the whole
space \(V_j\) occurs in both sums. Integrating gives (14). This
argument allows arbitrary further rational dependencies between
the projected variables.

By (13)–(14) the product for all three places is at most
\[
 e^{o(N)}\lambda^{h(N-L_N)+mDN}\,2^{-h L_N}.
 \tag{15}
\]
Its logarithm divided by \(hN\) is at most
\(\rho-\ell\log3+\rho mD/h+o(1)\). This is strictly negative
in the limit if \(D/h\) was chosen small enough. The coordinates
have a common denominator of size \(e^{o(N)}\), by (10) and
the finite dimension. Clear it. The product is still exponentially
small, and the resulting integer vector has sup norm at most
\(\exp(O(N))\). It is nonzero on a large set.

For \(q\ge2\) the cited Subspace Theorem now gives a fixed nonzero
rational dependence on a large set, since finitely many proper
subspaces cover the vectors there. This contradicts our choice of
a basis of rational sequences. For \(q=1\) the contradiction follows
directly from \(|y|\,|y|_2|y|_3\ge1\) for a nonzero integer \(y\),
with the fixed nonzero scalar factors in the three forms. This
proves the lemma.

## 6. Finishing the small-value theorem

By Sections 4–5 the compact set \(K\) can be covered by finitely
many intervals of total length at most \(\mu+\varepsilon\) for
every \(\varepsilon>0\). Enlarge them slightly to open intervals
at an additional cost of at most \(\varepsilon\). On a large set
all selected indices in \([\gamma N,N]\) lie, after division by
\(N\), inside this cover. Otherwise choose a sequence of excluded
selected indices on a large set. Its limiting time belongs to \(K\)
by definition and to the complement of the open cover by closedness,
a contradiction. Thus the upper density is at most
\(\gamma+\mu+2\varepsilon\), as we could start with an ultrafilter
containing any subsequence approaching the upper density. Let
\(\gamma,\varepsilon\) tend to zero.

If the assertion about long intervals failed, take an ultrafilter
containing a subsequence for which the longest interval without a
selected index in \([N/2,N]\) has length \(o(N)\). With
\(\gamma=1/2\) every time in \([1/2,1]\) would then be in \(K\).
Its length \(1/2\) exceeds \(\mu\), a contradiction. This
completes the proof of Theorem 2.

## 7. Retaining the phases at an unsafe point

We use the elementary constructions in [the digit note](digit.md),
Sections 1–5. We recall what is needed and give the additional
polynomial cancellation argument.

At fixed credit \(a\), every full arithmetic progression has a
subprogression consisting entirely of unsafe positive integers. If
the step has 2-adic valuation \(l\), its residue modulo \(2^l\)
fixes the first \(l\) parities. Extend these by \(a+2l+1\) odd
parities. The parity word bijection determines a consistent finer
residue modulo a power of 2, which can be imposed by the Chinese
remainder theorem. The added odd parities spend more than the
maximum possible credit after the first \(l\) tests.

With synchronized automata, take the product automaton in the
specified integer base \(b\). Sections 2–3 of the digit note
construct a fixed word \(Z_*\). If it occurs strictly after the first
digit of \(x\), aligned with zero credit digits, then for every
modulus \(P_0\) there is a family of unsafe alternatives \(x'\)
at this credit with the same automaton outputs, congruent to \(x\)
modulo \(P_0\). They have the form
\[
 x'=\operatorname{val}_b(A_* U S_*),
\]
where the prefix and suffix are fixed, the prefix starts with a
nonzero digit, and \(U\) ranges over a regular language accepting
at least \(c b^n\) words of length \(n\) along some unbounded
sequence of lengths, for a fixed \(c>0\). All these data may
depend on the point and modulus. Without automata use the preceding
unsafe progression directly. No word condition is needed in this case.

We claim that these alternatives can be made arbitrarily large
with \(z(x')=(\{\alpha_l(x')^r\})_{r,l}\) arbitrarily close
modulo 1 to \(z(x)\). The following cancellation fact suffices.
Write \(e(t)=\exp(2\pi\mathrm i t)\) and let \(w_n(k)\) be the
indicator that the padded length-\(n\) base-\(b\) string of \(k\)
is accepted by a fixed finite automaton. For \(D\ge1\) and
fixed irrational \(\xi\), uniformly in all the lower coefficients,
\[
 b^{-n}\sum_{0\le k<b^n} w_n(k)
  e(\xi k^D+\xi_{D-1}k^{D-1}+\cdots+\xi_0)\to0 .
 \tag{16}
\]
At degree one this is Section 4 of the digit note, summing over
finitely many final states. For higher degrees put \(M=b^n\)
and write \(y_k\) for the summand. For any fixed \(H\ge1\)
Cauchy–Schwarz applied to sums of \(H\) shifts, extending by zero
and expanding the square, gives
\[
 \left|M^{-1}\sum y_k\right|^2\le
 \left(1+\frac{H-1}M\right)\left[
 \frac1H+\frac2H\sum_{h=1}^{H-1}
 \left|M^{-1}\sum_{0\le k<M-h}y_{k+h}\overline{y_k}\right|
 \right].
\]
For each fixed \(h\), the simultaneous tests at \(k,k+h\)
including the no-overflow requirement define another regular
language on the string of \(k\). One can read from the right,
perform the addition with finite carry, and maintain the maps of
the two digit suffixes on the finite state set. Reversing a finite
automaton and determinizing gives the usual direction of reading.
The difference polynomial has degree \(D-1\) and fixed irrational
leading coefficient \(D h\xi\). The induction hypothesis makes
every displayed correlation tend to zero, uniformly. Letting
\(H\) increase proves (16).

For a nonzero integer combination of the phases, the highest active
power has irrational coefficient by independence of \(1,\alpha_l\).
Writing \(k=\operatorname{val}_b(U)\), the integer \(x'\) is
affine in \(k\) with fixed positive slope \(b^{|S_*|}\) and
length-dependent intercept. Thus the resulting polynomial has a
fixed irrational leading coefficient. In the progression case use
all \(0\le k<b^n\) and the fixed positive step as slope. By (16)
all the nonconstant Fourier averages tend to zero on the stated
length subsequence, even when divided by the number of accepted
strings. To deduce the claim, average
\[
  \prod_{r,l}\cos^{2R}(\pi(z_{r,l}(x')-z_{r,l}(x)))
\]
for fixed \(R\). The constant Fourier coefficient is at least
\((2R+1)^{-pd}\), and outside any fixed neighborhood of the
desired phases the product decays exponentially in \(R\). Choose
\(R\) first and then take large lengths. Boundedly many small
alternatives do not affect the limit. Each original phase lies
strictly between 0 and 1, so sufficiently close approximation
modulo 1 also gives ordinary closeness.

## 8. Application to safe sets

Collect the algebraic coefficients of all phase polynomials in the
finite list of tests and take a rational basis for their span together
with 1, including 1 as the first element. Divide the remaining
basis elements by a common positive integer so the coefficients
on them in all the phase polynomials are integral. These scaled
basis elements give the vector \(\alpha\) in Theorem 2. Choose
\(d\ge1\) at least the largest degree in \(x\) of a phase.
If there are no irrational coefficients, one may adjoin
\(\sqrt2\) as an unused independent phase.

Fix an index \(i\), credit \(a=a_i\), and the residue of \(x_i\)
modulo a common denominator of all the rational components. On that
residue, every phase polynomial modulo 1 is an affine function of the
variables \(Z_{r,l}\), taken modulo 1. Indeed its rational part
modulo 1 is fixed by the residue and credit, and every positive
power \(x^r\) multiplying \(\alpha_l\) has an integer coefficient
when the credit is fixed. Constant powers give algebraic offsets.
At the current point subtract the relevant integer to put each affine
function in \([0,1)\). If a function is constant in \(Z\), represent
its fractional part directly by that constant in \([0,1)\).

For a nonconstant affine function include its resulting branch
expression as a possible small-value observation. Its nonconstant
coefficients are integers, so it is nontrivial. In the absence of an
exponentially small observation, the current point avoids every branch
boundary. In fact only exact equality at the lower boundary would be
an issue for retaining the current branch in a sufficiently small
neighborhood. These branch polynomials have coefficients bounded by
\(\exp(o(i))\), including the subtracted integer, since
\(\log(1+a_i)=o(i)\).

Substitute the branch expressions into each outer polynomial and
write the result as
\[
 \sum_{j=0}^{J} x^j R_j(Z).
\]
If all \(R_j\) vanish identically, this test has fixed zero value
on the chosen branches at this credit. Otherwise take as another
possible observation the highest \(R_j\) which does not vanish
identically. Its coefficients have exactly the height form required
in Theorem 2, by expansion in the finitely many real constants of
the tests. Their absolute values are at most \(\exp(o(i))\).
Here is why at least one coefficient has absolute value at least
\(\exp(-o(i))\).

* For type 2 the phases do not depend on credit. There are finitely
  many branches and residue possibilities. Each coefficient on each
  such branch is a fixed real polynomial in \(a\). Its nonzero
  values on nonnegative integers are bounded away from zero, by
  growth at infinity or constancy.
* For type 3 all coefficients belong to a fixed number field, with
  a fixed denominator clearing them to algebraic integers and all
  conjugates bounded by \(\exp(o(i))\). The nonzero norm gives the
  required lower bound. This is where the algebraicity condition on
  the outer polynomial of type 3 is used.

Choose \(0<c<\rho\). If all possible observations at this index have
absolute values exceeding \(e^{-ci}\), each nontrivial test has at
\(x_i\) the sign of its chosen leading coefficient, for all
sufficiently large \(i\). This follows from (2), bounded degree and
the coefficient upper bounds. At fixed credit and fixed branches,
the same sign holds at all sufficiently large alternatives with phases
sufficiently close to the original ones, by continuity.

Now suppose the point is a visit to the safe set. When required, assume
the fixed word from Section 7 is present. The point lies beyond every
periodicity threshold for large \(i\), by (2) and the growth condition
on credit. Include every period and the residue denominator in
\(P_0\). Section 7 then supplies an unsafe alternative with the same
test answers unless some observation has size at most \(e^{-ci}\).
Safety forces such an observation. Choose one at each such visit, across
all the finitely many sets if taking a union. This gives precisely
the hypotheses of Theorem 2.

Finally, Section 5 of [the digit note](digit.md) bounds the number
of missing-word exceptions in any interval of length \(N\) by
\(O(N/(\log N)^\kappa)\) for some \(\kappa>0\). The same argument
applies here because its only use of the polynomial credit bound
was to place the first \(\lfloor\log_b\log N\rfloor\) digits of
\(x_i\) strictly above those of the credit after discarding
\(O(\log N)\) early indices. The assumption
\(\log(1+a_i)=o(i)\) suffices for this. The exceptions add over a
finite union. Applying Theorem 2 and restoring these exceptions
proves (1) and both gap assertions of Theorem 1.
