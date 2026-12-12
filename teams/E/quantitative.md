# Quantitative bounds on exceptional lengths

This supplements [the short proof](proof.md). The outcome is an explicit
bound on the **number of widely separated exceptions**. The last
possible exception need not be small. The proof also yields a growing
factor-complexity multiplier on a set of logarithmic density one.

Use \(q=2/3,\ b=\log_2 3,\ c=1/b\). A list of positive integers is
*separated* if it is increasing and each term is at least twice its
predecessor. All quantities called dimensions are rational dimensions.

## 1. Statement for sums

Fix positive integers \(g,d,K\), an integer \(B\ge2\) and \(0<\eta\le1/2\).
At length \(L\), allow the following data to vary arbitrarily.

* \(0\le a_i\le L\) are \(g\) integer exponents. Put
  \(u=(q^{a_1},\ldots,q^{a_g})\).
* \(y_i\in\mathbb Q,\ |y_i|\le B,\ 3^{\ell_i}y_i\in\mathbb Z\)
  for \(1\le i\le d\), with \(\ell_i\) nonnegative integers.
* \(P_i\) are integer polynomials in \(g\) variables with individual
  degrees at most \(K\), coefficients of absolute value at most \(B\).

Call the length bad when some such data satisfy
\[
 R=\sum_{i=1}^d P_i(u)y_i,\qquad
 |R|_\infty\ge 1/B,\qquad |R|_2\le2^{-L},\qquad
 b\sum_i\ell_i\le(1-\eta)L. \tag{8}
\]
Define integers
\[
 m=\lceil16gK/\eta\rceil,\quad D=d(m+K+1)^g,\qquad
 N=\max(100,D,\lceil\log_2 B\rceil,\lceil1/\eta\rceil).
\]

**Theorem Q.** Every separated list of bad lengths has at most
\(2^{N^5}\) elements. In particular the bad lengths are finite.
The estimate is deliberately generous to simplify the constants.

### External quantitative theorem used

Use [Evertse and Ferretti, *A further improvement of the quantitative
Subspace Theorem*, Theorem 2.1, pp. 519–520](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=7),
specialized to \(\mathbb Q\). For dimension \(n\ge3\), take independent
rational forms \(L^{(v)}_i\) at each place, the coordinate system except
at finitely many places. Let \(R_0\) exceed the number of distinct forms.
Let \(\Delta\) be the product over places of the local absolute determinant
of the chosen system, and \(\mathcal H\) the product of the local maximum
absolute determinant among all \(n\)-tuples from the union of the systems.
Real weights \(c_{iv}\) vanish away from finitely many places, sum to
zero at each place and satisfy \(\sum_v\max_i c_{iv}\le1\). Write
\[
 H_Q(z)=\prod_v\max_i\{|L_i^{(v)}(z)|_v Q^{-c_{iv}}\}.
\]
For \(0<\xi\le1\) the theorem gives a list of at most
\[
 10^6\,2^{2n}n^{10}\xi^{-3}
 \log(3\xi^{-1}R_0)\log(\xi^{-1}\log(3R_0))
 \tag{9}
\]
proper rational linear subspaces. For **each** \(Q>\max(\mathcal H^{1/R_0},
n^{1/\xi})\), **one** subspace on this list contains every rational
vector with \(H_Q(z)\le\Delta^{1/n}Q^{-\xi}\). The common subspace at
each \(Q\) is used below when padding small dimensions. Logs in (9)
are natural.

## 2. A finite rank argument

Consider any finite separated list and pick one witness per length.
There are at most \((2B+1)^{d(K+1)^g}\le 2^{N^3}\) choices of the
polynomial tuple. Work with one fixed tuple. At each length take the
\(D\)-coordinate point
\[
 X=(u^\nu y_i)_{0\le\nu_j\le m+K,\ 1\le i\le d}
\]
where \(u^\nu=\prod u_j^{\nu_j}\). For any nonempty sublist define its
rank \(r\) to be the dimension of the span of its points. It is positive
by (8). We will split the sublist into at most \(2^{4N^3}\) sublists
of strictly smaller rank and at most \(3N^2+1\) individual points.

Let \(L_0\) be the earliest length by which the sublist spans its
rank \(r\). All earlier points constitute one lower rank sublist.
The interval \([L_0,2^{3N^2}L_0]\) contains at most \(3N^2+1\) lengths
by separation. We analyze the remaining points, using linear algebra
on the **whole** current sublist, including the early spanning points.
We recompute the linear algebra on each child sublist.

Let \(V_j\) be the space of functions on this sublist spanned by the
monomials \(u^\nu\), \(0\le\nu_i\le j\), and let \(r_j=\dim V_j\).
Then
\[
 r_{m+K}\le (1+K/(m+1))^g r_m\le (1+\eta/4)r_m . \tag{10}
\]
Indeed, increase the box bounds one variable at a time. Holding the
others fixed gives spaces \(W_s=\sum_{j=0}^s T^j W_0\), where \(T\)
multiplies a function by the chosen coordinate of \(u\). The increments
in dimension are nonincreasing, including the first increment from the
zero space, since \(T\) induces surjections between successive quotients.
The next \(K\) increments therefore add at most \(K\dim W_m/(m+1)\).
Use \((1+K/(m+1))^g\le e^{\eta/16}\le1+\eta/4\).

Choose monomial bases for \(V_m,V_{m+K}\). The \(d\) multiples of the
second basis by the \(y_i\) span all coordinate functions of \(X\).
Select \(r\) of these coordinates forming a basis and write their values
as \(z_l=q^{t_l}y_{i_l}\). In particular each label \(i\) occurs at most
\(r_{m+K}\) times. The \(r_m\) multiples of \(R\) by the first monomial
basis are independent functions, since \(R\ne0\) everywhere on the
sublist. Write them as rows \(F_j(z)=q^{s_j}R\), with \(s_j=\nu\cdot a\).
All \(s_j,t_l\) lie in \([0,NL]\) since
\(g(m+K)\le(m+K+1)^g\).

Cramer's rule gives a common integer \(1\le H\le 2^{N^4L_0}\) and
integer rows \(A_j=H F_j\) with entries of absolute value at most
\(2^{N^4L_0}\). To see this, use \(r\) independent points of length
at most \(L_0\). On each point clear every denominator by
\(3^{(N+1)L_0}\). The entries for \(z_l\) and \(F_j\) then have magnitude
at most \(2^{6NL_0}\) since each \(F_j\) is a sum of at most \(D\)
terms, with coefficients bounded by \(B\) and exponent bounded by
\(g(m+K)L_0\). Bound each relevant minor by
\(r!\,2^{6rNL_0}\). The resulting rows represent the functions on the
entire sublist.

## 3. Pivots, including small separations of exponents

For a late point \(L>2^{3N^2}L_0\), order the \(A_j\) by decreasing
\(s_j\), breaking ties by index. Also order the columns by increasing
\(t_l\). These orderings have at most \((N!)^2\) possibilities. For each
ordering do elimination in row order, always choosing the leftmost
available nonzero entry of the eliminated row as pivot. At row \(j\)
one may eliminate earlier pivots by the combination
\[
 C_j=\sum_{h\le j}c_h A_h,\qquad c_j\ne0,\qquad
 |c_h|\le 2^{N^6L_0},\quad c_h\in\mathbb Z.
\]
Take signed minors on the preceding pivot columns, with the empty
determinant equal to 1. The previous square minor is nonsingular by
construction, and the bound follows from the preceding entry estimates.
Every such combination is fixed for the given ordering and sublist.

If any \(z_l=0\), put the point into the corresponding hyperplane.
For each row and each suffix \(h_0,\ldots,j\), also separate points with
\(\sum_{h=h_0}^j c_h A_h(z)=0\). These are proper hyperplanes in the
selected coordinates, by row independence and \(c_j\ne0\). There are
at most \(N+N^2\) per ordering. Every such hyperplane lowers rank in
the original point space, because the selected coordinates identify
its span with \(\mathbb Q^r\).

At every remaining point,
\[
 \left|\sum_{h\le j}c_h q^{s_h-s_j}\right|\ge 2^{-2^{N^2}L_0}. \tag{11}
\]
Here is an elementary check. Read the exponents in reverse row order,
so \(0=u_1\le\cdots\le u_j\). Every partial sum is nonzero by the suffix
test and hence has magnitude at least \(3^{-u_i}\) after term \(i\).
Put \(M_0=N^6L_0\). If a first gap of the form
\(u_{i+1}\ge 8(u_i+M_0)\) occurs, the remaining terms total at most
\(N2^{M_0}q^{u_{i+1}}\le 3^{-u_i}/2\) in absolute value, using
\(q<2^{-1/2}\). Up to this gap, or through the last term if no such
gap occurs, \(u_i\le16^N M_0\). Both cases give (11). This argument
allows arbitrarily large or small differences and exact ties.

Let \(l(j)\) be the pivot of \(C_j\). Its exponent is smallest among
columns with nonzero entries in this row. Since \(|R|\ge1/B\),
\[
 B^{-1}q^{s_j}2^{-2^{N^2}L_0}
 \le |C_j(z)|
 \le N^2 2^{2N^6L_0}B q^{t_{l(j)}} .
\]
Thus \(t_{l(j)}-s_j\le 2^{2N^2}L_0\le\eta L/8\).
At 2 replace just these pivot coordinate forms by the original rows
\(A_j\). At all other places retain the coordinate forms. Independence
follows from the invertible pivot minor. In particular
\(|A_j(z)|_2\le2^{-s_j-L}\).
As in [the proof of Lemma 3](proof.md), the product over all forms at
the three places \(\infty,2,3\) now has base-two logarithm at most
\[
 N^2+r_{m+K}(1-\eta)L-r_m(1-\eta/8)L\le -\eta L/2. \tag{12}
\]
We used (10), \(r_m\ge1\) and the late-point threshold. All values in
this product are nonzero.

## 4. Applying the quantitative theorem

For each selected form at each of the three places round its log norm
divided by \(L\) (base two) **up** to the next multiple of \(1/(100N^2)\),
keeping exact multiples fixed. Denote the rounded values by \(b_{iv}\).
Their absolute values are at most \(10N\). Indeed all the evaluated
forms used at a point are nonzero and, after clearing \(3^{(N+1)L}\),
have integer numerators of magnitude at most \(2^{7NL}\), by the earlier
bounds and \(H\le2^{N^4L_0}\). For the bound at 3, the denominator is
a pure power of 3, so the absolute logarithm is at most the maximum
of the two logarithmic heights. The rounded arrays have at most
\((2000N^3+3)^{3N}\le2^{N^3}\) possibilities. Equation (12) gives
\(\sum b_{iv}\le-\eta/3\).

Take \(Q=2^{100NL}\). For the moment use \(r\) coordinates and set
\(c_{iv}=(b_{iv}-\overline b_v)/(100N)\), with \(\overline b_v\)
the mean at that place. Elsewhere use weight zero. The local sums
vanish and \(\sum_v\max_i c_{iv}\le0.6\). At places outside the three,
the coordinates are integral. Hence
\[
 H_Q(z)\le 2^{L\sum_v\overline b_v}\le 2^{-\eta L/(3r)}.
\]
To treat all dimensions with the same theorem, take
\(n=\max(3,r)\) and pad by \(p=n-r\) extra coordinate forms at every
place. Set \(\gamma=1/(10^5 N^3)\).
At infinity give each new coordinate weight \(\gamma\), decreasing
each old weight by \(p\gamma/r\). All other new weights are zero.
The local sum and maximum conditions still hold. For \((z,0)\)
the increase is at most \(Q^{2\gamma}\), giving twisted height at
most \(Q^{-\gamma}\), since \(\eta/(300Nr)\ge1/(300N^3)\).
Each extra unit vector also has twisted height exactly \(Q^{-\gamma}\).

Use \(\xi=\gamma/2,\ R_0=3N\) in (9). The forms are integral and their
union includes the coordinate system. A determinant bound using
\(n!\,2^{nN^4L_0}\) gives \(\mathcal H\le2^{N^6 L_0}\) and
\(\Delta\ge2^{-N^6 L_0}\), since only the chosen determinant at 2
can differ from 1. By \(L>2^{3N^2}L_0,\ N\ge100\),
\[
 Q>\max(\mathcal H^{1/R_0},n^{1/\xi}),\qquad
 Q^{-\gamma}\le \Delta^{1/n}Q^{-\xi}.
\]
All weights and forms are fixed on this ordering and rounded array.
The number in (9) is at most \(2^{N^3}\), using \(n\le N\) and
\(\xi^{-1}=2\cdot10^5N^3\). For a given \(Q\) the common covering
subspace contains the padding vectors, so it cuts the original
coordinate plane in a proper subspace. Thus all remaining points
fall in at most \(2^{N^3}\) lower rank sublists per ordering and array.

Counting the earlier sublist, orderings, hyperplanes, arrays and
covers gives at most
\[
 1+(N!)^2(N+N^2+2^{2N^3})\le2^{4N^3}
\]
children of smaller rank. The rank-zero list is empty. The bound
\(2^{5N^3r}\) per polynomial tuple follows by induction, allowing
the \(3N^2+1\) individually counted points at each node. Multiplying
by the tuple count gives at most \(2^{N^5}\). This proves Theorem Q.
No estimate of the heights of the subspaces returned by the external
theorem was used. \(\square\)

## 5. Applying Q to backward copies with explicit parameters

Fix \(0<\eta\le1/2\). Suppose a length \(L\) has a description by at
most \(r\ge1\) disjoint consecutive phrases, each free, constant or
a signed backward copy as in [Theorem 1](proof.md). Let \(U\) denote
the total free length and suppose
\[
 bU\le(1-2\eta)L. \tag{13}
\]
Then Theorem Q applies with the following choices. Here \(r\)
can be any upper bound on the phrase count.
\[
 p=\lceil4r/\eta\rceil,\quad g=32(r+1),\quad d=16(r+1),\quad
 K=16(p+r+1),\quad B=2^{100(p+r+1)^2}.
 \tag{14}
\]

To prove this, center the bits as \(v_i=2e_i-1\) and put
\(P(t)=\sum_{j<t}v_j q^j/3\). Then
\[
 15-P(L)=q^L(2x_L-1),\qquad |15-P(L)|\ge14.
\]
For a copy phrase \([a,b')\) write \(D_0\) for the backward distance
and \(\sigma\in\{1,-1\}\) for its sign in these coordinates.
Use the following recursion for \(P(t)\), assigning a boundary point
to the phrase on its left, and using \(P(0)=0\).

1. If \(D_0>L/p\) use
\[
 P(t)=P(a)+\sigma q^{D_0}\big(P(t-D_0)-P(a-D_0)\big).
 \tag{15}
\]
This handles self-overlap directly.
2. If \(D_0\le L/p\), use an additional literal \(V\) of length \(D_0\),
the signed image of the preceding \(D_0\) letters. The phrase is
a prefix of \(V,\sigma V,V,\sigma V,\ldots\). Write \(t-a=jD_0+h\)
with \(0\le h<D_0\). Then
\[
 P(t)=P(a)+q^a\left(
 \frac{1-(\sigma q^{D_0})^j}{1-\sigma q^{D_0}}G(V)
 +(\sigma q^{D_0})^j G(V[0:h])\right).
 \tag{16}
\]
3. In a free phrase use \(P(a)+q^aG(v[a:t])\).
In a constant phrase of sign \(u\) use \(P(a)+u(q^a-q^t)\).

These are identities of finite sums. Along every recursion path each
edge other than \(t\mapsto t-D_0\) enters an earlier phrase or reaches
zero. Each such subtraction edge reduces the time by more than \(L/p\).
Hence there are at most \(p+r\) edges on a path. The branching is at most
three for recursive calls.

For the number of distinct terminal requests, start chains at \(L\)
and all \(a,a-D_0\) used as fixed arguments (at most \(2r+1\) starts).
Continue each chain by **only** the variable subtraction in (15)
while it applies. Every request for a formula other than (15) is at the
end of one of these chains, because each other incoming edge has a
fixed argument. Thus there are at most \(2r+1\) distinct terminal times.
Split each free phrase and each extra literal \(V\) at all its requested
prefix ends. Their nonempty atoms together number at most \(3r+1\)
since there is at most one literal per phrase and one cut per terminal
time. Take all their \(G\) values and the extra coordinate 1 with zero
cost, padding by zeros. Each atom has absolute value at most 1 and
denominator dividing 3 raised to its length. The cost is at most
\(U+rL/p\), which after multiplying by \(b<2\) is at most
\((1-\eta)L\) by (13).

Multiply \(15-P(L)\) by the product of \(1-\sigma q^{D_0}\) over
the small-distance phrases. Each path uses a particular such phrase
at most once. The product has 2-adic norm 1 and real absolute value
at least \(3^{-r}\). This supplies the last two norm requirements
in (8). All shifts in the resulting polynomials can be generated
by exponents in \([0,L]\), namely the \(a,D_0\) (at most \(2r\)),
the terminal \(t,jD_0\) (at most \(4r+2\)), and the atom starts
within their literals (at most \(3r+1\)). Thus \(g\) suffices.
Each path uses at most \(p+r\) factors from (15), at most four
additional factors in a terminal term after splitting literals, and
at most \(r\) denominator factors. The individual degrees are below
\(K\). There are at most \(3^{p+r+2}\) nodes in the expanded recursion,
at most \(10(3r+2)\) signed terms per node before expanding the
remaining clearing factors, and at most \(2^r\) terms from those
factors. Even including the leading 15 the coefficient bound \(B\)
holds. The choices in (14) therefore prove the claim. \(\square\)

## 6. Consequence at growing orders

Let \(k\ge3\) be an integer and take \(L=kn\).
If \(p^\pm_L(n)\le(1-2\eta)cL\), there is at least one repeated
factor up to sign since \(L-n+1>cL\). The bin construction in
[§4 of the short proof](proof.md) selects at most \(2k\) copies
leaving at most \(p^\pm_L(n)\) positions free. Splitting at their
endpoints gives at most \(r=4k+1\) phrases. Thus (14) and Theorem Q
bound the size of every separated list of such \(n\) by \(2^{N^5}\).
This also holds with the full word count \(p^\pm(n)\) in place of
the local count.

Here is one asymptotic form. Use natural logs on a sufficiently large
domain, and write
\[
 f(x)=\frac{\log\log\log x}{\log\log\log\log x}.
\]
There is an absolute \(C>0\) for which
\[
 p^\pm(n)\ge C n f(n)
 \quad\text{outside a set of logarithmic density zero}. \tag{17}
\]
In fact for some absolute \(a>0\) the same statement holds for
\(p^\pm_{\lfloor a f(n)\rfloor n}(n)\), with a possibly smaller \(C\).

For clarity about the order of quantifiers, fix \(\eta=1/4\).
By (14), \(N\le\exp(C_1 k\log k)\) for all \(k\ge3\), with an absolute
constant \(C_1\). In a finite set of bad orders for a particular \(k\),
select the smallest remaining \(n_0\), remove all orders in
\([n_0,2n_0)\), and repeat. This selects a separated list and removes
harmonic mass at most 1 at each selection. Hence the sum of \(1/n\)
over all bad orders at that \(k\) is at most
\(\exp(\exp(5C_1 k\log k))\). Choose \(a>0\) small enough that
\(5C_1 k\log k\le\frac12\log\log\log X\) for
\(3\le k\le a f(X)\) and sufficiently large \(X\). The function \(f\)
is eventually increasing. Summing over all such \(k\) gives total
exceptional harmonic mass through \(X\) bounded by a constant plus
\[
 a f(X)\exp(\sqrt{\log\log X})=o(\log X).
\]
This proves the claim by taking \(k=\lfloor a f(n)\rfloor\), which
is eventually at least \(a f(n)/2\), and \(C=ca/4\). The density
here is over **orders in one fixed word**. No averaging over initial
conditions occurs. The fixed-multiplier limit for all orders follows
separately from [Theorem 2](proof.md).

The same reasoning applies directly to (13) with
\(r=\lfloor a f(L)\rfloor\) and fixed \(\eta\), after shrinking \(a\)
as necessary. A logarithmic-density exception bound still permits
isolated exceptional lengths of unknown size. Neither (17) nor
Theorem Q bounds the first time the odd count may exceed twice the
even count.
