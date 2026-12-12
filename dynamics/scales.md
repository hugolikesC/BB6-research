# A quantitative factor count on almost all length scales

For any integer seed \(x_0\ge2\) use the arithmetic orbit
\[
             x_{j+1}=\lfloor 3x_j/2\rfloor,\qquad e_j=x_j\bmod 2 .
\]
Write \(P_{x_0,N}(k)\) for the number of distinct length-\(k\) factors
within its first \(N\) symbols, continuing regardless of balance. We
bound the number of scales of low complexity, with the same exceptions
for many initial values at once. We also give a quantitative lower
bound on the number of phrases in **every sufficiently long prefix**.
These results supplement [the qualitative argument](blocks.md).

**Theorem.** For each integer \(A\ge1\), put \(M=8A\).
The number of indices \(j\ge0\) for which there is an integer
\(2\le x_0\le 2^{N/10}\) with
\[
             N=M2^j,\qquad P_{x_0,N}(2^j)\le A2^j
\]
is bounded by
\[
                 2^{\,2^{\,2^{18} A\log_2(A+2)}}.                \tag{1}
\]
The bound is very large and does not constrain the *last* such index.

**Consequences.** For large \(k\) write
\[
    g(k)=2^{-26}\frac{\log_2\log_2\log_2 k}
                              {\log_2\log_2\log_2\log_2 k}.
\]
Outside a set of lengths meeting at most \(X^{o(1)}\) of the dyadic
bands \([2^j,2^{j+1})\), \(0\le j\le X\), we have simultaneously
\[
      P_{x_0,\lceil45k g(k)\rceil}(k)>k g(k)
                \quad\text{for every integer }2\le x_0\le 2^{k g(k)} .
                                                                        \tag{2}
\]
We put finitely many small lengths in the exceptional set. Also, for
every sufficiently large \(n\), for every \(2\le x_0\le 2^{\sqrt n}\),
a parsing of the first \(n\) symbols into single literals and copies
requires at least \(g(n)\log_2 n\) phrases. Copies can overlap their
sources. The factor and parsing estimates apply to many translated
windows of the orbit of 8 simultaneously, as detailed in Section 8.
These statements give no estimate on the number of odd symbols and
leave the balance question for \(x_0=8\) open.

The proof uses the quantitative Subspace Theorem to count bad scales
after making the scales well separated. The complication is that
linear dependencies among the possible coordinates can depend on the
scales being tested. We work on a **finite family** of scales. First
we find a short initial part sufficient to determine all dependencies
in the family. Its vectors control the sizes of the coefficients used
to handle much larger scales. If a proper subspace contains many of
those later vectors, we repeat on that subfamily with strictly lower
rank. We need a bound on the number of subspaces, even when their
defining coefficients are unknown.

For related quantitative arguments, [Ralf Stephan](https://arxiv.org/abs/2610.30937)
uses subspace counts to obtain a stronger infinitely-often multiplier
for the steering word of the powers of \(3/2\). Rounding each power
is different from iterating the floor map. In shortcut Collatz
dynamics, [Cassian Mahler](https://rstation.ai/problems/collatz/papers/236)
uses spanning samples to control the heights of relations in a
quantitative analysis of certain low-complexity families. The fixed
multiplier in this note permits a count for all \(A\), varying seeds
and arbitrary descriptions of the specified cost.

## 1. The quantitative theorem used

Use \(S=\{\infty,2,3\}\), with \(|v|_v=v^{-1}\) at a finite prime.
Here is the specialization of [Evertse, *On the quantitative Subspace
Theorem*, equations (2.3)–(2.4) and Theorem B](https://arxiv.org/pdf/1008.2268#page=6)
that will suffice. Take \(m\ge3\) variables. At each \(v\) use \(m\)
independent rational linear forms, with determinant of absolute value
1 at that place, and with rational coefficients of height at most
\(H_0\). A rational number in lowest terms has height the larger of
the absolute numerator and denominator. Use fixed real exponents
\(c_{i,v}\) satisfying
\[
 \max_i c_{i,\infty}=1,\qquad
 \max_i c_{i,2}=\max_i c_{i,3}=0,\qquad
 \sum_{i,v}c_{i,v}\le-\delta,\qquad 0<\delta\le1.
\]
The integer vectors \(X\) of height
\[
      H(X)=\max(1,\|X\|_\infty)>\max(2H_0,m^{2m/\delta})
\]
satisfying \(|L_{i,v}(X)|_v\le H(X)^{c_{i,v}}\) all lie in a union
of at most
\[
              4^{(m+9)^2}\delta^{-m-4}
                      \log(6m)\log\log(6m)                        \tag{3}
\]
proper rational linear subspaces. This uses the number field
\(\mathbb Q\), the coefficient degree bound 1, at most \(3m\) forms
and all the constants \(C_v=1\) in the cited statement. Its
nonprojective height agrees with the one displayed here for our
integer vectors. We use no bound on the heights of the resulting
subspaces.

## 2. Bounded formulas for a cheap description

Call \(j\) bad if for some integer \(2\le x_0\le2^{N/10}\) the
prefix of length \(N=M2^j\) can be described
using at most \(M\) copies and at most \(N/4\) literal bits, with the
copy convention of [blocks.md](blocks.md#1-a-general-statement).
It is enough to count bad \(j\). Indeed if \(k=2^j\) and
\(P_{x_0,Mk}(k)\le Ak\), emit a length-\(k\) copy whenever it has an
earlier start, otherwise emit one literal, and finish with fewer than
\(k\) literal symbols. This uses at most \(M\) copies and
\((A+1)k\le N/4\) literals.

Put \(\rho=2/3\) and for a finite word \(u\) of length \(l\) put
\[
       B(u)=\sum_{t<l}u_t\rho^t/3,\qquad
       F(t)=B(e_0\cdots e_{t-1}),\qquad Y=x_0-F(N).
\]
We use \(0\le B(u)\le1\) and \(3^l B(u)\in\mathbb Z\).
The recurrence gives
\[
           x_0/2\le Y=\rho^N x_N\le x_0,\qquad |Y|_2\le2^{-N}.            \tag{4}
\]

Fix one witnessing seed and description for each bad scale. The next goal is a
representation
\[
          Q(z)Y=\sum_{i=0}^r P_i(z)B_i,\qquad B_0=x_0,\quad l_0=0,  \tag{5}
\]
with the following uniform bounds. Here the \(B_i\), \(i>0\), are
weights of words of lengths \(l_i\), and
\[
 \begin{split}
   \sum_i l_i&\le 0.26N,\qquad r+1\le b=20(M+1),\\
   z_\nu&=\rho^{m_\nu},\quad 0\le m_\nu\le N,\quad
                       1\le\nu\le b,\quad m_1=N,\\
   3^{-M}&\le Q(z)\le1,\qquad |Q(z)|_2=1 .
 \end{split}                                                       \tag{6}
\]
All the polynomials have integer coefficients, degree at most
\(L=1000(M+1)^2\), and sum of absolute coefficients at most \(2^{L^2}\).
Unused variables can be set to 1 and missing weights padded by zero
with length zero. Formula (5) can vary with the scale. We will count
the choices using these bounds.

To prove the representation, merge the literal runs. The result has
at most \(2M+1\) segments. A copy at position \(i\) has distance \(d\)
and length \(l\). If \(l>d\) and \(d<N/(100M)\), replace that copy by
a segment generated by a periodic word starting there, charging its
length-\(d\) period as a new literal word. Its symbols are indeed the
successive repetitions of this word, truncated to \(l\). This costs
at most \(N/100\) more literals in all. The remaining copies will be
called ordinary in this proof.

Query \(F\) at \(N\), at all segment starts \(i\), and at \(i-d\)
for every ordinary copy. There are at most \(3M+2\) initial queries.
For \(t>0\) use the unique segment with \(i<t\le i+l\). There are
three cases.

1. In a literal run, \(F(t)\) is \(F(i)\) plus \(\rho^i\) times
   the weight of its length-\((t-i)\) prefix.
2. In a periodic segment of period word \(v\), length \(d=|v|\),
   write \(t-i=sd+u,\ 0\le u<d\). Then
   \[
   F(t)=F(i)+\rho^i\left(
           \frac{1-\rho^{sd}}{1-\rho^d}B(v)+\rho^{sd}B(v[0:u])
                         \right).
   \]
3. In an ordinary copy put \(s=\lceil(t-i)/d\rceil\). We have
   \(1\le s\le100M\) by the choice of the periodic segments. Matching
   symbols give
   \(F(t)=F(i)+\rho^d(F(t-d)-F(i-d))\). Iteration gives
   \[
       F(t)=\sum_{h=0}^{s-1}\rho^{hd}(F(i)-\rho^d F(i-d))
                              +\rho^{sd}F(t-sd).
   \]
   This adds only the query at \(t-sd\le i\) beyond the initial list.

The extra queries of case 3 form descending chains through earlier
segments, with at most one termination in cases 1 or 2 per initial
query. The base case is \(F(0)=0\). Cut the literal words and the
charged periods at all the terminal prefix endpoints in these two
cases. The resulting disjoint pieces have unchanged total length and
there are at most \(2M+1+3M+2\) of them. Their weights are the \(B_i\)
of (5). Every requested literal prefix weight is the sum of the
included piece weights multiplied by \(\rho\) to their relative
starting positions.

Use variables for the powers at \(N\), at the segment starts, at the
copy distances or periods, at the relative piece starts and at the
exponents \(sd\) in case 2. These are at most
\(1+(2M+1)+M+(5M+3)+(3M+2)\) variables. In case 3 all powers use
the one variable \(\rho^d\), with degrees at most \(100M\). Take
\(Q\) to be the product of \(1-\rho^d\) over the periodic segments,
one factor for each. It has the bounds in (6). Each path in the
expanded formulas visits every segment at most once, so these
factors clear the denominators. Each step along a path adds at most
\(100M+5\) to the degree, and clearing denominators adds at most \(M\)
more. Each step has at most \(1000(M+1)\) summands after expanding
the displayed sums and the prefix weights, counting signs separately.
Even allowing \(2^M\) summands for unused denominator factors on
every path, the absolute coefficient sum is bounded by
\[
          2^{M+1}(1000(M+1))^{2M+2}<2^{L^2}.
\]
This proves all the asserted bounds. In particular the number of
variables is linear in \(M\) even when small periods are repeated an
unbounded number of times.

## 3. Finite families and ranks

Fix the following integer parameters, used only for crude bounds,
\[
       T=(100 b L)^4,\quad K=bT+1,\quad U=(T+1)^{b+2}.
\]
They satisfy \(K\le U\) and \(U=\exp(O(M\log(M+2)))\).
We have \(U>2^{100}\) and \(L^2+2\le U\). We keep explicit
overestimates since it is useful to have a count independent of a
choice of exponents, seeds or linear dependencies.

Start with any **finite** set of bad scales. Group the scales by the
polynomials in (5), and by the order of all exponents
\[
             n(a)=\sum_{\nu=1}^b a_\nu m_\nu,\qquad
                  a\in[0,T]^b\cap\mathbb Z^b ,
\]
breaking ties by a fixed lexicographic rule. The monomial \(z^a\)
has value \(\rho^{n(a)}\). The number of orders is at most \(U!\).
There are at most \(U\) coefficient slots over all the polynomials
in (5), each with absolute value at most \(2^{L^2}\). Within each class also group
the integers \(j\) by residue modulo
\[
                             J=U^{20}.
\]
In the resulting family two successive values of \(N\) differ by at
least a factor of \(2^J\). The total number of classes is at most
\(U! 2^{U(L^2+2)} U^{20}\le 2^{U^3}\).

On any subfamily \(\mathcal F\) inside one such class, consider the
rational-valued functions
\[
       B_i z^a,\qquad 0\le i<b,\quad
                    a\in[0,T]^b\cap\mathbb Z^b .                   \tag{7}
\]
All ranks in the proof are ordinary matrix ranks over \(\mathbb Q\),
with rows indexed by members of the finite family and columns by
functions. Write \(u\) for the rank of the full list (7), so \(u\le U\).
Restriction to a subfamily where a nonzero function in its span
vanishes identically strictly decreases this rank. We shall bound
\(|\mathcal F|\) by induction on \(u\). If \(|\mathcal F|<11\), we
need no argument.

For \(0\le d\le T\) let \(r_d\) denote the rank of just the monomials
\(z^a\) in the box of side indices \(0,\ldots,d\). For \(d\ge10\)
we have \(r_d\ge11\), using the powers \(1,\rho^N,\ldots,\rho^{10N}\)
and the ordinary Vandermonde determinant. For some
\(10\le d\le T-L\),
\[
                         r_{d+L}\le 1.1 r_d.                       \tag{8}
\]
Otherwise, starting at \(d=10\) and stepping by \(L\) gives
\((1.1)^{\lfloor(T-10)/L\rfloor}>(T+1)^b\) as a strict lower bound
for \(r_T\), impossible. The displayed numerical inequality follows
from \(\log(1.1)>1/12\), \(\lfloor(T-10)/L\rfloor\ge T/(2L)\)
and \(\log(T+1)\le\sqrt T\).

Fix this \(d\) and put \(r'=r_d\). Choose a basis of these monomials
containing \(1,\rho^N\), with index set \(W\) in nondecreasing order
of \(n(a)\), putting 1 first. Multiply these
basis functions by \(B_0=x_0\), which preserves independence because
all seeds are nonzero. Extend this independent list to a basis drawn
from the \(B_i z^c\) with \(c\in[0,d+L]^b\), spanning that smaller part
of (7). Denote the extended basis functions by \(V_1,\ldots,V_m\).
Use \(c(t),i(t)\) for the labels of \(V_t=B_{i(t)}z^{c(t)}\) and
\(f_t=n(c(t))\) for its numerical power exponent at the member under
consideration. We have
\[
 \begin{split}
    &11\le r'\le m\le u\le U,\\
    &\sum_{t=1}^m l_{i(t)}
       \le r_{d+L}\sum_i l_i\le 1.1\, r'\cdot 0.26 N .             \tag{9}
 \end{split}
\]
In fact for any fixed \(i\) the number of basis elements carrying
that label is at most \(r_{d+L}\), since multiplication by \(B_i\)
is a linear map of spaces of functions.

Write \(Y'=Q(z)Y\). Each function
\[
                   Y'z^a,\qquad a\in W,                           \tag{10}
\]
lies in the span of the \(V_t\), by (5) and the degree bound.
These \(r'\) functions are independent since \(Y'\) is nowhere
zero, and they have a fixed matrix of coefficients in this basis
on the entire family. This matrix need not be the same for different
families.

## 4. Controlling coefficients from earlier vectors

Let \(N_0\) be the first member in increasing order of lengths at
which the rank of (7) on the initial part reaches \(u\). The part
strictly before \(N_0\) has full-list rank less than \(u\). On the
part through \(N_0\), restriction is injective on the span of (7).
In particular the \(V_t\) are independent there. Their values at
\(m\) members through \(N_0\) determine the coefficient matrix of
(10) by a nonsingular rational linear system.

For clarity, we record size bounds for the elementary algebra to be
used below. All entries \(V_t\) and \(Y'z^a\) at these \(m\) members
have absolute value at most \(2^{N_0/10}\) and denominators dividing
\(3^{(K+M+1)N_0}\), using (4)–(7) and the product formula for \(Q\)
in Section 2. Clearing by this common integer and applying Cramer's
rule shows that each entry of the coefficient matrix of (10) has
rational height at most \(2^{U^3N_0}\). Indeed the determinants
have size at most \(m!\,(2^{N_0/10}\cdot3^{(K+M+1)N_0})^m\),
which is smaller than this bound since \(K,M,m\le U\).

Perform Gaussian elimination on this coefficient matrix in the order
of the rows in \(W\). For each new row, subtract a combination of
previous rows to make the previous pivot columns zero. Choose as its
pivot a nonzero column of smallest \(f_t\), with ties broken using
the fixed order from Section 3 and then the labels. These choices
are fixed across the family. No eliminated row is zero. The pivot
columns \(t(a)\), \(a\in W\), form a nonsingular square minor of the
**original** matrix. For each \(a\) the eliminated row is an identity
of functions
\[
     Y'R_a=\sum_t h_{a,t} V_t,\qquad
     R_a=z^a+\sum_{a'\text{ preceding }a}\beta_{a,a'}z^{a'} .       \tag{11}
\]
Both the \(h_{a,t}\) and the \(\beta_{a,a'}\) have rational height
at most \(2^{U^8 N_0}\). To see a uniform bound without accumulating
a new cost at each elimination, first clear all \(mr'\le U^2\)
entry denominators by their product, at most \(2^{U^5N_0}\).
The resulting integral matrix has entries bounded by \(2^{2U^5N_0}\)
in absolute value. The combination of earlier original rows that kills the chosen columns
is solved directly on their nonsingular minor. Its coefficients are
ratios of determinants of size at most
\(U!\,(2^{2U^5N_0})^U\le2^{3U^6N_0}\). Forming the resulting row
by summing at most \(U\) terms of height at most \(2^{4U^6N_0}\)
gives the stated looser bound by clearing their denominators. The
height of the determinant of the full pivot minor and its reciprocal
is at most \(2^{3U^6N_0}\), by the same determinant estimate and
undoing the clearing factor.

For each \(a\), \(R_a\) is nonzero as a function on the family by
independence of the monomials indexed by \(W\). The function
\(B_0R_a\) belongs to the span of (7), is nonzero and vanishes at
exactly the same members. Thus those members on which \(R_a=0\)
form a subfamily of full-list rank less than \(u\). We can
therefore set aside these at most \(r'\) subfamilies. We now consider
only members with all \(R_a\ne0\) and \(N>N_0\), so \(N\ge 2^J N_0\).

## 5. A lower bound on a finite sum

We need the pivot chosen for row \(a\) to have
\[
                           f_{t(a)}\le n(a)+N/16 .                 \tag{12}
\]
This does not follow from abstract independence. The extra input is
the nonzero real size of \(Y'\) in (4) and (6).

Here is a useful elementary estimate. Let \(s\le U\), let
\(0\le v_1\le\cdots\le v_s\le V\) be integers, and let the rational
\(b_i\) have height at most \(2^W\) where \(W\ge1\). Then
\[
      \sum_i b_i\rho^{v_i}\ne0
      \quad\Longrightarrow\quad
      \left|\sum_i b_i\rho^{v_i}\right|
                   \ge \rho^V 2^{-2^{4U} W}.                    \tag{13}
\]
For a proof, clear all denominators by an integer of at most \(UW+1\)
bits. The new coefficients have magnitude at most \(2^{W'}\) with
\(W'=(U+1)W\). Start a group at exponent \(v_i\). If the partial
sum from \(i\) through \(j\) is nonzero, it has magnitude at least
\(\rho^{v_i}3^{-(v_j-v_i)}\) by clearing the denominator after taking
out \(\rho^{v_i}\). If this partial sum vanishes, discard the group
and restart at \(j+1\). Otherwise put \(g=v_j-v_i\). When
\[
             v_{j+1}-v_i > 4(g+W'+\log_2 U+2)
\]
the remaining terms have total magnitude at most half the partial
lower bound. This follows from \(\rho<2^{-1/2}\) and \(3<4\).
In this case stop. If the inequality fails, append the next term.
One also stops with the last nonzero partial sum if no terms remain.
The spread of any group constructed in this way is bounded by
\(4^{U+1}(W'+\log_2 U+2)\) by induction. This bounds the loss from
the denominator and gives (13) after undoing the initial scaling,
since \(1+UW+2\cdot4^{U+1}(W'+\log_2 U+2)\le 2^{4U}W\).
An entirely vanishing sum is excluded by hypothesis.

In (11) all exponents on the left in \(R_a\) are at most \(n(a)\)
by the row order. Applying (13), (4) and (6), and using the
coefficient bounds of Section 4, gives
\[
                   |Y'R_a|\ge x_0 \rho^{n(a)}2^{-2^{5U}N_0}.
\]
On the right in (11) all nonzero terms have \(f_t\ge f_{t(a)}\).
Since the real weights including \(B_0\) are at most \(x_0\), the right hand
side is bounded above by
\[
                   x_0 U\,2^{U^8N_0}\rho^{f_{t(a)}} .
\]
Cancelling \(x_0\) and using \(\rho<2^{-1/2}\) gives
\(f_{t(a)}-n(a)\le 2^{5U+2}N_0\). Since \(N\ge 2^J N_0\) and
\(J=U^{20}\), this is at most \(N/16\), proving (12).

## 6. Rational forms at three places

For each remaining member choose
\[
      E=\max_t(f_t+l_{i(t)}),\qquad X_t=3^E V_t .
\]
Then \(N\le E\le KN\), since \(x_0\rho^N\) is among the
coordinates, and each \(X_t\) is an integer. The presence of
\(x_0\) and the bounds on the other weights give
\[
                              H(X)=3^E x_0 .                           \tag{14}
\]
At infinity and at 3 use the coordinate forms. At 2, for each
\(a\in W\) replace the coordinate form for \(t(a)\) by the linear form
from the **original** row of (10). Its value
at \(X\) is \(3^E Y'z^a\). By the nonsingular pivot minor the new
forms have nonzero determinant \(\Delta\), equal up to sign to that
minor. Divide the row for \(a=0\) by \(\Delta\). This normalizes the
determinant to 1 and changes no other row. After normalization all
rational coefficients have height
\[
                              H_0\le2^{U^8N_0} .
\]
The normalized row at 2 has absolute value at most 1 because
\(|Y'|_2\le 2^{-N}\) and \(|1/\Delta|_2\le2^{U^8N_0}\).

Set \(a_t=\log_2 x_0\) if \(i(t)=0\) and 0 otherwise.
The following table gives upper bounds \(b_{t,v}\) for the base-two
logarithms of all form values in absolute value. A zero value obeys
every displayed bound.

| Place | Rows | Upper bound |
|---|---|---|
| \(\infty\) | all | \(E\log_2 3-f_t\log_2(3/2)+a_t\) |
| \(3\) | all | \((l_{i(t)}+f_t-E)\log_2 3\) |
| \(2\) | unchanged | \(-f_t\) |
| \(2\) | replaced for \(a\ne0\) | \(-N-n(a)\) |
| \(2\) | normalized row for \(a=0\) | \(0\) |

Indeed, \(|B_i|_\infty\le1\) for \(i>0\), and
\(|B_i|_2\le1,\ |B_i|_3\le3^{l_i}\) for every \(i\). Also
(4) and (6) apply at 2. The maximum upper bound at infinity equals
\(\log_2 H(X)\). At 3 it equals zero by the choice of \(E\), and at
2 by the allowance for the first row. Using first the coordinate
bounds everywhere and then the change at 2, we obtain
\[
 \begin{split}
 \sum_{t,v} b_{t,v}
   &= (\log_2 3)\sum_t l_{i(t)}+\sum_t a_t
        -(r'-1)N+\sum_{a\in W}(f_{t(a)}-n(a))\\
   &\le 1.1(1.6\cdot 0.26+0.1)\,r'N-(r'-1)N+r'N/16\\
   &\le -r'N/4.                                                   \tag{15}
 \end{split}
\]
Here \(n(0)=0\), and the two inequalities use (9), (12),
\(\log_2 3<1.6\), and \(r'\ge11\).
The seed contributes \(\sum_t a_t\le 1.1\,r'N/10\) because at most
\(r_{d+L}\le 1.1r'\) basis elements carry the label 0. Giving up one saving of \(N\)
pays for the determinant normalization.

To apply the theorem of Section 1 we need fixed exponents for each
system. Divide these upper bounds by
\(\log_2 H(X)=E\log_2 3+\log_2 x_0\le2KN\). They now lie
in \([-K,1]\) with sum at most \(-1/(8K)\) by (15).
Round each **up** to a multiple of \(1/(64mK)\). The three maxima
stay exactly \(1,0,0\) respectively, and the sum increases by at most
\(3/(64K)\), leaving it at most \(-1/(16K)\). There are at most
\((200mK^2)^{3m}\) rounded systems. With \(\delta=1/(16K)\) the
height (14) exceeds both \(2H_0\) and \(m^{2m/\delta}\), since
\(N\ge 2^J N_0\), \(K,m\le U\) and \(N_0\ge1\).

All hypotheses of Section 1 now hold separately for each system.
The count of proper subspaces obtained from all systems together
is at most \(2^{U^4-1}\) by (3).
Indeed there are at most \(2^{U^2}\) systems and the bound (3) is
at most \(2^{U^3}\) for \(m,K\le U,\ \delta^{-1}=16K\). Within each such subspace the
unscaled vectors of the \(V_t\) satisfy a fixed nontrivial rational
relation. Since the \(V_t\) are independent as functions on the whole
family, the full-list rank of that subfamily is strictly less than \(u\).

## 7. Closing the count

Every subfamily of full-list rank \(u>0\) either has at most ten
members, or is covered by one distinguished member \(N_0\) and at
most \(D_0=2^{U^4}\) subfamilies of smaller rank. These are
the initial part before \(N_0\), the at most \(r'\) exclusions in
Section 4, and the subspaces obtained in Section 6. The same
\(D_0\) works for all subfamilies. Choices of spanning samples and
heights need no separate enumeration. The rank-zero family is empty
since the list includes the positive seed function. Thus, for example, \((D_0+11)^u\)
bounds the family size by induction. Since \(u\le U\), multiplying
by the number of classes in Section 3 gives a total at most
\[
                        2^{U^3}(2^{U^4}+11)^U\le 2^{U^6}.
\]
Now \(M=8A,\ b\le180A,\ L\le81000A^2\). Consequently
\(T+1\le2^{125}A^{12}\) and
\[
       \log_2(U^6)\le 6\cdot182A(125+12\log_2 A)
                     \le 2^{18}A\log_2(A+2).
\]
We started with an arbitrary finite set of bad scales. Thus (1)
bounds the number of all bad scales, including when a different
witnessing seed and description are used at each one.

## 8. Consequences for factors and for descriptions of every prefix

For large \(X\) put \(u=\log_2\log_2 X\) and
\(A_X=\lfloor2^{-22}u/\log_2 u\rfloor\).
The number of \(0\le j\le X\) that are bad for any one of the
integers \(1\le A\le A_X\) is at most
\[
          A_X\,2^{(\log_2 X)^{1/16}}=X^{o(1)}.
\]
Indeed \(\log_2(A+2)\le \log_2u\) and the exponent
\(2^{18}A\log_2(A+2)\) in (1) is at most \(u/16\).

For \(2^j\le k<2^{j+1}\) with \(j\le X\), take \(A=\lceil4g(k)\rceil\).
It suffices to consider large enough \(k\) that \(g(k)\ge1\)
and the ratio defining \(g(k)\) is increasing. Since
\(\log_2\log_2\log_2 k\le \log_2\log_2(X+1)\), for large \(X\)
we have \(g(k)\le 2^{-25}u/\log_2 u\), so \(A\le A_X\).
Put \(N=8A2^j\). We have \(N/10\ge0.4Ak\ge kg(k)\).
Outside the exceptional bands, the first \(N\) symbols for each seed
in (2) already contain more than \(A2^j\ge 2kg(k)\) distinct
length-\(2^j\) factors. Extend them to length \(k\) at the same starts.
They remain different, and they fit in the first
\(N+k\le(8A+1)k\le45kg(k)\) positions. This proves (2).

We give a uniform version of the parsing assertion. Fix
\(0<\eta<1\). For sufficiently large \(n\), write \(X=\log_2 n\).
For every real \(\Delta\) satisfying \(X^\eta\le\Delta\le X\) we have
\[
 \begin{split}
    2\le x_0\le 2^{n/2^\Delta}\quad\Longrightarrow\quad
    &\text{any parsing of the first }n\text{ symbols}\\
    &\text{requires at least }2g(n)\Delta\text{ phrases}.
 \end{split}                                                       \tag{16}
\]
In particular \(\Delta=X/2\) gives the assertion for the seed
range through \(2^{\sqrt n}\).

Indeed, put \(A=\lceil4g(n)\rceil\le A_X\), and again \(M=8A\).
Consider the indices \(j\) divisible by 3 with
\(X-0.8\Delta\le j\le X-0.2\Delta\). There are at least
\(\Delta/6\) of them outside the exceptional set for large \(n\),
since \(X^{o(1)}=o(X^\eta)\). For each such \(j\), \(N=M2^j\)
satisfies
\[
           N\le n,\qquad N/10\ge n/2^\Delta,
\]
using \(\log_2 M=o(X^\eta)\). The intervals \([N/8,N)\) are disjoint.
If at most \(M\) phrases of a parsing of the first \(n\) symbols met
one of these intervals, write the first \(N/8\) symbols literally and
retain those phrases truncated to the interval. Truncating a copy
keeps its distance. This would describe the first \(N\) symbols using
at most \(M\) copies and at most \(N/8+M\le N/4\) literals.
Since the seed is at most \(2^{N/10}\), this contradicts the choice
of \(j\).

Splitting all phrases at the interval endpoints adds at most two
phrases per interval. Hence the original number of phrases is at least
\((M-2)\Delta/6\ge 2g(n)\Delta\), proving (16). This holds for every
sufficiently large \(n\) even though the factor estimate uses
exceptional bands.

### Uniform shifts of the orbit of 8

The seed at position \(t\) of this word is at most \(8(3/2)^t\).
Since \(3^5<2^8\), its base-two logarithm is at most \(3+0.6t\).
The exceptional scales and bands above were counted **once over all
seeds**. Consequently the following conclusions hold for whole
ranges of windows, without taking a union of exceptional sets.

* At each nonexceptional \(j\) in (1) with \(N=M2^j\ge750\), every
  length-\(N\) window beginning at any \(0\le t\le4N/25\) has
  more than \(A2^j\) different length-\(2^j\) factors. Indeed
  \(3+0.6\cdot4N/25\le N/10\).
* For all lengths in (2) beyond a fixed threshold, one can start
  the length-\(\lceil45kg(k)\rceil\) window at any \(0\le t\le kg(k)\).
* For (16), one can start a length-\(n\) window at any
  \(0\le t\le n/2^\Delta\) provided \(n/2^\Delta\ge8\). In particular,
  every length-\(n\) window starting in the first \(\sqrt n\)
  positions needs at least \(g(n)\log_2 n\) phrases. In each case
  a copy in the window must have its source start in that window.

## 9. Finite checks

Run `python3 -B check_scales.py` with assertions enabled and compare
to [scales.log](scales.log). The [script](check_scales.py) checks
the three prefix-weight recursions and the subdivision counts
in Section 2 on 120 generated descriptions, including long overlapping
copies. It checks (4) at 1,280 seed-length pairs and bounds in
(15) with exact fractions. These are tests of the finite identities
and constants. The Subspace Theorem argument and the asymptotic
deductions are paper proofs.
