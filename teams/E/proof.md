# A local complexity bound for Antihydra

## 1. The seed and the bound

Continue the arithmetic orbit even if the machine stops. Set
\[
 x_0=8,\quad e_i=x_i\bmod 2,\quad 2x_{i+1}=3x_i-e_i,\quad
 W_L=e_0\cdots e_{L-1},\quad q=2/3,\quad
 b=\log_2 3,\quad c=1/b=\log_3 2.
\]
For a finite word \(w\) on integer digits put \(G(w)=\sum_{0\le i<|w|} w_i q^i/3\).
Thus \(G(uv)=G(u)+q^{|u|}G(v)\). Telescoping gives
\[
 8-G(W_L)=q^L x_L,\qquad
 7< 8-G(W_L)\le 8,\qquad |8-G(W_L)|_2\le 2^{-L}. \tag{1}
\]
The strict real inequality follows from \(0\le G(W_L)\le 1-q^L\).
The subscript 2 denotes the absolute value with \(|2|_2=1/2\).
Every finite binary word \(u\) has \(3^{|u|}G(u)\) integral.

A **backward copy** in \(W_L\) specifies an interval \([a,a+h)\subseteq[0,L)\)
and an integer \(1\le d\le a\) such that \(e_i=e_{i-d}\) there.
The source can overlap the target. In the signed version one may instead
require \(e_i=1-e_{i-d}\) throughout that interval. Also allow intervals
on which the bit is specified to be constant. Count covered target
positions once, regardless of overlap.

**Theorem 1.** For every fixed integer \(k\ge 0\), uniformly over all
collections of at most \(k\) such intervals in \(W_L\),
\[
 L-\left|\bigcup\text{targets}\right|\ \ge\ (c-o(1))L
 \qquad(L\to\infty). \tag{2}
\]
In particular the asymptotic upper bound on covered fraction is
\(1-c=0.3690702464\ldots\). More precisely, for every \(\epsilon>0\)
there are just finitely many lengths at which a collection covers more
than \((1-c+\epsilon)L\). A fixed number of individual bit exceptions
can be allowed by splitting intervals.

For \(1\le n\le L\), let \(p_L(n)\) count distinct length-\(n\) factors in
\(W_L\) starting at \(0,\ldots,L-n\). Define \(p_L^\pm(n)\) by identifying
a factor with its bitwise complement.

**Theorem 2.** For each fixed \(\delta>0\) and every \(\epsilon>0\),
for all sufficiently large \(L\), simultaneously for all
\(\delta L\le n\le L\),
\[
 p_L(n)\ \ge\ p_L^\pm(n)\
 \ge\ \min\{L-n+1,(c-\epsilon)L\}. \tag{3}
\]
Consequently the full one-sided word has
\(p^\pm(n)/n\to\infty\), and therefore \(p(n)/n\to\infty\).
This excludes even a bounded complexity ratio along any infinite
subsequence of orders. In particular no description whose output
language has only \(O(n)\) length-\(n\) words at such orders can
generate this orbit, including after deleting any finite prefix.
The conclusion concerns the continued word. It does not assume
the machine runs forever or imply it.

This is a single-orbit argument. Its arithmetic input is (1), so it
also applies to any fixed integer seed at least 2, with constants
changed. For \(z_i=x_i-1\) one has \(z_{i+1}=\lceil3z_i/2\rceil\)
and complemented parities. Thus the same result holds for the
ceiling orbit of every positive integer, including 1 and 7.

## 2. A bound for shifted rational sums

The use of many translates of one 2-adic form is motivated by
[the shifted forms in §8 of rStation Collatz paper 173](https://rstation.ai/problems/collatz/papers/173/v1).
Here every shift is a power of the **same** rational number. Ordinary
growth and 2-adic decay put them in the same order. This permits a
direct pivot argument, charging each distinct rational digit block once,
without passing to a basis over a field of slope expressions or analyzing
a Rauzy graph.

**Lemma 3.** Fix an integer \(B\ge2\). For each admissible length \(L\)
suppose there are \(1\le d,m\le B\), rationals \(y_i\), integers
\(\ell_i\ge0\), integers \(0\le a_j\le BL\), and integers \(|u_j|\le B\)
with labels \(1\le i(j)\le d\), such that
\[
 |y_i|\le B,\qquad 3^{\ell_i} y_i\in\mathbb Z,\qquad
 R=\sum_{j=1}^m u_j q^{a_j} y_{i(j)},\qquad
 |R|\ge B^{-1},\quad |R|_2\le 2^{-L}.
 \tag{4}
\]
Then \(b\sum_i\ell_i\ge (1-o(1))L\) uniformly over those choices.
The same proof allows a fixed positive constant times \(2^{-L}\)
in the last condition.

**Proof.** Suppose along an unbounded sequence of lengths we have
\(b\sum_i\ell_i\le(1-\eta)L\), \(0<\eta<1\).
Pass to an increasing subsequence on which \(d,m,u_j,i(j)\) are
fixed. All vector spaces below are over \(\mathbb Q\).

Choose a positive integer \(M\) so large that
\((1+\eta/4)^M>(M+1)^m\). For \(h=0,\ldots,M\) form all shifts
\[
 s=\nu_1 a_1+\cdots+\nu_m a_m,\quad
 \nu_j\ge0,\quad \sum_j\nu_j\le h.
\]
They are sequences indexed by \(L\). Thin the subsequence finitely many
times so that every pairwise difference in the largest list is either
constant, tends to \(+\infty\), or tends to \(-\infty\). This is possible
because the differences are integers. Regard two shifts as equivalent
when their difference is constant. Choose nested lists \(E_h\) with
one representative of each class appearing up to \(h\), including 0.
New shifts can use any representative in their class, since a constant
difference multiplies \(q^s\) by a fixed rational.
From \(|E_0|=1,\ |E_M|\le(M+1)^m\) there is \(h<M\) with
\[
 |E_{h+1}|\le(1+\eta/4)|E_h|. \tag{5}
\]

Form a vector with coordinates \(q^t y_i\) for \(t\in E_{h+1}\) and all \(i\).
On a further infinite subsequence arrange that the rational span of
the vectors has least possible dimension \(r\) among infinite
subsequences. Discard any points outside this selected subsequence.
Every infinite subsequence of it spans that same space \(V\).
Choose \(r\) original coordinate functions restricting to a basis of
\(V^*\). Denote their values by
\(z_l=q^{t_l}y_{i_l}\). The values \(\mathbf z\) are the vectors expressed
in these coordinates. Any fixed proper rational subspace of
\(\mathbb Q^r\) contains only finitely many of them.

For each \(s\in E_h\) the function with values \(q^s R\) is a fixed
rational row \(F_s\) in the \(z_l\), since every \(s+a_j\) is represented
in \(E_{h+1}\). Order these rows by **decreasing** exponent \(s\), which
is eventually unambiguous. They are independent on \(V\). In any
nonzero fixed combination, divide its value by \(R q^{s_0}\), where
\(s_0\) is the smallest participating exponent. All other terms tend to
zero and the coefficient at \(s_0\) is nonzero.

We need distinct pivot columns \(l(s)\) with
\[
 t_{l(s)}\le s+O(1). \tag{6}
\]
Eliminate the previously selected columns from \(F_s\) using earlier
rows. The resulting row is \(F_s\) plus a fixed linear combination of
rows of strictly larger exponents. Its absolute value is at least
\(q^s/(2B)\) eventually. Each column value has magnitude at most
\(B q^{t_l}\). If all nonzero entries of the resulting row were in
columns with \(t_l-s\to+\infty\), the absolute value would be
\(o(q^s)\). Thus a nonzero entry satisfies (6), by the trichotomy of
differences. Its column has not been used. This proves the claim
inductively and makes the minor on the selected columns invertible.
Use the **original** \(F_s\) at the prime 2. Elimination was only
needed to justify the minor.

Use coordinate forms at \(\infty,3\), and at 2 replace each selected
coordinate form with \(F_s\), leaving all other coordinate forms.
These are fixed independent systems at each place. For an unchanged
column the product of the three norms is at most
\[
 Bq^{t_l}\,3^{t_l+\ell_{i_l}}\,2^{-t_l}=B3^{\ell_{i_l}} .
\]
For a selected column the last factor is at most \(2^{-s-L}\),
so its bound gains \(2^{-L+O(1)}\) by (6). The product over the whole
system is therefore bounded by
\[
 2^{O(1)+b|E_{h+1}|\sum_i\ell_i-L|E_h|}
 \le 2^{O(1)-3\eta L |E_h|/4}. \tag{7}
\]
Each coordinate type \(i\) costs at most \(|E_{h+1}|\) times, regardless
of the number of terms carrying that label in (4).

Clear all denominators by the same \(3^D\), where
\(D=\max_l(t_l+\ell_{i_l})=O(L)\). This preserves the product as
\(|3^D|_\infty|3^D|_2|3^D|_3=1\). The resulting nonzero integer vector has
sup norm at most \(2^{C L}\) with fixed \(C>0\).
For \(r\ge2\), the rational-coefficient
[Schlickewei Subspace Theorem, Varjú, Theorem 7](https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf#page=6)
now places these vectors in finitely many proper rational subspaces.
Indeed (7) is at most the sup norm to the power \(-\eta/(2C)\) for
large \(L\). One subspace contains infinitely many, contradicting
minimality. For \(r=1\) the product for a nonzero integer, multiplied
by the fixed nonzero form coefficients at the three places, is bounded
below by a positive constant. The integer contributes at least 1.
This again contradicts (7). This proves Lemma 3. \(\square\)

## 3. Eliminating copies

Split the prefix at all target endpoints, resolving any overlap by
choosing one rule valid on each elementary target piece. This gives
\(r\le 2k+1\) consecutive phrases, classified as free, constant, or
a signed backward copy with distance \(d\). Let \(U\) be the total
length of the free phrases. A subinterval of a copy inherits its
distance and sign. In particular, if it starts at \(a\), then \(a-d\ge0\).

Consider the value \(G\) of any requested subword of the prefix.
If it crosses a phrase boundary, split there, using the concatenation
identity. Within a free phrase, record the requested source interval.
A constant phrase contributes either 0 or \(1-q^h\) for length \(h\).
For a copy phrase starting at \(a\), put \(V=W_L[a-d:a)\).
The whole phrase is a prefix of
\[
 (VV)^\infty\quad\hbox{or}\quad(\overline V V)^\infty ,
\]
respectively. This follows by induction across the target, including
self-overlap. A fragment of the repetition splits into at most two
partial periods and a middle stretch of \(j\) full periods, allowing
empty parts. A full period \(P\) repeated \(j\) times contributes
\[
 G(P)\frac{1-q^{2dj}}{1-q^{2d}} .
\]
Each partial period uses at most two subintervals of \(V\). A complemented
subword of length \(h\) is evaluated as \(1-q^h-G(\text{subword})\).
All new nonconstant requests are strictly before the current phrase.
Thus the recursion terminates with bounded size depending only on \(r\).
The number of whole periods does not affect this bound.

All free subword requests can now be split at all their endpoints
within their respective free phrases. This gives disjoint atoms \(A_i\)
of total length at most \(U\). Use one variable \(y_i=G(A_i)\),
\(\ell_i=|A_i|\) per atom and one extra variable \(1\) with cost 0.
The same atom is used wherever requested. Multiply (1) by
\[
 D=\prod_{\text{copy phrases}}(1-q^{2d}).
\]
Every branch in the expansion visits a phrase at most once, so this
clears all geometric denominators, even for coincident distances.
Each factor has 2-adic norm 1 and real value at least \(5/9\).
Consequently
\[
 R=D(8-G(W_L)),\qquad |R|\ge 7(5/9)^r,\quad |R|_2\le 2^{-L}.
\]
After expanding, \(R\) is a sum as in (4). All exponents are nonnegative
and \(O_r(L)\), since shifts are added along bounded-depth paths.
All coefficients and the term count are bounded in terms of \(r\)
alone. Lemma 3 gives \(bU\ge (1-o(1))L\), proving Theorem 1.

**Examples of the scope.** A prefix assembled by concatenating a bounded
number of pieces from a dictionary, with repeats, complements and
overlaps allowed in the backward-copy sense, needs total distinct
literal length at least \((c-o(1))L\). A bounded number of constant
runs can occupy at most \((1-c+o(1))L\) positions in aggregate.
For a fixed number of disjoint periodic stretches, each with a
possibly different period, all positions past its initial period
can be covered. These are simultaneous restrictions across separated
stretches.

## 4. From copies to factor counts

Mark the starts \(j\in[0,L-n]\) of all length-\(n\) words with a previous
occurrence up to complementation. There are
\(d=L-n+1-p_L^\pm(n)\) marks. At every mark the target \([j,j+n)\)
has a signed backward copy. If \(d=0\) the first alternative in (3)
holds. Otherwise the union of these intervals has size at least
\(n+d-1=L-p_L^\pm(n)\), because each successive distinct start adds
at least one cell.

Partition the possible starts into half-open bins of \(n\) consecutive
integers. In each nonempty bin keep its first and last marks, counting
a singleton once. The chosen intervals cover the same union since the
extreme starts differ by less than \(n\). This takes at most
\(2\lceil L/n\rceil\le2\lceil1/\delta\rceil\) copies. Apply (2) to
obtain \(p_L^\pm(n)\ge(c-\epsilon)L\) eventually, proving (3).

For the infinite-word claim take \(L=Kn\), with an arbitrary fixed
integer \(K\ge3\), and use \(\epsilon=c/2\). Then
\(p^\pm(n)\ge p_{Kn}^\pm(n)\ge cKn/2\) for all sufficiently large \(n\)
depending on \(K\). Letting \(K\) be arbitrarily large proves the
limit. Removing \(j\) initial bits loses at most \(j\) factors at
each order. \(\square\)

## 5. A modular consequence for the states

For nonnegative integers \(u,v\), equality of the first \(n\) parity
bits is equivalent to \(u\equiv v\pmod {2^n}\). Indeed equal initial
parities give \(H(u)-H(v)=3(u-v)/2\), and induction handles the
remaining \(n-1\) bits. Complementation corresponds to the involution
\(u\mapsto 1-u\) modulo \(2^n\), since on all integers
\(H(1-u)=1-H(u)\). This also follows by adding the two recurrences
when parities are opposite. Thus (3) bounds the number of distinct
classes of \(x_0,\ldots,x_{L-n}\) modulo \(2^n\), even after identifying
\(u\) and \(1-u\). The projected orbit visits superlinearly many such
classes as the precision \(n\) grows. This counts visited classes,
without a claim of uniform frequencies.

The forced start \(e_0e_1e_2e_3=0001\) is consistent with all arguments.
No part of this proof uses a statistical assertion about prefixes.
