# Superlinear complexity of the parity word of a single Antihydra orbit

Consider the arithmetic orbit
\[
 x_0=8,\qquad x_{n+1}=\lfloor 3x_n/2\rfloor,\qquad e_n=x_n\bmod2,
\]
continued independently of the machine's balance. Let \(P(k)\) count
the distinct strings of \(k\) consecutive symbols in \(e\). We prove
\[
                     \lim_{k\to\infty}P(k)/k=\infty.                 \tag{1}
\]
In fact, for each constant \(A>0\), more than \(Ak\) different strings
already occur within the first \(\lceil 4(A+1)k\rceil\) symbols for
all sufficiently large \(k\). The same holds for every fixed initial
integer at least 2. In particular the word cannot be automatic in
any integer base. The theorem gives no frequency estimate for either
parity and leaves the balance question open.

There is a close methodological precedent in
[Lyapunov Weaver, Sections 5–8](https://rstation.ai/problems/collatz/papers/173)
for shortcut Collatz dynamics. There the multiplier depends on the
symbol, and the proof uses finite factor graphs, independent coordinates
over a field of monomials and a triangular family of linear forms.
The proof here for a fixed multiplier uses a direct count of copied
positions. That count gives an explicit coefficient in the finite
window bound below and permits several extensions. Section 6 also
gives a short separate proof of the algebraic pair assertion in
[Stephan, Section 5.4](https://arxiv.org/pdf/2609.19007#page=20).
[Su MingKai, Theorem 6.1](https://aixiv.online/pdf/2611.03037#page=14)
already gives the distinct-gap case there using the same three
coordinates. We include arbitrary coprime bases \(p>q\ge2\), repeated
gaps, and nonzero rational multipliers as well.

The argument bounds how much of a long prefix can be produced by a
fixed number of operations copying earlier substrings. It allows the
copied intervals, the gaps, and the periods of overlapping copies all
to vary with the prefix length. The main input is Schlickewei's
Subspace Theorem in its rational, finite-place form. The proof below
is mathematical and separate from the [Lean machine reduction](Antihydra.lean).

## 1. A general statement

Fix relatively prime integers \(p>q\ge2\). Suppose an unbounded
sequence of integers satisfies
\[
                  qx_{j+1}=p x_j+a_j                              \tag{2}
\]
with \(a_j\) in a fixed finite set of integers. Put \(\rho=q/p\).
Form a prefix \(a_0\cdots a_{N-1}\) from left to right, either
appending individual literal symbols or copying a string of length
\(l\) at distance \(d\) back from the current position. If \(i\)
symbols have been produced, \(1\le d\le i\) and the new symbols are
read from positions \(i-d,\ldots,i-d+l-1\), one after another.
This permits overlap. The cost \(D\) counts just the literal symbols.

**Theorem.** For every fixed \(M\), every such description using at
most \(M\) copies satisfies
\[
                   D\ \ge\ (\log_p q-o(1))N.                       \tag{3}
\]
The error tends to zero uniformly over descriptions of the prefix as
\(N\to\infty\), for the fixed orbit and \(M\). In particular there is
no requirement that a copy be a positive fraction of \(N\).

For Antihydra use \(p=3,q=2,a_j=-e_j\), so the lower bound is
approximately \(0.63092975 N\). For integers \(x_0\ge 2\) these
orbits are strictly increasing. Equation (2) also applies to every
positive ceiling orbit \(x_{j+1}=\lceil p x_j/q\rceil\), with
\(0\le a_j<q\).

**Finite window consequence.** Let \(C>1\) be fixed,
\(N=\lceil Ck\rceil\), and let \(P_N(k)\) count different length-\(k\)
factors in the first \(N\) symbols. Then
\[
             P_N(k)\ \ge\ \min\{N-k+1,(\log_p q-o(1))N\}.           \tag{4}
\]
For \(3/2\) the advertised \(C=4(A+1)\) suffices. Letting \(C\)
be arbitrarily large proves (1) for the word in (2).

Indeed, mark all the starts of factors in this window that have
already occurred at an earlier start. If none are marked then
\(P_N(k)=N-k+1\). Otherwise let \(R\) be their count and \(U\) the
union of their length-\(k\) intervals. Its cardinality is at least
\(R+k-1\), since each new interval in increasing order of start adds
at least one position beyond the previous right endpoint.

The union can be covered by at most \(2N/k\) of the marked intervals.
Choose an inclusion-minimal subcover. In increasing order of start,
any two chosen intervals with a third between them must be disjoint.
If they overlapped, the middle interval would lie in their union.
Thus both the odd and even sublists separately consist of disjoint
length-\(k\) intervals. Process the chosen intervals in order,
trimming each one's already produced initial part. Its remaining
suffix can still be copied at the same distance, including with
overlap. Emit the positions outside \(U\) literally. Equation (3)
applies with a fixed integer \(M\ge 2(C+1)\). Thus
\[
   (\log_p q-o(1))N\le D=N-|U|
       \le N-R-k+1=P_N(k),
\]
which proves (4). In particular it is the union of **all** repeated
windows that occupies at most \((1-\log_p q+o(1))N\) positions.

The result is also uniform on translated windows. If a length-\(N\)
window begins at \(t=O(N)\), prepend the first \(t\) symbols literally
to a description of the window. By (3) its own literal cost satisfies
\[
      D\ge (\log_p q)N-(1-\log_p q)t-o(N).
\]
Here a copy within the window must have its source start in the same
window. Thus (4) holds on every such window with the second entry of
the minimum decreased by \((1-\log_p q)t\). At base \(3/2\) this
still gives a positive multiple of \(N\) for all
\(0\le t\le cN\) with any fixed \(c<\log_{3/2}2\).

For completeness, in a base-\(b\) automatic word generated by a
finite automaton with output reading most significant digits first,
allow leading zeros by using a special initial state. Each block of
length \(b^h\) starting at a multiple of \(b^h\) is determined by the
state after the common leading digits. A factor of length
\(b^{h-1}<k\le b^h\) is determined by two such states and an offset
less than \(b^h\le bk\). Thus a fixed automaton implies \(P(k)=O(k)\).

## 2. Weights of literal intervals

For a finite word \(u=u_0\cdots u_{l-1}\) put
\[
       B(u)=\sum_{j<l}\frac{u_j}{p}\rho^j,\qquad
       B(uv)=B(u)+\rho^{|u|}B(v).
\]
Then \(p^lB(u)\) is integral and \(|B(u)|\le \max_j|a_j|/(p-q)\)
for words on our alphabet. For the actual prefix \(w_N\), (2) gives
\[
               Y_N=x_0+B(w_N)=\rho^N x_N .                         \tag{5}
\]
Over the reals \(Y_N\) converges to a nonzero number. Indeed, if the
limit were zero, the infinite tail beginning at \(N\) would give
\(|x_N|\le\max_j |a_j|/(p-q)\) for all \(N\). At each prime \(v\)
dividing \(q\), on the other hand,
\[
                       |Y_N|_v\le |q|_v^N,                        \tag{6}
\]
with the normalization \(|v|_v=1/v\).

A description with at most \(M\) copies splits the literal runs into
a bounded number of disjoint intervals \(u_1,\ldots,u_r\), of total
length \(D\), with the following property. The whole word is an
expression in these intervals using concatenation and positive
integer powers of words. Its expression tree has size bounded in
terms of \(M\) alone, with a power counted as one node regardless
of exponent.

Here is an explicit justification of the boundedness. Merge each
maximal literal run into one leaf, so there are at most \(M+1\) runs.
A substring of a concatenation is a concatenation of at most two
substrings of the children. A substring of a power consists of at
most a terminal part of one copy, a power of the child, and an
initial part of one copy. If it lies within one copy, just take a
substring of the child. Recursing to leaves therefore bounds the size
of a substring expression by a function of the previous tree size.
A copy at distance \(d\) consists of a power of the preceding
length-\(d\) suffix followed by an initial part of that suffix. Empty
parts are omitted. Iterating at most \(M\) times gives a bounded
expression with leaves that are intervals in literal runs. Subdivide
each original literal run at every endpoint so obtained. Replacing
each leaf by its concatenation of subintervals still has bounded cost
in tree size, and each distinct subinterval is charged only once.

In addition to concatenation we have
\[
               B(u^h)=\frac{1-\rho^{h|u|}}{1-\rho^{|u|}} B(u)
               \quad (|u|>0).
\]
Consequently \(Y_N\) is a linear combination of
\(1,B(u_1),\ldots,B(u_r)\) with coefficients that are fixed rational
functions of a bounded number of powers \(\rho^{m_j(N)}\),
\(0\le m_j(N)\le N\). More precisely, the tree shapes and the orders
of their leaf labels come from a finite list, and one can pass to a
subsequence on which all these formulas are fixed. The powers here
include lengths of subexpressions and of repeated pieces. This is why
very long overlapping copies cause no extra charge for literal length.

## 3. Independent coordinates along a subsequence

Suppose for a contradiction that for some \(M\) and \(\delta>0\)
there are descriptions along an infinite sequence of increasing \(N\)
with
\[
                         D\log p\le(1-\delta)N\log q.              \tag{7}
\]
Use the fixed formulas above. Add \(N\) itself to the list of
exponent sequences \(m_j\). Pass to a subsequence on which every
integer linear combination of the \(m_j\) is either eventually constant
or tends to \(+\infty\) or \(-\infty\). This is possible by successive
extraction and diagonalization since the list of combinations is
countable. Also arrange that each polynomial over the rationals in
all the \(\rho^{m_j}\) and \(B(u_i)\) is eventually zero or eventually
nonzero. These countably many extractions can be interleaved.

Identify sequences agreeing eventually. The ring generated over
\(\mathbb Q\) by those powers and weights is a domain, by the last
extraction. Every element of its fraction field can be evaluated
on a tail of the subsequence. A fixed nonzero element is nonzero
there, and any fixed field identity holds there. All subsequent
choices of formulas, dimensions and coordinates are fixed before
applying a Diophantine theorem.

The integer span of the sequences \(m_j\), modulo eventual constants,
is finitely generated and torsion-free, hence free abelian. Choose
representatives \(n_1,\ldots,n_b\) of a basis in that span. We have
\(b\ge1\) because the list includes \(N\), and \(n_j=O(N)\).
For \(a\in\mathbb Z^b\) write
\[
       n(a)=\sum_j a_j n_j,\qquad z^a=\rho^{n(a)},\qquad
       z_j=\rho^{n_j}.
\]
Every original power is a fixed rational multiple of a Laurent
monomial \(z^a\). Order \(\mathbb Z^b\) by \(a<c\) if
\(n(c)-n(a)\to+\infty\). This is a translation-invariant total
order, including when differences grow much more slowly than \(N\).

Every nonzero Laurent polynomial \(P(z)\) over \(\mathbb Q\) has a
unique least exponent \(a\) in this order. At the real place and at
each prime dividing \(q\),
\[
                        |P(z)|_v\asymp |z^a|_v .                   \tag{8}
\]
Indeed, after division by \(z^a\) each higher term tends to zero at
these places, leaving the nonzero rational leading coefficient.
In particular \(z_1,\ldots,z_b\) are algebraically independent in the
field of sequences just constructed.

From \(1,B(u_1),\ldots,B(u_r)\) select a basis \(B_1,\ldots,B_h\)
of their span over \(\mathbb Q(z_1,\ldots,z_b)\), starting with
\(B_1=1\). Denote the
corresponding literal lengths by \(l_i\), assigning 0 to the
constant 1. We have
\[
            |B_i|_\infty=O(1),\qquad p^{l_i}B_i\in\mathbb Z,
            \qquad \sum_i l_i\le D.                               \tag{9}
\]
After expressing (5) in the basis and clearing denominators there
are fixed rational Laurent polynomials with
\[
                   Q(z)Y_N=\sum_i P_i(z)B_i,\qquad Q\ne0.          \tag{10}
\]
Some \(P_i\ne0\) by (5). Let \(a_0\) be the least exponent of \(Q\),
and \(a_*\) the least among the supports of all \(P_i\). Choose
\(i_*\) with nonzero coefficient at \(a_*\). Crucially,
\[
                               a_*\le a_0.                         \tag{11}
\]
If \(a_*>a_0\), (8) and (9) would make the right hand side of (10)
divided by \(Q\) tend to zero in the reals, contradicting the
nonzero real limit in (5). Thus (6) and (8) give, at every prime
dividing \(q\),
\[
                |Q(z)Y_N|_v \ll |z^{a_*}|_v\,|q|_v^N.             \tag{12}
\]
The same least exponent works at all these primes. Dependencies
between literal weights have already been removed in choosing the
basis, without assuming any independence of the original weights.

## 4. Many independent translates of one small form

We use [Schlickewei's Subspace Theorem, in the form of Bilu,
Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4). For a fixed
finite set of places \(S\) containing infinity, take at each place
\(m\) fixed independent linear forms with algebraic coefficients in \(m\) variables.
For fixed \(\epsilon>0\) all nonzero integer vectors \(X\) satisfying
\[
                 \prod_{v\in S}\prod_j |L_{j,v}(X)|_v
                   \le \|X\|_\infty^{-\epsilon}                    \tag{13}
\]
belong to finitely many proper rational linear subspaces. Here
\(\|X\|_\infty\) is the maximum coordinate magnitude. Only the
rational-coefficient case is needed through Section 4.

Let \(T\) be the union of the supports of all \(P_i\) in (10).
For a large fixed positive integer \(s\), take
\[
 \begin{split}
   \Omega &= [-s,s]^b\cap\mathbb Z^b,\\
   \Omega' &= \{c\in\Omega\mid c+a-a_*\in\Omega
                                      \text{ for all }a\in T\}.
 \end{split}
\]
Because the finite set of shifts is fixed, the ratio
\(|\Omega'|/|\Omega|\) tends to 1 as \(s\to\infty\). Indeed,
removing a border of fixed thickness from the box suffices. Fix \(s\)
so this ratio is greater than \(1-\delta/2\). Use \(m=h|\Omega|\)
coordinates
\[
                           X_{i,c}=B_i z^c
                  \qquad(1\le i\le h,\ c\in\Omega).               \tag{14}
\]
They are rational numbers at each \(N\). They are linearly
independent over \(\mathbb Q\) as sequences, since grouping a
rational relation by \(i\) would first give a relation over
\(\mathbb Q(z)\) on the \(B_i\), then Laurent polynomial relations
on the \(z_j\). The choices in Section 3 ensure that **no** nonzero
rational linear form vanishes at these vectors for infinitely many
\(N\) on this subsequence.

Take \(S\) to consist of infinity and all primes dividing \(pq\).
At infinity and at primes dividing \(p\) use the coordinate forms.
At every prime dividing \(q\) start with these forms and, for each
\(c\in\Omega'\), replace the row for \((i_*,c)\) by
\[
                 \sum_{i,a} [z^a]P_i \ X_{i,c+a-a_*}.             \tag{15}
\]
All the variable indices here are in the box. These forms are fixed
over \(\mathbb Q\). Their matrix is nonsingular. Indeed, eliminating
the columns corresponding to unchanged rows leaves the square matrix
on the replaced rows and columns. Its diagonal is the fixed nonzero
coefficient \([z^{a_*}]P_{i_*}\), and any other term has a column
index strictly greater than \(c\) in the order of Section 3. Thus it
is triangular. In particular we obtain almost one small form per
lattice point even if the original support \(T\) is large.

At (14), the value in (15) is \(z^{c-a_*}Q(z)Y_N\).
At a prime dividing \(q\) its absolute value is at most a fixed
constant times \(|z^c|_v |q|_v^N\) by (12). All unchanged rows at
these primes have absolute value at most \(|z^c|_v\) by (9).
At primes dividing \(p\) use \(|B_i|_v\le |p|_v^{-l_i}\) and
at infinity use the constant bound in (9). As \(z^c\) is a rational
power product of \(p\) and \(q\), its absolute values over \(S\)
multiply to 1. Consequently
\[
 \begin{split}
 \prod_{v\in S}\prod_j |L_{j,v}(X)|_v
   &\ll p^{|\Omega|\sum_i l_i} q^{-N|\Omega'|} \\
   &\le p^{D|\Omega|} q^{-N|\Omega'|}
      \le q^{-\delta N|\Omega|/2}.                               \tag{16}
 \end{split}
\]
The last inequality uses (7). The implicit constant depends on
the fixed choices above and is independent of \(N\).

To use the integer version (13), scale every coordinate by the same
\((pq)^{c_0 N}\), for a sufficiently large fixed integer \(c_0\).
This clears all denominators by (9), (14) and \(n(c)=O(N)\) on the
fixed box. It leaves the product in (16) unchanged and gives a
nonzero integer vector of maximum magnitude at most \(\exp(c_1 N)\)
for a fixed \(c_1>0\). Therefore (13) holds for some fixed positive
\(\epsilon\) and all sufficiently large \(N\) in the subsequence.
One proper rational subspace then contains infinitely many of the
scaled vectors, hence also the corresponding original vectors.
This contradicts the independence following (14) and proves (3).

## 5. Further consequences

### Copies per scale

In any parsing of the first \(N\) symbols into copies and single
literal symbols, the total number of phrases divided by \(\log N\)
tends to infinity, uniformly over such parsings. In particular this
holds for greedy Lempel–Ziv parsing in the version allowing overlap.

To see this, fix an integer \(B>p\), so \(1/B<\log_p q\).
The number of phrases meeting the positions
\([B^{j-1},B^j)\) tends to infinity as \(j\to\infty\), uniformly
over parsings through at least position \(B^j-1\). Otherwise take
a bounded number of such phrases, truncate them to this interval and
write all preceding positions literally. A truncated copy retains
its distance, so this describes a prefix of length \(B^j\) with a
bounded number of copies and at most \(B^{j-1}+O(1)\) literals,
contradicting (3). Splitting at all these cuts through position \(N\)
adds only \(O(\log N)\) phrases. Summation gives the claim.

### Substitutions of exponential growth

Let \(\sigma\) be a morphism on a finite alphabet \(\mathcal A\)
such that \(\sigma(a)\) starts with the letter \(a\), and let \(\tau\)
be another fixed morphism. A morphism acts on a word by replacing each
letter by its prescribed string and concatenating. Suppose the prefixes
\(\tau(\sigma^n(a))\) with lengths \(L_n\) generate the word of
(2). Then \(\limsup L_n^{1/n}\le1\). This includes nonuniform
substitutions even if the final morphism erases some letters.

Indeed, choose \(m\) such that every letter reachable from \(a\)
occurs in \(\sigma^m(a)\), possible by nesting. Thus
\(|\tau(\sigma^n(b))|\le L_{n+m}\) for each reachable \(b\).
For a fixed \(d>0\), the prefix of length \(L_{n+m+d}\) is a
concatenation of the words \(\tau(\sigma^n(b))\) in the order given
by \(\sigma^{m+d}(a)\). The number of pieces is bounded independently
of \(n\). Write each different piece once and copy later occurrences.
By (3),
\[
       |\mathcal A| L_{n+m}\ge(\log_p q-o(1))L_{n+m+d}.
\]
Thus for every fixed \(d\), eventually
\(L_{t+d}\le (2|\mathcal A|/\log_p q)L_t\). Iterating and then sending
\(d\) to infinity gives the asserted growth restriction. This argument
alone leaves substitutions of subexponential growth open.

### A rank bound

Fix \(t\ge1\). Split the prefix of length \(N=tk\) into \(t\)
consecutive length-\(k\) pieces. Regard these as rows with rational
entries, and let \(r_k\) be their rank modulo the line of constant
rows. Then
\[
                   r_k\ \ge\ t\log_p q-o(1).                       \tag{17}
\]
In particular for Antihydra, for each fixed \(t\) all sufficiently
long such arrays have rank modulo constants at least
\(\lceil t\log_3 2\rceil\). The latter ratio is irrational by unique
factorization.

To prove this, take a subsequence of any proposed counterexamples on
which the set of distinct columns in the array is fixed. There are
only finitely many possible columns because \(t\) and the alphabet
are fixed. The linear relations on the rows and the constant row are
then fixed, as they can be checked on those columns alone. Select
\(r_k\) of the rows spanning the rows modulo constants. The weight
of the all-ones row is \((1-\rho^k)/(p-q)\). Thus \(Y_N\) is a
linear combination of 1 and the weights of the selected rows over
\(\mathbb Q(\rho^k)\) in the sense of the fixed formulas of Section 2.
The argument of Sections 3–4 applies with \(D=r_k k\) and gives (17).

The same argument works for a fixed number of pieces of different
lengths whenever their weights are fixed rational-function linear
combinations of 1 and selected interval weights, with a bounded list
of powers of \(\rho\) as in Section 2. The bound concerns the sum of
the lengths charged to the selected weights. It uses no independence
assumption on the chosen intervals.

### The case of an algebraic real limit

Write \(K=\lim_N Y_N\ne0\). If \(K\) is algebraic, all the preceding
lower bounds on charged length improve from
\((\log_p q-o(1))N\) to \((1-o(1))N\). In particular (17) gives full
rank modulo constants for every fixed \(t\) and all sufficiently
large \(k\). Moreover **all** the length-\(k\) factors in the first
\(\lceil Ck\rceil\) positions are distinct for all sufficiently large
\(k\), for every fixed \(C>1\). A single repeated factor would
already save \(k\) literal positions.

Here are the changes to the proof. Assume for contradiction that
\(D\le(1-\delta)N\). Also use
\[
    Q(z)(Y_N-K)=(P_1(z)-KQ(z))B_1+\sum_{i>1}P_i(z)B_i .
\]
Among the supports on the right there is an exponent \(a_\infty\)
least in the same order, and \(a_\infty\le a_0\). For irrational
\(K\), the coefficient of \(z^{a_0}\) in \(P_1-KQ\) is nonzero since
the original polynomial coefficients are rational. For rational
\(K\), fix any prime dividing \(q\). At this place \(Y_N-K\to -K\ne0\)
by (6), and (8) and integrality of the \(B_i\) there give the claim
exactly as in (11).

Take the box large enough for both systems of shifts. More explicitly,
require the conditions defining \(\Omega'\) in Section 4 also for the
new supports and pivot \(a_\infty\), still retaining
\(|\Omega'|/|\Omega|>1-\delta/2\). At infinity replace the corresponding
rows as in (15) using the new polynomials and pivot. This replaces
the previous coordinate forms there. The matrix is triangular after
the same elimination, with fixed algebraic entries. The real tail of
the series in (5) is \(O(\rho^N)\). Thus each new row at infinity
has magnitude at most a constant times \(|z^c|_\infty\rho^N\).
All other places retain their forms from Section 4. The upper bound
in (16) becomes
\[
     \ll p^{D|\Omega|}q^{-N|\Omega'|}\rho^{N|\Omega'|}
       =p^{D|\Omega|-N|\Omega'|}
       \le p^{-\delta N|\Omega|/2}.
\]
The vectors are still rational. After scaling to integers (13) again
places them in finitely many proper rational subspaces, impossible.

## 6. A direct pair estimate for algebraic multipliers

The pair assertion used conditionally in
[Stephan, Theorem 5.15](https://arxiv.org/pdf/2609.19007#page=20)
has a short proof on its own. Write \(\lambda=p/q\).
For every fixed nonzero real algebraic \(\xi\) and \(0<\theta<1\)
there are only finitely many pairs \(0\le a<b\) such that
\[
          \|\xi(\lambda^b-\lambda^a)\|_{\mathbb R/\mathbb Z}
                          \le \theta^b .                           \tag{18}
\]
The double bars give distance to the nearest integer. In this
argument \(\xi\) occurs only as a coefficient of a real linear form.
All the variables remain rational.

Suppose there were infinitely many pairs and choose nearest integers
\(y\). First pass to a subsequence with \(b-a\to\infty\), if possible.
Use \((\lambda^b,\lambda^a,y)\) with coordinate forms at all primes
dividing \(pq\). At infinity use the first two coordinates and
\(\xi(X_1-X_2)-X_3\). The product of the absolute values is at most
\(\theta^b\) because the powers of \(\lambda\) are units outside
\(S\) and \(y\) is integral. Scaling by \(q^b\) leaves the product
unchanged and gives integers of size \(O(p^b)\). By (13) an infinite
subsequence satisfies one fixed nontrivial rational relation.
The coefficient of \(y\) cannot be zero since the gaps are unbounded.
Thus \(y=A\lambda^b+B\lambda^a\) for fixed rational \(A,B\).
Dividing the approximation by \(\lambda^b\) and passing to the limit
gives \(A=\xi\). Substitution gives \(|B+\xi|\lambda^a\le\theta^b\),
so \(B=-\xi\). This forces rational \(\xi\) and exact equality.

The remaining case has an infinite subsequence with \(b-a=g>0\)
fixed. Use \((\lambda^b,y)\), with coordinate forms at the finite
places and \(X_1,\xi(1-\lambda^{-g})X_1-X_2\) at infinity. The same
calculation gives \(y=A\lambda^b\) with \(A\) rational. Taking the
limit gives \(A=\xi(1-\lambda^{-g})\), again forcing rational \(\xi\)
and exact equality.

Both cases are impossible. The fraction
\(\lambda^b-\lambda^a=p^a(p^{b-a}-q^{b-a})/q^b\) has numerator
coprime to \(q\), so a fixed nonzero rational multiplier cannot make
it integral for unbounded \(b\). This proves (18). Applied to
\(\xi=K\), repeated words of length \(k\) at \(a,b\) give
\[
              |K(\lambda^b-\lambda^a)-(x_b-x_a)|=O(\rho^k)
\]
by cancellation of their first \(k\) equal terms in the two
infinite tails. Hence (18) also rules out repeats with \(k\)
proportional to \(b\) when \(K\) is algebraic.

## 7. Context and limits

For \(p/q=3/2\), writing \(x=y+1\) gives
\(\lfloor 3x/2\rfloor=\lceil 3y/2\rceil+1\). The floor parity word is
therefore the bitwise complement of the corresponding ceiling word.
For initial \(y=1\) the latter is the minimal word of rational base
\(3/2\). [Ralf Stephan, Theorem C](https://arxiv.org/pdf/2609.19007#page=4)
obtains an alternative between unbounded complexity ratio and
irrationality of the real limit of the normalized ceiling orbit.
Our proof of (1) uses only nonvanishing of that limit. It says
nothing about its irrationality. A different problem involves the
[nearest integers to the powers of \(3/2\)](https://arxiv.org/abs/2607.11648).
Those too satisfy (2) with bounded errors, but they are not the
Antihydra orbit.

The distinction between one copy and many matters. If two equal
length-\(k\) factors start at \(i<j\), the recurrence for the parity
word already gives \(2^k\mid x_j-x_i\). The elementary bound
\(x_j\le x_0(3/2)^j\) then implies
\(k\le j\log_2(3/2)+\log_2 x_0\), which is at least as strong as
(3) with one copy. Inequality (3) charges **all** of a fixed number
of copies against the same collection of literal intervals. This
allows (4) to have an arbitrarily large coefficient.

The threshold in (3) is ineffective in this proof. In particular the
box dimension and the set of rational forms arise after subsequence
selection. There is no assertion uniform in a growing number of
copies. Superlinear complexity allows large biases in symbol counts,
so it cannot by itself certify a nonnegative balance at all times.

## 8. Finite checks

Run the [small Python checker](check_blocks.py) with
"python3 -B check_blocks.py" from this directory. The
[transcript](blocks.log) includes all 18,434 pairs of a binary word
of length 1 through 10 and a legal window length, 2,010 exact rational
weight checks with several ratios, and rank checks over the field of
101 elements. Among the first 16,384 bits at seed 8 all 16,353
length-32 windows were different. Such finite checks exercise the
combinatorial statements and the identities. They establish no
asymptotic theorem and do not locate the ineffective threshold.
