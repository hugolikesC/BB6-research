# Mandatory words in fixed-width bands of the counter

Use the continued orbit \(x_0=8,\ 2x_{t+1}=3x_t-e_t\) with
\(e_t=x_t\bmod2\). This section concerns the ordinary base-\(B\)
digits of the **state** \(x_t\), with \(B\ge2\) an integer. The low
bit by itself is the parity test. Words in higher digits need not
be words of successive parities.

Number digits from 0 at the units end, with leading zeros allowed.
For a fixed length-\(\ell\) word of value \(r\), a hit at top index
\(j\ge\ell\) means
\[
 \left\lfloor x_t/B^{j-\ell}\right\rfloor\bmod B^\ell=r .
\]
The word is read most significant digit first. Write
\(\lambda=\log_2(3/2)\).

## Statement

**Theorem C.** For each base and word there are computable integers
\(M,K\), with \(K\ge M+\ell\), having the following properties.
A hit in the band at \(p\) means a hit for some \(p-M\le j\le p\).
The band uses the \(M+\ell\) digit positions \([p-M-\ell,p)\).

1. For every \(t\ge1\) and every \(K\le p\le\log_B(8(3/2)^t)\), a
   hit in that band occurs in the rows
   \[
      t,\ldots,t+\lceil\lambda t\rceil+M . \tag{29}
   \]
   The sharper tradeoff in (32) allows shorter intervals higher in
   the counter.
2. For every \(0\le\alpha<1\), let \(A(N,p)\) count the rows
   \(0\le t<N\) containing a hit in that band. Uniformly for
   \(K\le p\le K+N^\alpha\),
   \[
    \liminf_{N\to\infty}
      \min_p \frac{A(N,p)}{\log_2 N\,\log_2\log_2 N}
      \ \ge\ \frac{1-\alpha}{5}. \tag{30}
   \]
   This bound concerns different **times**, so multiple occurrences
   in one row only help once.

**Explicit example.** In base 2 one may take \(M=22,\ K=33\)
simultaneously for **all eight three-bit words**. Thus in every
25-bit band with top index \(33\le p\le3+\lambda t\), all eight
patterns occur over the rows in (29). For this finite statement the
only inputs are integer inequalities and an exact interval certificate
in [check_counter.py](check_counter.py). No structural or Diophantine
theorem is required to verify the constants. Part 2 also uses
[Lemma D](digits.md).

## 1. A finite test on real numbers

The real constant
\[
 \beta=8-\sum_{h\ge0}e_h(2/3)^h/3
\]
satisfies \(7\le\beta\le8\) and \(0\le x_t-\beta(3/2)^t\le1\)
by [telescoping](proof.md). In particular
\(7(3/2)^t\le x_t\le 8(3/2)^t\).
Let \(\|\cdot\|\) denote distance to the nearest integer.
Choose an integer \(g>2\), for example 256, and put
\[
 U=\left(\frac{r+1/g}{B^\ell},\frac{r+1-1/g}{B^\ell}\right).
\]
We seek positive \(D\) and nonnegative \(M\) with the property
\[
 \forall\theta\in\mathbb R,\qquad
 \|D\theta\|<1/16\quad\text{or}\quad
 \{B^u(3/2)^v\theta\}\in U
 \text{ for some }0\le u,v\le M. \tag{31}
\]
Any such pair is a finite, decidable certificate. The functions in
(31) modulo 1 have common period \(2^M\), so rational interval
arithmetic on \([0,2^M]\) suffices. A faster test is given in §4.

Take \(K\ge M+\ell\) with \(B^K\ge16D\) and \(B^{K-M}\ge g B^\ell\).
Fix \(p\ge K\) and insert \(\theta=\beta(3/2)^t/B^p\) into (31).
The second alternative forces the word in row \(t+v\) at top index
\(p-u\), since replacing the real orbit by \(x_{t+v}\) changes the
scaled value by at most \(1/B^{p-u}\), within the margin.
If there is no such hit at times \(t,\ldots,t+M\), it follows that
\(\|D x_t/B^p\|<1/8\). The difference from \(D\theta\) costs at most
\(D/B^p\le1/16\).

Let \(z_t\) be the nearest integer to \(D x_t/B^p\), with either
fixed convention for exact ties. Write \(w_t=D x_t/B^p-z_t\). Then
\[
 a_t=3z_t-2z_{t+1}=D e_t/B^p+2w_{t+1}-3w_t .
\]
Always \(|a_t|\le 1/16+5/2<3\). If the band has no hits in
\(t,\ldots,t+M+1\) then \(|a_t|<1/16+5/8<1\), so \(a_t=0\).
This gives an integer recurrence with signed digits in
\(\{-2,-1,0,1,2\}\), whose nonzero digits require nearby hits.

## 2. Forcing hits

If \(B^p\le8(3/2)^t\), then \(z_s\ge1\) for \(s\ge t\), since
\(D x_s/B^p\ge7/8\). For any positive integer \(L\), zero hits in
\([t,t+L+M]\) would imply \(2^L\mid z_t\), since the first \(L\)
successive digits \(a\) vanish. Hence the band is hit in those rows
whenever
\[
 2^L>8D(3/2)^t/B^p+1/2. \tag{32}
\]
With \(t\ge1\), \(L=\lceil\lambda t\rceil\) suffices by \(B^p\ge16D\).
This proves (29).

For (30) use the bins of [Lemma D](digits.md) in a dyadic interval
\([i,2i)\), \(i=2^s\). Choose \(i\) large enough that
\[
 B^p\le8(3/2)^i,\qquad
 M+1\le\lfloor i/(4096(k+1))\rfloor.
\]
Mark only bins containing a hit. Every nonzero \(a_t\) is in a marked
bin or within \(M+1\) preceding rows, or in the last \(M+1\) rows of
the interval. The recurrence for the positive \(z_t\) meets (20)
with \(d=1\), using \(z_t\le8D(3/2)^t/B^p+1/2\).
Consequently at least \(k+1\) bins are marked on every such dyadic
interval except at most \(B_k=2^{5k+110}(k+2)^{20}\) exponents.
In particular for \(T=\lfloor\log_2 N\rfloor\) and
\(i_0=\max(1,p\log_2 B/\lambda,4096(k+1)(M+1))\),
\[
 A(N,p)\ge(k+1)\max\{0,T-\lceil\log_2 i_0\rceil-B_k\}.
\]
Take \(k=\lfloor(1/5-\epsilon)\log_2 T\rfloor\) for fixed
\(0<\epsilon<1/5\). The initial cost for the indicated \(p\) is at
most \(\alpha\log_2 N+O(\log(k+1)+1)\). Let \(\epsilon\) tend to
zero after taking the lower limit. This proves (30).

## 3. Existence and computability in all bases

For an even \(B\) it suffices to use the commuting integer maps
\(\times B,\times(3B/2)\) on the circle. They are multiplicatively
independent, since an integer power of \(3/2\) other than the zeroth
cannot be an integer power of \(B\). By
[Furstenberg's closed-set theorem, as stated in Lindenstrauss, Theorem 1.1](https://math.huji.ac.il/~elon/Publications/Furstfest.pdf#page=2),
the closed set of points whose semigroup orbit misses \(U\) must be
finite. It is proper since the identity is allowed, and every point
in this finite set is rational by iteration of \(\times B\).
Choose \(D\) clearing their denominators. The open set
\(\|D\theta\|<1/16\) and all inverse images of \(U\) cover the circle.
A finite subcover yields (31), with products
\(B^a(3B/2)^v=B^{a+v}(3/2)^v\).

Here is a uniform argument including odd bases. Use the 2-adic
solenoid \(\Omega_2\), the compact group dual to \(\mathbb Z[1/2]\).
In the model
\((\mathbb R\times\mathbb Q_2)/\{(r,-r):r\in\mathbb Z[1/2]\}\)
write \(\chi(x,y)=x+\{y\}_2\bmod1\), with the 2-adic fractional
part, and \(\iota(\theta)=(\theta,0)\) modulo this subgroup.
For \(s\in\mathbb Z[1/2]\), scalar multiplication on both components
is an endomorphism and \(\chi(s\iota(\theta))=s\theta\bmod1\).

Use [Berend's criterion as stated by Urban, §§2.3.3–2.3.4, Theorem 2.1](https://publi.math.unideb.hu/paper/1291/download/10_5486_PMD_2008_3877.pdf#page=7)
for the commutative semigroup generated by \(B,3/2\). In dimension
one the characteristic polynomials of all positive powers of \(B\)
are linear, hence irreducible. The real direction expands under \(B\)
and the 2-adic direction expands under \(3/2\). The two maps are
multiplicatively independent. Thus every proper closed forward
invariant set is finite. Apply this to the points \(\omega\) with
\(\chi(B^u(3/2)^v\omega)\notin U\) for all \(u,v\ge0\).
It is proper by surjectivity of \(\chi\), and each projected point
is rational by its finite orbit under \(B\). Use a common denominator
\(D\) for these projections, taking 1 for the empty set. Compactness
gives a finite subcover by \(\|D\chi(\omega)\|<1/16\) and the indicated
inverse images of \(U\). Restrict to \(\iota(\theta)\) to get (31).
Enumerating \(D,M\) by increasing sum and testing (31) therefore
terminates. The general argument establishes computability without
an a priori size bound for the resulting band.

## 4. A standalone finite certificate for the binary example

Use \(g=256,\ B=2,\ \ell=3\). On the circle form the closed sets
\[
 F_0=\mathbb T\setminus U,\qquad
 F_{m+1}=F_0\cap (\times2)^{-1} F_m\cap(\times3)^{-1}F_m .
\]
By induction \(F_m\) consists precisely of points for which
\(2^a3^v\theta\) misses \(U\) modulo 1 whenever \(a+v\le m\).
Since \(2^a3^v=2^{a+v}(3/2)^v\), the required finite test is just
\(F_M\subset\{\theta:\|D\theta\|<1/16\}\). The endpoints at depth
\(m\) are multiples of \(1/(2048\cdot6^m)\).

| Binary word and its complement | \(M\) | \(D\) |
|---|---:|---:|
| 000, 111 | 22 | 695520 |
| 001, 110 | 11 | 48 |
| 010, 101 | 10 | 240 |
| 011, 100 | 11 | 384 |

Reflection on the circle interchanges complementary intervals.
[The integer verifier](check_counter.py) checks every word separately
including all closed endpoints. It also checks the nearest-integer
recurrence and the local witness implication against the actual orbit.
Enlarging the common bound to \(M=22\) works by monotonicity,
and \(2^{33}\ge16D,\ 2^{33-22}=256\cdot2^3\).

These conclusions allow the time of a hit to depend on the word and
the band. They do not prove that every individual row contains all
words, or that the successive low bits have any prescribed frequency.
