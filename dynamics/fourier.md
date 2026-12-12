# Antihydra through 2.942 times the initial bit scale

## Statement

For positive integers \(x\) put
\[
 H(x)=\lfloor 3x/2\rfloor,\quad e_i(x)=H^i(x)\bmod2,\qquad
 B_t(x)=\sum_{i=0}^{t-1}(2-3e_i(x)).
\]
Thus \(B_t\) is the credit in the [arithmetic reduction](README.md).
Write \(m=\lfloor\log_2 X\rfloor\) for real \(X\ge2\).

**Theorem.**
\[
 \#\{1\le x\le X:\ B_t(x)<0\text{ for some integer }m<t\le 2.942m\}
      =O(X^{1-10^{-7}}).
 \tag{1}
\]
All constants in the statement are exact. The implied constant is
ineffective. A fixed seed may be exceptional. In particular (1) does
not decide whether the blank-tape Antihydra halts.

The previous steps in this approach were a
[signed-difference projection](horizon.md), a
[shifted-window argument](../teams/A/window.md) and a
[cost bound for overlapping windows](overlap.md), reaching 2.34,
2.58 and 2.645 respectively. The new idea is to project the paths of
**Fourier frequencies** as well. For a short prefix, this gives nearly
one bit of entropy per parity. For a later window, it allows us to use
some of the skipped parities to restrict how many pairs of seeds have
a prescribed difference. The two uses have different endpoint conditions
and require different choices of linear forms.

This is a mathematical proof with an exact rational calculation in the
last section. All asymptotic statements below refer to \(m\to\infty\).
Write \(\beta=\log_2 3\). All other logarithms shown with subscript 2
are also in bits.

## 1. Two projections of frequency paths

Let \(N=m+O(m)\), \(D>0\), both integers, with \(N\ge m\).
We need just two cases, where \(D/m\) tends to a positive constant
and \(0<\sigma<1\) is fixed and rational.

| Case | \(N\) | \(R\) | \(Q\) | Assumption with fixed \(\xi>0\) |
|---|---:|---:|---:|---|
| P | \(m\) | \(D\) | \(2^{N+R}\) | \(\beta\sigma N\ge D+\xi m\) |
| J | \(m+D\) | \(0\) | \(2^N\) | \(\beta\sigma N\ge D+\xi m\) |

Define the integer residue \(a_i=2^i3^{-i-1}\bmod Q\). For integers
\(0\le t<M=\lfloor2^D/m\rfloor\), write
\[
 z_i(t)=\{t a_i/Q\},\qquad
 \delta_i(t)=3z_{i+1}(t)-2z_i(t)\quad(0\le i<N).
\]
The braces denote fractional part. Each \(\delta_i\) belongs to
\(\{-1,0,1,2\}\). There are integers \(j=j(t)\in\{0,1,2\}\)
and \(u=u(t)\) such that
\(3z_0=t/Q+j\), \(z_N=u/2^R\). In case J one has \(u=0\).
Consequently
\[
 3^{N+1}u=t+jQ+3\cdot 2^R
           \sum_{i=0}^{N-1} 2^{N-1-i}3^i\delta_i .
 \tag{2}
\]

Use a finite family of retained subsets \(A\) of the positions
\([0,N)\), with these properties.

* Each position is in exactly a fraction \(\sigma\) of the subsets.
* Each subset and its complement are unions of boundedly many intervals.
  Consecutive omitted intervals have a gap of at least \(\gamma m\)
  for some fixed \(\gamma>0\).
* For every \(0\le l\le N\),
  \(\#(A\cap[0,l))\ge\sigma l-\kappa m\), where \(\kappa>0\)
  is as small as required below.

For example divide the positions into \(q\) consecutive parts, with
lengths differing by at most one. Inside each part divide again into
\(v\) consecutive blocks of almost equal lengths, with \(v\sigma\)
integral. Retain \(v\sigma\) consecutive blocks cyclically in each
part, and take all \(v\) simultaneous shifts by whole blocks. The
deficit on complete parts is \(O(qv)\), and that on a partial part
is at most \(N/q+1\). Choose \(q\) sufficiently large, then take
\(q,v\) fixed as \(m\) grows. Every nonempty gap is at least one
block long. All families can be used with multiplicity.

**Projection lemma.** For either case, choose sufficiently small
\(\kappa\). For all sufficiently large \(m\), each map
\[
       t\longmapsto (j(t),(\delta_i(t))_{i\in A})
 \tag{3}
\]
is injective.

We use the rational \(p\)-adic Subspace Theorem, for example
[Varjú, *Diophantine Analysis*, Theorem 7](https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf#page=6).
For fixed rational bases of linear forms at the places
\(\infty,2,3\), integer vectors of dimension at least two and
sup norm \(H\ge1\) with product of all corresponding absolute values
\(\le H^{-\epsilon}\), for fixed \(\epsilon>0\), lie in finitely many
proper rational subspaces. We normalize \(|p|_p=p^{-1}\).
For a single nonzero integer the product of its three absolute
values is at least 1.

Suppose two different frequencies give the same projection.
Subtract (2) and put \(T=t-t'\), so \(0<|T|<2^D/m\).
For each omitted interval \([p_i,b_i)\) of length \(l_i=b_i-p_i\)
write its contribution to the difference as
\[
 V_i=3^{p_i+1}2^{R+N-b_i}U_i,\qquad
 |U_i|\le 3(3^{l_i}-2^{l_i}).
\]
This is the integer obtained by taking the difference in (2) and
factoring the common powers of 2 and 3. Remove every zero coordinate.
Keep the surviving indices in increasing order, let \(J_0\) be their
number and \(K\) the sum of their lengths. In particular
\[
 T+\sum_i V_i=3^{N+1}(u-u').
 \tag{4}
\]
We will use repeatedly the following consequence of the separation
between intervals. Along any sequence with \(m\to\infty\) and fixed
\(J_0\) there is no fixed nonzero integer relation among the \(V_i\).
For the earliest nonzero coefficient \(c_i\), later terms are
divisible by \(3^{b_i+1+\lceil\gamma m\rceil}\). Thus
\(3^{l_i+\lceil\gamma m\rceil}\mid c_i U_i\), impossible by the
size bound. A single term cannot vanish either.

**Case P.** Use coordinates \((T,V_1,\ldots,V_{J_0})\). Take the
coordinate forms at infinity and 2. At 3 replace \(T\) by the sum
in (4). These are fixed bases. Their product is at most
\[
        2^D\,3^{-N-1}\,3^{K+J_0}.
\]
Indeed for an ordinary coordinate the powers displayed in \(V_i\)
cancel against the 2-adic and 3-adic bounds, leaving at most
\(3^{1+l_i}\). Here \(K\le (1-\sigma)N+\kappa m\), giving exponential
decay for \(\beta\kappa<\xi/2\). A failure in dimension one is
already precluded by the product formula. In higher dimensions the
height is \(2^{O(m)}\), so infinitely many failures give a sequence
with fixed dimension and a fixed nonzero integral relation by the
Subspace Theorem. The coefficient \(c\) of \(T\) must vanish since
\(2^D\mid cT\) and \(|T|<2^D/m\). The relation among the remaining
terms has just been excluded.

**Case J.** In this case (4) is already a linear relation since
\(u=u'=0\). There is at least one surviving \(V_i\). Use only
the \(V_i\) as coordinates. At infinity replace the **last**
coordinate \(V_f\) by the sum of all coordinates, equal to \(-T\).
At 2 and 3 take the coordinate forms. The product is at most
\[
  2^{D-N+b_f}\,3^{K-b_f+J_0}.
 \tag{5}
\]
For the last coordinate use \(|T|<2^D/m\) together with
\(2^{-N+b_f}3^{-p_f-1}\). The other coordinates again cost at
most \(3^{1+l_i}\) each. Since \(K\le b_f-\#(A\cap[0,b_f))\),
the binary logarithm of (5) is at most
\[
    -m+(1-\beta\sigma)b_f+\beta\kappa m+O(1).
\]
The affine expression without the last two terms is at most
\(-\min(1,\xi)m\) at both \(b_f=0\) and \(b_f=N=m+D\).
Taking \(\beta\kappa<\min(1,\xi)/2\) again gives exponential decay.
The same height and subspace argument would force a fixed relation
among the surviving \(V_i\), a contradiction. This proves (3).

## 2. From projected paths to a weighted frequency sum

Let \(g\ge0\) be a fixed Lipschitz function of period one with
\[
 \lambda=\max_{0\le x\le1}
          \sum_{j=0}^2 g((2x+j)/3)^{1/\sigma}>0.
\]
In either case of Section 1,
\[
 \sum_{0\le t<M}\prod_{i<N}g(z_i(t))
       \le 2^{o(m)}\lambda^{\sigma N}.
 \tag{6}
\]

First suppose \(g>0\), and put \(f=g^{1/\sigma}\). For a retained
interval of length \(k\), consider all feasible words of \(k\)
successive \(\delta\)'s. For each word take the supremum of
\(\prod_{i<k} f(z_i)\) over feasible starting points in \([0,1)\).
The sum of these suprema is \(O((k+1)\lambda^k)\).

To see this, for a given word start the recurrence
\(u_{i+1}=(2u_i+\delta_i)/3\) at \(u_0=0\) on the real line.
A feasible trajectory starting at \(x\) has
\(z_i=u_i+(2/3)^i x\). Replacing its values by \(u_i\) changes
the logarithm of the weight by at most
\(3\,\mathrm{Lip}(\log f)\). Modulo one the \(u_i\) form a path
starting at zero, with precisely the three possible successors
\(\{(2u_i+j)/3\}\), \(0\le j\le2\).
A fixed such path of residues comes from at most \(k+1\) words.
Indeed the feasible trajectory is recovered from the path for
a given \(x\) by
\[
                  z_i=\{\{u_i\}+(2/3)^i x\}.
\]
The \(k\) coordinates with \(1\le i\le k\) have at most one wrap
each for \(0\le x<1\). Between their wrap points the expression
\(3z_{i+1}-2z_i\) is constant, with the right-hand value at a wrap
point. The total weight over residue paths starting at zero is
at most \(3 f(0)\lambda^{k-1}\) for \(k\ge1\). The factor 3 is
the final unweighted choice of \(u_k\). This proves the asserted
bound on the sum of suprema.

For fixed \(A\) use (3), the three choices of \(j(t)\), and independent
upper bounds on its boundedly many retained intervals. This gives
\(\sum_t\prod_{i\in A}f(z_i(t))\le m^{O(1)}\lambda^{|A|}\).
Hölder's inequality for the geometric mean over the family of \(A\)
proves (6), since each coordinate occurs with frequency \(\sigma\).
For nonnegative \(g\), apply the positive result to \(g+\rho\)
for fixed \(\rho>0\), take the upper limit of the logarithm divided
by \(m\), then let \(\rho\downarrow0\). The maximum defining
\(\lambda\) is continuous under this perturbation by uniform
convergence. This proves (6) in the stated exponential sense.

We will also use the elementary concentration estimate
\[
 \Pr(\|Z\|\le 2^{1-D})
 \ \ll\ m\,2^{-D}
      \sum_{0\le t<M}\big|\mathbb E\exp(2\pi i t Z)\big|,
 \tag{7}
\]
where the norm denotes distance to the nearest integer and \(Z\)
is any real random variable. Inside the event the modulus of
\(\sum_{j=0}^{M-1}\exp(2\pi i jZ)\) is at least \(M/2\) for
large \(m\), since the real part of each term exceeds \(1/2\).
Square the modulus, take expectations, group by differences and
use the triangle inequality. This proves (7).

## 3. Three cosines

For \(u_j=\cos^2(\pi(2x+j)/3)\), \(j=0,1,2\), we need two maxima.
For \(p\ge2\),
\[
             \max_x\sum_j u_j^p=1+2\cdot4^{-p}.                 \tag{8}
\]
For \(1<a<4\), \(b>0\), \(ab\ge4\) and \(c=2^{1-2a}\),
\[
           \max_x\sum_j (u_j^a+c)^b
                =(1+c)^b+2(3\cdot2^{-2a})^b .                 \tag{9}
\]

The numbers \(u_j\) are the three roots of
\(16u^3-24u^2+9u=y\) with \(y=\cos^2(2\pi x)\). This follows from
the triple-angle identity. For \(0<y<1\) put them in increasing
order \(u<v<w\), so \(u<1/4<v<3/4<w\) by the extrema of the cubic.
The derivative with respect to \(y\) of the sum of a function \(F\)
on the roots is \(1/16\) times the second divided difference of
\(F'\) there. This follows by differentiating each root, whose
derivative is the reciprocal of 16 times the product of its two
differences with the others. Thus it suffices that
\[
       \frac{F'(v)-F'(u)}{v-u}
        \ \le\ \frac{F'(w)-F'(v)}{w-v}.
 \tag{10}
\]
For (8) this holds by convexity of \(F'(t)=pt^{p-1}\).

For (9) put \(F(t)=(t^a+c)^b\), \(p=ab\). For \(t>0\) the sign
of \(F'''(t)\) equals the sign of
\[
 (p-1)(p-2)t^{2a}
       +(a-1)(3p-a-4)c\,t^a+(a-1)(a-2)c^2 .
\]
For \(a\ge2\) this is positive. For \(1<a<2\) it changes once
from negative to positive. Let \(t_0\) be the change point.
Since \(v^a\ge c/2\),
\[
      \frac{vF''(v)}{F'(v)}-1
        =\frac{(p-2)v^a+(a-2)c}{v^a+c}>0 .
\]
Thus \(v>t_0\), since otherwise concavity of \(F'\) on \([0,v]\)
and \(F'(0)=0\) would imply the reverse weak inequality. The tangent
line to \(F'\) at \(v\) is below \(F'\) on \([t_0,1]\) by convexity.
It also lies below \(F'(0)\) at zero by the strict inequality above.
Concavity on \([0,t_0]\) therefore keeps it below the graph there
as well. Comparing the two secant slopes with its slope gives (10).
Both sums in (8) and (9) are thus nondecreasing in \(y\).
At \(y=1\) the roots are \(1,1/4,1/4\), proving the formulas by
continuity.

## 4. Two bounds for collision counts

For real \(0\le a<b<2\), let a window \([a,b)\) denote the parity
word on the actual indices
\([m+\lfloor am\rfloor,m+\lfloor bm\rfloor)\). Write \(C_y\) for
the number of seeds \(1\le x\le X\) with specified window word \(y\).
We bound the collision count \(\mathcal E(a,b)=\sum_y C_y^2\).
Our two estimates have the form
\[
                 \mathcal E(a,b)\le 2^{(2-f(a,b))m+o(m)} .
 \tag{11}
\]

The basic identity for a length \(n\) parity word is
\[
 3^n x=2^n H^n(x)+P_n(e),\qquad
 P_n(e)=\sum_{i<n}2^i3^{n-1-i}e_i .
\]
The first differing position shows that binary words have distinct
\(P_n\) modulo \(2^n\). Hence first \(n\) words and starting
residues are in bijection. Consequently two seeds have the same
window word exactly when their iterates at the start of the window
agree modulo \(2^{\lfloor bm\rfloor-\lfloor am\rfloor}\).

### 4.1 Prefix windows

Take \(a=0\), \(N=m,\ D=\lfloor bm\rfloor\), as in case P.
For each collision the signed first-\(m\) parity difference
\(c=e(x)-e(x')\) satisfies
\[
                x-x'\equiv\sum_{i<N} a_i c_i\pmod Q .
\]
If \(w(c)\) is the number of nonzero digits, at most
\(4\cdot2^{m-w(c)}\) ordered seed pairs can have this difference.
Each zero digit permits two ordered equal-bit choices. A nonzero
digit fixes both bits, and each length-\(m\) word has at most two
seed representatives.

Give each \(c_i\) independently the distribution of the difference
of two fair bits. An entire signed word has probability
\(2^{-m-w(c)}\). With \(Z=\sum a_i c_i/Q\) the necessary size
bound on \(x-x'\) implies
\[
   \mathcal E(0,b)\le 4\cdot2^{2m}\Pr(\|Z\|\le 2^{1-D}).
\]
Its Fourier factor at a single position is
\(\cos^2(\pi z_i(t))\). Choose any fixed rational
\(b/\beta<\theta<1/2\). Applying (7), (6) with \(\sigma=\theta\),
then (8) gives (11) with
\[
       f(0,b)= b-\theta\log_2(1+2^{1-2/\theta}).
 \tag{12}
\]
For example, at \(b=.35\) the limiting right side as
\(\theta\downarrow b/\beta\) exceeds \(.34880\).

### 4.2 A later window

Take \(a>0\), \(n=m+\lfloor am\rfloor\),
\(T=m+\lfloor bm\rfloor\). Fix \(0<h\le a\). Put
\(D=\lfloor hm\rfloor\), \(N=m+D\), as in case J.
Write \(\mathcal C\) for the set of distinct signed differences
of the first \(n\) parities of collision pairs. They satisfy
\[
                 3^n(x-x')-P_n(c)\equiv0\pmod{2^T},
                 \qquad |x-x'|<2^{m+1}.
 \tag{13}
\]

Here we use the signed-word projection in
[Section 1 of the shifted-window proof](../teams/A/window.md).
For \(m\le n\le T\le3m\), if \(K\) positions are deleted in boundedly
many intervals and
\(\beta\max(K,n-m)\le T-m-\eta m\) for a fixed \(\eta>0\),
the remaining positions identify \(c\) uniquely for all sufficiently
large \(m\). This applies to the congruence and size bound (13).
The cited proof also handles the case when the difference of the
two seed differences vanishes.

The additional use of a frequency projection begins with the
multiplicity of one \(c\). Consider just the first \(N\) positions,
including \(D\) from the skipped part. Let \(w_N\) count the nonzeros
there. Choose uniformly from the \(2^{N-w_N}\) compatible ordered
binary word pairs on these positions. This means choosing a single
fair, common bit independently at every zero position of \(c\).
Each pair of words determines at most one ordered seed pair since
\(X<2^N\) for large \(m\). If \(e\) is the first of the two words,
its seed must satisfy
\[
             x\equiv\sum_{i<N}a_i e_i\pmod {2^N}.
\]
Thus \(Z=\sum_{i<N}a_i e_i/2^N\) must have
\(\|Z\|\le2^{1-D}\). The absolute Fourier factors are
\(|\cos(\pi z_i)|\) for zero positions and 1 for the fixed bits.
By (7) the multiplicity is at most
\[
     O(m)2^m\sum_{0\le t<M}
                \prod_{i<N} W_i(c_i,t),\qquad
     W_i(c_i,t)=
        \begin{cases}
          |\cos(\pi z_i(t))|,&c_i=0,\\
          1/2,&c_i=1\text{ or }-1 .
        \end{cases}
 \tag{14}
\]
Indeed \(2^{N-w_N}2^{-D}=2^{m-w_N}\). Only a necessary condition
on the first seed has been used.

Choose rational parameters \(1/8<\theta<1/2\) and \(0<\tau<1/8\)
satisfying
\[
    \beta\max(a,1+a-\theta(1+h))<b,\qquad
    \beta\tau(1+h)>h.
 \tag{15}
\]
At each fixed \(t\), retain a fraction \(\theta\) of the first \(N\)
positions and delete everything later. Use the family of Section 1
with \(\sigma=\theta\). The number of deleted positions is
\(K=n-\theta N+O(1)\) since the number of blocks is fixed. The
strict first inequality in (15) therefore gives the signed-word
projection, including all floors. Hölder over that family yields
\[
 \begin{aligned}
  \sum_{c\in\mathcal C}\prod_{i<N} W_i(c_i,t)
  &\le \prod_A
       \left(\sum_{c\in\mathcal C}
              \prod_{i\in A} W_i(c_i,t)^{1/\theta}\right)^{1/\#\{A\}}\\
  &\le \prod_{i<N} g(z_i(t)),\\
  g(z)&=\left(|\cos(\pi z)|^{1/\theta}
                           +2^{1-1/\theta}\right)^\theta .
 \end{aligned}
 \tag{16}
\]
In the second step we summed over all retained signed words by
injectivity. Each of the two nonzero signs contributes
\(2^{-1/\theta}\) on a retained position.

The second inequality in (15) permits (6) in case J with
\(\sigma=\tau\). The function \(g\) in (16) is positive and
Lipschitz. In (9) substitute \(1/(2\theta)\) for its parameter \(a\)
and \(\theta/\tau\) for \(b\). Their product \(1/(2\tau)\) exceeds 4.
This gives
\[
 \lambda=(1+2^{1-1/\theta})^{\theta/\tau}
                      +2(3\cdot2^{-1/\theta})^{\theta/\tau}.
\]
Summing (14) with (16) and (6) proves (11) with
\[
            f(a,b)=1-(1+h)\tau\log_2\lambda .
 \tag{17}
\]
The retained subsets for (16) and (6) can be chosen independently.
One is used while summing signed words for fixed \(t\), and the
other while summing the resulting functions of \(t\).

## 5. Costs and finite arithmetic

Put
\[
  \beta_-=1.584962<\beta<1.584963=\beta_+,\quad
  \epsilon=10^{-6},\quad h=.22,\quad s=.4994 .
\]
For a prefix of length \(b\), use (12) with
\(\theta=b/\beta_-+\epsilon\). In (17) use
\[
 \theta=(1+a-b/\beta_+)/(1+h)+\epsilon,\qquad
 \tau=h/((1+h)\beta_-)+\epsilon.
\]
We use only finitely many parameters. The
[exact calculation](check_fourier.py) checks all hypotheses on them,
including (15). Take lower bounds on (12) and (17) by the directed
rounding below and subtract a further \(\epsilon\) from each.
Call the resulting numbers \(f_*(a,b)\).

For any window give each word \(y\) a cost \(c(y)\) satisfying
\(\sum_y2^{-c(y)}\le1\). At most \(2^{m f_*}\) words have
cost below \(m f_*\). By Cauchy–Schwarz and (11), at most
\(2^{(1-\epsilon/2)m+o(m)}\) seeds have such a word. This applies
to any fixed finite collection of windows and chosen costs,
whether or not they overlap.

The following data specify the computation. All three columns
are in thousandths. In row \(i\) use endpoint \(b_i\), split
\(a_i\) and positive weight parameter \(g_i\). Let
\(b_0=0,F_0=0\). Define
\[
 F_i=\begin{cases}
     f_*(0,b_i),& a_i=0,\\
     f_*(0,a_i)+f_*(a_i,b_i),&a_i>0.
     \end{cases}
\]
Each row therefore represents either a single prefix or two
windows partitioning a prefix.

| \(1000a_i\) | \(1000b_i\) | \(1000g_i\) |
|---:|---:|---:|
|0|150|30000|
|0|200|26764|
|0|250|8276|
|0|300|3853|
|0|350|2266|
|0|400|1536|
|0|450|1142|
|0|500|903|
|0|550|747|
|0|600|638|
|0|650|558|
|220|1100|534|
|220|1200|492|
|240|1300|428|
|300|1400|413|
|360|1500|407|
|410|1600|396|
|460|1700|383|
|510|1800|368|
|540|1860|356|
|560|1900|352|
|570|1925|344|
|580|1935|342|
|580|1940|340|

Every bit in the elementary window \([b_{j-1},b_j)\) receives cost
\[
     [e=0]/g_j+\log_2(1+2^{-1/g_j}).
\]
These two bit costs give probabilities summing to one. Sum the costs
to assign every window its word cost, so the normalization used
above holds by multiplication. Outside the exceptional sets the
total cost of prefix \(i\) is at least \(m F_i\) in both cases.

Stop at any row \(k\). Weight the cost of each prefix \(i<k\)
by \(g_i-g_{i+1}\), and the last prefix by \(g_k\). All weights
are nonnegative. Each bit in elementary window \(j\le k\) gets
total weight \(g_j\), so the coefficient of its zero indicator
is exactly one. With \(U(g)=g\log_2(1+2^{-1/g})\) we have shown
\[
 \#\{\text{zeros in }[0,b_k)\}
 \ \ge\ m\sum_{i\le k}
     \big(g_i(F_i-F_{i-1})-(b_i-b_{i-1})U(g_i)\big)-O(1).
\]
The bounded error accounts for integer endpoint rounding.
Splits of a prefix agree exactly after rounding.

Except for \(O(2^{(1-1.1\cdot10^{-7})m})\) seeds, \(B_m\ge sm\).
Indeed the initial parity word occurs at most twice and the binary
entropy of \(p=(1+s)/3<1/2\) is below \(1-1.1\cdot10^{-7}\).
A word with fewer than \(pm\) zeros has probability at least
\(2^{-m H_2(p)}\) under independent bits with zero probability
\(p\), which gives the claimed counting bound.

Consequently \(B_{m+\lfloor b_km\rfloor}\ge m C_k-O(1)\), where
\[
 C_0=s,\qquad C_i=C_{i-1}
       +3\big(g_i(F_i-F_{i-1})-(b_i-b_{i-1})U(g_i)\big)
       -(b_i-b_{i-1}).
\]
The [verified table](fourier.log) uses an upper bound on \(U\) in
this formula. It gives \(b_{i-1}+C_{i-1}>b_i+.0002\) throughout
and \(C_{24}>.00235\) with \(b_{24}=1.94\). In particular each
checkpoint pays for all steps to the next, even if every intervening
bit is odd. The final checkpoint pays through \(2.942m\). The union
of exceptional sets fits the exponent in (1). This proves the
theorem.

### Checking the numbers

Run Python 3 with assertions enabled on [check_fourier.py](check_fourier.py)
in this directory. The script imports [check_overlap.py](check_overlap.py).
Its rational lower and upper binary logarithms and its upper bound on
\(L(r)=\log_2(1+2^r)\), \(r\le0\), are justified in
[Section 4 of the overlapping-window note](overlap.md).
For (17), writing \(z=L(1-1/\theta)\), the expression being
subtracted after multiplication by \(1+h\) is
\[
           \tau\log_2\lambda
        =\theta z+\tau L\big(1+(\theta/\tau)(\beta-1/\theta-z)\big).
\]
Its partial derivatives in \(z,\beta\) are positive, since
\(0<L'<1\). Thus the script can use an upper bound on \(z\) in
both occurrences, followed by an upper bound on \(L\). The exact
arithmetic verifies only the finite inequalities. The projection
and counting arguments are separate written proofs.

For a fixed residue class modulo \(2^d\), the global exceptional
bound is still a power saving after division by its size. Thus
the argument at the end of [the first projection note](horizon.md)
gives the limiting survival fraction through \(\lfloor2.942m\rfloor\)
in each such class. It is zero after a failed prescribed prefix,
and otherwise \(1-((\sqrt5-1)/2)^{B_d+1}\). The next section allows the
prescribed prefix to grow.

## 6. Uniformity under a prescribed initial parity word

Fix \(\delta>0\). Prescribe any parity word of length \(r\), with
\(0\le r\le (1-\delta)m\), and let \(k=m-r\). If the prescribed
part has already failed there are no survivors. Otherwise, put
\(v=B_r\). In the corresponding class of positive seeds at most
\(X\), the proportion surviving through any integer horizon from
\(m\) through \(m+\lfloor1.942k\rfloor+v\) inclusive is
\[
          1-\left((\sqrt5-1)/2\right)^{v+1}
                  +O_\delta(2^{-10^{-7}k}).
 \tag{18}
\]
The estimate is uniform in the class and in \(r\) over this range.

Write the seeds as \(x_0+2^r j\) with \(1\le x_0\le2^r\), so \(j\)
runs over a consecutive interval beginning at zero, of length
between \(2^k-1\) and \(2^{k+1}\). At the start of the continuation
the integer is \(H^r(x_0)+3^r j\). The first \(k\) continuation
parities therefore have multiplicity at most two. In the preceding
proof replace the seed size parameter \(m\) by \(k\) and count
continuation digits from zero.

The shifted signed projection in (13) now has an extra factor
\(3^r\) on the seed-difference term. Its uniform version is proved in
[Section 4 of the shifted-window proof](../teams/A/window.md).
The first-seed residue for (14) and the seed-difference residue for
Section 4.1 have coefficients \(2^i3^{-i-1-r}\bmod Q\). In (14)
there is also a fixed translation from \(H^r(x_0)\), of no effect on
the absolute Fourier factors. The following change to the frequency
projection handles the new coefficients in both cases.

With the modified \(z_i\) there is an integer \(j_0\) with
\(0\le j_0<3^{r+1}\) such that \(3^{r+1}z_0=t/Q+j_0\).
In place of (2) we have
\[
 3^{N+1+r}u=t+j_0 Q+3^{r+1}2^R
          \sum_{i=0}^{N-1}2^{N-1-i}3^i\delta_i .
\]
We prove injectivity from the retained digits alone. In the
construction of Section 1 choose \(q\) large enough that the length
\(l_0\) of an omitted initial interval \([0,l_0)\), or zero when
there is none, is less than \(k/2\) for large \(k\). The first
part contains a retained block, so this follows from \(N=O(k)\)
with a bounded ratio here.

When subtracting two paths, combine the initial omitted interval
with the difference of the \(j_0\) terms. Its coordinate is
\[
 W=2^{R+N-l_0}
       \big(2^{l_0}(j_0-j_0')+3^{r+1}U_0\big).
\]
Here \(U_0\) has the same bound as the other interval sums, with
\(U_0=0\) if \(l_0=0\). After removing its displayed power of two,
the remaining integer has absolute value \(O(3^{r+l_0})\).
Every later interval coordinate \(V_i\) from Section 1 acquires a
factor \(3^r\). Drop all zero coordinates. A fixed nonzero relation
is impossible among the new coordinates other than \(T\). Indeed if
its first coefficient is on \(W\), every later term is divisible by
\(3^{r+l_0+\lceil\gamma k\rceil}\) by the intervening retained block.
Apply this divisibility after removing the common power of two from
the \(W\) term, which contradicts the size estimate for its remaining
integer. If the first coefficient is later, the original proof applies.

In case P replace \(T\) by the full sum at 3. The gain
\(3^{-N-1-r}\) offsets the extra \(3^r\) allowed for \(W\).
Other coordinates have the same product estimates as before.
The coefficient of \(T\) is still forced to vanish in a fixed
relation by divisibility by \(2^D\). In case J there must be a
nonzero late interval coordinate, since otherwise \(T=-W\) is
divisible by \(2^{N-l_0}>2^D\). At infinity replace the last
surviving interval coordinate by the sum, again \(-T\). The 3-adic
factor of this last coordinate gains \(3^{-r}\), offsetting the
possible extra \(3^r\) for \(W\). In both cases the resulting product
bounds are those of Section 1 up to absolute constant factors,
counting \(l_0\) among the deleted lengths. The height bound is
\(2^{O_\delta(k)}\) since \(r\le k/\delta\). The same contradiction
from the Subspace Theorem thus applies uniformly. The weighted
path estimate now needs no summation over a starting carry.

This proves the exceptional bound for negative continuation credit,
measured from zero, between continuation times \(k\) and
\(k+\lfloor1.942k\rfloor\). At the latter checkpoint there are
therefore still at least \(v\) credits counting the prescribed
part, outside these exceptions. This pays for the additional \(v\)
steps of (18). Finally the finite walk comparison in
[Section 4 of the shifted-window proof](../teams/A/window.md)
applies unchanged. Over the first \(\lfloor k/2\rfloor\) digits the
probability of any event differs from its fair-bit probability by
\(O(2^{-k/2})\) by residue counting. A first failure at a later
continuation time \(j\le k\) requires fewer than \(j/3\) zeros and
has probability \(O(2^{-j(1-H_2(1/3))})\), as in the fair walk.
The same geometric tail bounds the fair walk beyond \(k\).
Since \(H_2(1/3)<.92\), these errors are smaller than the error
in (18). This proves the corollary.
