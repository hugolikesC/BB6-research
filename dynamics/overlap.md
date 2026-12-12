# An overlapping-window bound for Antihydra

## Result

Let \(x\ge1\) be integral, \(H(x)=\lfloor3x/2\rfloor\), and
\(e_i=H^i(x)\bmod2\). The credit starts at zero and changes by
\(2-3e_i\) at step \(i\). Denote it by \(B_t\) after \(t\) steps.
For real \(X\ge2\), write \(m=\lfloor\log_2 X\rfloor\).

**Theorem.**
\[
 \#\{1\le x\le X:\ B_t(x)<0\ \text{for some integer }m<t\le2.645m\}
 = O(X^{1-10^{-7}}).
\]

This improves the [2.34 projection argument](horizon.md) and
[Team A's 2.58 shifted-window argument](../teams/A/window.md).
The new step uses a different bit cost on each part of the trace.
The costs for overlapping windows combine to count zeros exactly. The
estimate is ineffective and gives no answer for the individual seed 8.

## 1. Collision estimate used

For an interval of digits \([m+am,m+bm)\) with integer endpoints, write
\(Y\) for the word of digits on that interval and \(C_y\) for the
number of seeds up to \(X\) with \(Y=y\). Write \(\beta=\log_2 3\).
For \(0<\theta\le1\), put
\[
 F(\theta)=1-\theta\log_2(1+2^{1-1/\theta}).
\]
Sections 1 and 2 of [the shifted-window proof](../teams/A/window.md)
give, uniformly for \(0\le a<b\le2\) and fixed \(\eta>0\),
\[
 \beta(1-\theta+a)\le b-\eta
 \quad\Longrightarrow\quad
 \sum_y C_y^2\le4\cdot2^{(2-F(\theta))m}
 \tag{1}
\]
for all sufficiently large \(m\). The residue \(H^{m+am}(x)\bmod
2^{(b-a)m}\) there is in bijection with \(Y\), by parity coding.

For clarity, the cited arithmetic input to (1) asserts injectivity after
erasing boundedly many intervals of the collision differences, of length
up to \((b-\eta)m/\beta\) in total, including all \(am\) skipped digits.
Retaining a cyclic strip of \(\lfloor\theta m\rfloor\) of the initial
\(m\) digits suffices, shrinking \(\eta\) to absorb rounding. For a fixed
signed difference of those initial words, each nonzero digit fixes both
bits, and each zero digit leaves two choices. Each word has at most two
seed representatives. Hölder's inequality over all cyclic strips gives
(1), as shown in the cited proof. The injectivity result uses the
rational \(p\)-adic Subspace Theorem.

## 2. Simultaneous lower bounds for bit costs

Put
\[
 \varepsilon=10^{-6},\quad \beta_0=1.584963>\beta,\qquad
 \theta(a,b)=1+a-b/\beta_0+\varepsilon,\qquad
 f(a,b)=F(\theta(a,b))-\varepsilon .
\]
Define an interval with real endpoints \([a,b)\) in scaled time to
mean \([m+\lfloor am\rfloor,m+\lfloor bm\rfloor)\) in actual digits.
We use (1) with \(\theta(a,b)\in(0,1)\). Indeed
\[
 \beta(1-\theta(a,b)+a)\le b-\beta\varepsilon .
\]
Rounding both endpoints therefore allows fixed slack \(\eta=\varepsilon/2\)
for all sufficiently large \(m\).

On a chosen interval assign real costs \(c(y)\) to all possible words
so that \(\sum_y2^{-c(y)}\le1\). The cost can depend on the selected
interval, the time horizon and \(m\). At most \(2^{m f(a,b)}\) words
have cost \(<m f(a,b)\), and Cauchy–Schwarz with (1) gives at most
\[
 2\cdot2^{(1-\varepsilon/2)m}
\]
seeds with such a word. This works simultaneously outside the union of
these exceptions for any predetermined collection of \(O(m)\) intervals
and costs, even when the intervals overlap.

Now fix scaled time \(T\) with \(Tm\) integral. Choose a fixed,
bounded number of subintervals \(I=[a,b)\) of \([0,T)\) with positive
weights \(w_I\), covering every digit. Put
\[
 g_j=\sum_{I:\, m+j\in I} w_I,\qquad
 U(g)=g\log_2(1+2^{-1/g}).
\]
Here membership uses the rounded actual interval. For every interval,
assign its bit at \(m+j\) the cost
\[
  \frac{[e_{m+j}=0]}{g_j}+\log_2(1+2^{-1/g_j}).
\]
The two possible bits have probabilities given by two to the negative
cost, summing to 1. Summing the bit costs over the interval defines
a word cost satisfying the required normalization by multiplication.

In the weighted sum of these costs, the coefficient of every zero bit
is exactly one. Therefore the number \(Z\) of zeros in \([m,m+Tm)\)
satisfies
\[
 Z\ge m\sum_I w_I f(a,b)-\sum_{0\le j<Tm} U(g_j).
 \tag{2}
\]
The word distribution need not have independent bits. Independence was
used only to design the cost function against which words are counted.

## 3. A choice of weights

Put \(s=.4994\). Except for \(O(2^{(1-1.1\cdot10^{-7})m})\) seeds,
\(B_m\ge sm\). Indeed each initial parity word occurs at most twice,
and \(h((1+s)/3)<1-1.1\cdot10^{-7}\) for the binary entropy
\(h(p)=-p\log_2 p-(1-p)\log_2(1-p)\). The number of length-\(m\)
words with fewer than \(pm\) zeros for \(p<1/2\) is at most
\(2^{mh(p)}\), by giving zero probability \(p\) and one probability
\(1-p\) at each digit. Every such word has probability at least
\(2^{-mh(p)}\).

Since \(B_{m+Tm}\ge sm+3Z-Tm\), no negative credit is possible
for \(T\le s\) on the remaining seeds. For \(s\le T\le1\), take
the whole window once with weight \(g=1/2\). The bound for
\(B_{m+Tm}/m\) from (2) is
\[
 s+3g f(0,T)-3T U(g)-T .
 \tag{3}
\]

For \(1\le T\le1.645\) choose
\[
  a=.366,\qquad w=.388,\qquad u=.0425 .
\]
Use the two intervals \([0,a),[a,T)\) with weight \(w\) each, and
every prefix \([0,i/20)\) for \(1\le i\le20\) with weight \(u\).
Then \(g_j=w+(21-i)u\) on the rounded interval
\([(i-1)/20,i/20)\), and \(g_j=w\) on \([1,T)\).
The intervals with endpoint \(a\) partition the whole trace segment,
so rounding that endpoint creates no coverage error. The other
rounding errors cost \(O(1/m)\) after division by \(m\).
Consequently \(B_{m+Tm}/m\) is at least
\[
 s-T+3\left[
 w(f(0,a)+f(a,T))-(T-1)U(w)
 +\sum_{i=1}^{20}\left(u f(0,i/20)-\frac{U(w+(21-i)u)}{20}\right)
 \right] -O(1/m).
 \tag{4}
\]

Both main expressions (3) and (4) are concave in \(T\) on their
respective ranges. In fact
\(F''(t)=-(\ln2)2^{1-1/t}/(t^3(1+2^{1-1/t})^2)<0\), and \(\theta\)
is affine. Every required \(\theta\) lies strictly between 0 and 1
as checked at the endpoints. Thus it suffices to verify the following
lower bounds for the main terms.

| Scaled time | Expression | Strict lower bound |
|---:|:---:|---:|
| .4994 | (3) | .449024 |
| 1 | (3) | .303425 |
| 1 | (4) | .221265 |
| 1.645 | (4) | .000152 |

There are only \(O(m)\) choices of terminal time, each with at most
22 windows. The total exceptions in Section 2 number
\(O(m2^{(1-5\cdot10^{-7})m})\), and the initial-entropy exceptions
also fit in the asserted power saving. This proves the theorem.

## 4. Verification and consequence for prescribed prefixes

Run [check_overlap.py](check_overlap.py) with Python 3 and assertions
enabled. It uses exact rational arithmetic. Its lower logarithm algorithm
starts from \(D=2^{112}\), \(k=\lfloor\log_2 x\rfloor\), and
\(u=\lfloor xD/2^k\rfloor\). At each of 64 iterations floor
\(u^2/D\) and, if the result is at least \(2D\), floor the quotient
by 2 and add 1 to the doubled exponent. This preserves
\(2^{k'}u'/D\le(2^k u/D)^2\) and \(u'\ge D\), giving a lower bound
by dividing the final exponent by \(2^{64}\). Negating the lower bound
for the reciprocal gives an upper bound. For powers \(2^r\), \(r\le0\),
the script bisects \([0,1]\) and checks the upper endpoint with the
lower logarithm. All displayed decisions use rational bounds.

The same argument applies to the prefix corollary in
[Section 4 of Team A's proof](../teams/A/window.md). For a prescribed
dyadic prefix of length \(D\le(1-\delta)m\), put \(k=m-D\) and
\(u=B_D\). Their conditioned projection gives (1) with the length
parameter \(k\), uniformly over the residue. The initial continuation
words still have multiplicity at most two. Hence the continuation credit
stays nonnegative from continuation times \(k\) through
\(k+\lfloor1.645 k\rfloor\) outside
\(O_\delta(2^{(1-10^{-7})k})\) seeds. If the prescribed prefix survived,
the survival fraction at every integer horizon from \(m\) through
\(m+\lfloor1.645 k\rfloor+u\) is therefore
\[
 1-\left((\sqrt5-1)/2\right)^{u+1}+O_\delta(2^{-10^{-7}k}).
\]
Indeed the starting credit \(u\) pays for the last \(u\) additional
tests even if all are odd, and the fair-walk comparison through
continuation time \(k\) is unchanged. If the prefix has already failed,
there are no survivors. This still leaves an exponential number of
seeds in each class. It does not address eventual survival at a fixed
integer seed.
