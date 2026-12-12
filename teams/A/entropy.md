# A 2.72 window by conditioning on a common word

The [signed-difference argument](../../dynamics/horizon.md) bounds the number of collisions. The [shifted projection](window.md) permits gaps, and the [overlapping-window proof](../../dynamics/overlap.md) uses different costs on different bits. Here we apply the projection several times to **one distribution**. When two samples with a common output rarely disagree on an input bit, that output already tells us something about the bit. We can charge for that information, expose a block of input bits, and repeat on the rest.

## 1. Result

Let $H(x)=\lfloor 3x/2\rfloor$, $e_i(x)=H^i(x)\bmod 2$, $B_t=\sum_{i<t}(2-3e_i)$, $X\ge2$ and $m=\lfloor\log_2 X\rfloor$. Then

$$
 \#\{x\in[1,X]\cap\mathbb Z:\ \exists t\in\mathbb Z,\quad m<t\le2.72m,\quad B_t(x)<0\}
 = O(X^{1-10^{-7}}).
$$

This counts seeds with one or more negative credits in the indicated range, including credits after an earlier failure. The proof gives a positive credit margin through $2.72m$ and extends the count of negative credits to $2.721m$ by allowing that margin to be spent. The argument gives no conclusion for seed 8. The cutoff remains ineffective.

**Stronger conditional statement.** Fix $0<\delta\le1$. In any class prescribing $D\le(1-\delta)m$ initial parities, put $k=m-D$ and $u=B_D$. If this prefix survives, the number of seeds with negative credit at some integer time
$$
 m<t\le m+\lfloor1.72k\rfloor+u
$$
is at most $6\cdot2^{(1-10^{-7})k}$ for all sufficiently large $k$, uniformly for the class and $D$. The same bound holds with $1.721$ in place of $1.72$. The survival fraction at every integer horizon from $m$ through the longer endpoint is
$$
 1-\rho^{u+1}+O_\delta(2^{-10^{-7}k}),\qquad \rho=(\sqrt5-1)/2.
$$
A previously failed prefix has no survivors. For $D\le k$ the count with factor 6 holds outside fewer than $10^{970}$ dyadic blocks $[2^j,2^{j+1})$ of lengths $k$. Section 6 gives the explicit but very large count of blocks. Their locations are unknown.

The proof uses Shannon entropy, written $\mathcal H$ in bits, and the rational $p$-adic Subspace Theorem through the projection in §2. Section 6 uses a separate quantitative version. All decimal parameters below are exact. The constant checks use [rational arithmetic](check_entropy.py). This is a written argument.

## 2. The only arithmetic input

Prescribe the initial $D$ parities, allowing $D=0$. Continue at $H^D(x)$. The class consists of $x=x_0+2^D j$ for consecutive $j$ starting at zero, with $1\le x_0\le2^D$. Thus $H^D(x)=H^D(x_0)+3^D j$. There are at most $2^{k+1}$ choices of $j$, and the first $k$ continuation parities, denoted by the word $V$, have multiplicity at most two. This follows from parity coding and the odd multiplier.

For an interval $[a,b)$ with $0\le a<b\le2$, take the later word $Y$ of continuation digits in
$$
 [n,T)=[k+\lfloor ak\rfloor,\ k+\lfloor bk\rfloor).
$$
For two seeds in the class that agree on $Y$, let $c$ be their signed parity difference on the first $n$ continuation digits. The equality of $Y$ means equality modulo $2^{T-n}$ of the iterates at index $n$. Hence
$$
 3^{n+D}(j-j')-P_n(c)\equiv0\pmod{2^T},\qquad
 P_n(c)=\sum_{i<n}2^i3^{n-1-i}c_i .
$$

Set $\beta=\log_2 3$, $\beta_0=1.584963>\beta$, $\varepsilon=10^{-5}$, $r=b/\beta_0-a-\varepsilon$ and $e=\lfloor rk\rfloor$. We use only intervals with $0<r<1$. Discard all the skipped digits $[k,n)$ and any $e$ of the first $k$ positions, provided the discarded positions form at most 35 intervals. The following holds for all sufficiently large $k$, uniformly over the prescribed bits and the choice of intervals.

> Among all the signed differences just defined, the retained coordinates determine the entire difference.

Indeed the discarded length is $K=\lfloor ak\rfloor+e\ge n-k$ and
$$
 \beta K\le bk-\beta\varepsilon k\le T-k-k/80000
$$
for $k\ge10^8$. Apply [the interval projection and its conditioned version](window.md#1-an-interval-projection-with-no-lower-cutoff-on-the-window-ratio), §§1 and 4, with $J=35$ and fixed slack $1/80000$. The absolute height has the allowed bound because $k\ge\delta m$. The resulting map is injective even across pairs with different common outputs. This last point matters when bounding an **unconditional** entropy of differences.

## 3. Two estimates with the same disagreement parameter

Fix an arbitrary distribution on seeds in the class. The proof later takes it uniform on a set of putative failures. Some positions of $V$ have been exposed. Let $Z$ give their values and let $W$ be the remaining word of length $L$. The set of exposed positions is deterministic, even though the values are random. Write
$$
 A=\mathcal H(Y\mid Z)+2\big(L-\mathcal H(W\mid Z)\big).
$$
Initially $L=k$, $W=V$ and $Z$ is empty.

Draw $(Z,Y)$ from its actual law. Conditional on these values, draw **two independent seeds** with that conditional law. Write $W,W'$ for their unexposed bits and $C=W-W'$ for the signed difference. On coordinate $j$ put
$$
 p_j=\Pr(W_j=1\mid Y,Z),\quad
 d_j=\Pr(W_j\ne W'_j)=\mathbb E[2p_j(1-p_j)],\quad
 d=L^{-1}\sum_jd_j\le1/2 .
$$
All positions outside $W$ in the first $k$ digits agree in this pair. Let $h$ denote binary entropy with $h(0)=h(1)=0$.

### 3.1. A large disagreement helps the projection

The two copies are independent conditional on $(Y,Z)$. Entropy of $Y$ given both copies and $Z$ is at most entropy given just one copy and $Z$. Applying the chain rule to $(W,W',Y)$ given $Z$ gives
$$
 \mathcal H(W,W'\mid Z)\ge 2\mathcal H(W\mid Z)-\mathcal H(Y\mid Z).
$$
Equivalently, the conditional mutual information of the copies is at most $\mathcal H(Y\mid Z)$. This needs no determinism of $Y$ given $V$.

Discard any cyclic block of $e$ of the $L$ unexposed positions, in their original order. We will have $L>e$ and at most 35 discarded intervals including the skipped digits. By §2, $C$ is determined by its remaining entries, since the exposed differences are already zero. Each retained entry has entropy at most $h(d_j)+d_j$. Averaging over all cyclic blocks and using concavity gives
$$
 \mathcal H(C)\le (L-e)\big(h(d)+d\big).
$$
Given the difference, the pair of bits at a position has at most two possibilities if the difference is zero, and one otherwise. Thus
$$
 \mathcal H(W,W'\mid Z)\le \mathcal H(C)+L(1-d).
$$
Combining gives the first estimate
$$
 \boxed{ A\ge L(1-h(d))+e(h(d)+d). }\tag{1}
$$

### 3.2. A small disagreement pays for exposure

Use the decreasing convex polynomial on $[0,1/2]$
$$
 P(v)=1.44269\sum_{j=1}^{6}\frac{(1-2v)^j}{2j(2j-1)} .
$$
For $0\le p\le1$, the even power series of $1-h((1+s)/2)$ at $s=0$ gives
$$
 1-h(p)=\frac1{\ln 2}\sum_{j\ge1}\frac{(1-2p)^{2j}}{2j(2j-1)}
 \ \ge\ P(2p(1-p)).
$$
One obtains the series by integrating the series of $\tfrac12\ln((1+s)/(1-s))$, then taking endpoint limits. The checker proves $1.44269<1/\ln2$. Hence $0\le P\le1$ and Jensen gives $1-\mathcal H(W_j\mid Y,Z)\ge P(d_j)$.

For any desired block length $l\le L$ choose a cyclic block $R$ of $l$ unexposed positions with mean $d_j$ at most $d$, by averaging. For $l=0$ take the empty block. Expose these bits as part of the new conditioning variable. Write $A'$ for the same expression on the remaining $L-l$ positions. By the entropy chain rule,
$$
 A-A'=2l-\mathcal H(W_R\mid Z)-\mathcal H(W_R\mid Y,Z)
 \ \ge\ \sum_{j\in R} P(d_j)\ \ge\ l P(d).
 \tag{2}
$$
The chosen block depends on the distribution, never on particular observed values. At the next stage redraw the conditional copies. There is no requirement that the two copies at the preceding stage agreed on $R$.

### 3.3. Geometry of the discarded positions

View the $k$ positions on a circle. After $i$ exposures the known set has at most $i$ circular components. Indeed an arc of the remaining positions is obtained by traversing an arc of the original circle and ignoring the known positions in it. Adjoining the selected positions to the known set creates at most one additional component. An arc of unexposed positions by itself then has at most $i+1$ circular components. Cutting the circle and appending the skipped tail costs at most two more intervals. We use (1) at stages $0\le i\le32$, giving $i+3\le35$. Known bits inside an arc **stay retained** in §2, at no cost in the count $e$.

## 4. A finite recursion

For each of the 19 intervals in §5 define
$$
 \tau_i=r+(1-r)i/64,\qquad
 s_i=r/\tau_i,\qquad L_i=\lceil s_i k\rceil,\qquad 0\le i\le32.
$$
Then $s_0=1$, $L_i>e$ and the $i$th exposure has length $L_i-L_{i+1}$. Define
$$
 G(\tau,v)=1+\tau v-(1-\tau)h(v),\qquad
 F(t)=1-t\log_2(1+2^{1-1/t}).
$$
The minimum of $G(\tau,\cdot)$ on $[0,1/2]$ is $F(1-\tau)$, by setting the derivative to zero at $v=1/(1+2^{\tau/(1-\tau)})$. Formula (1) gives
$$
 A_i\ge k s_i G(\tau_i,d)-3/2 .
$$
Indeed the coefficient $1-h(d)$ is nonnegative, and rounding $e$ down costs at most $h(d)+d\le3/2$.

Compute lower bounds $a_i$ backwards. The baseline $s_i F(1-\tau_i)$ is always available and is the only choice at $i=32$. At any earlier stage, for a rational cut $0<v\le1/2$ with $(1-\tau_i)\log_2((1-v)/v)\le\tau_i$, the following is another valid choice
$$
 \min\left\{s_iG(\tau_i,v),\quad a_{i+1}+(s_i-s_{i+1})P(v)\right\}.
 \tag{3}
$$
For $d\ge v$, $G(\tau_i,d)\ge G(\tau_i,v)$ by convexity and the derivative condition. For $d<v$, use (2) and $P(d)\ge P(v)$. Rounding the length of the exposure loses at most 1. Therefore for the maximum of any such certified choices, or any lower bound on it,
$$
 A_i\ge k a_i-(32-i+3/2).
$$
This is backward induction over all possible exposure histories. It follows that
$$
 \mathcal H(Y)\ge k a_0 - 2\big(k-\mathcal H(V)\big)-33.5.
 \tag{4}
$$

The [checker](check_entropy.py) searches for cuts of denominator $2^{21}$ by bisection. It checks the derivative condition before using each cut. It rounds the baseline and each of the two entries of (3) in the safe direction and rounds each output down to a multiple of $10^{-12}$. A missed optimum could weaken a bound. It cannot certify an invalid one. The logarithmic enclosure is [directed binary squaring](check_bounds.py), as in [the earlier proof](window.md#reproducibility-and-limits).

## 5. Credit for every terminal time

Work from now on with $k\ge10^8$ where §2 applies. Define the continuation credit $B^*_j=B_{D+j}-B_D$. First discard all seeds with $B^*_k<sk$, $s=.4994$. There are at most
$$
 2\cdot 2^{k h((1+s)/3)} \le 2\cdot2^{(1-1.1\cdot10^{-7})k}
$$
by the multiplicity bound and binary word counting.

Fix $q\in\{1,\ldots,Q\}$, $Q=\lfloor1.72k\rfloor$. Suppose more than $2\cdot2^{(1-\varepsilon)k}$ remaining seeds have $B^*_{k+q}<.00115k$. Take the uniform distribution on that set. Since each $V$ occurs at most twice, $\mathcal H(V)\ge (1-\varepsilon)k$. Hence every interval in the next table has
$$
 \frac{\mathcal H(Y)}{k}\ \ge\ c(a,b):=\frac{\text{table entry}}{10000}-.000024
$$
by (4). Here $2\varepsilon+33.5/k<.000024$. The table entries themselves are lower bounds for $10000a_0$ from §4. These bounds apply to the same distribution even when an interval extends beyond time $k+q$.

| Endpoints $b$ of $[0,b)$ in order | Lower bounds for $10000a_0$ in order | $100g$ in order |
|---|---|---|
| .20, .25, .30, .35, .40, .45 | 1892, 2365, 2837, 3308, 3777, 4242 | 125, 124, 123, 120, 115, 109 |
| .50, .55, .60, .65, .70, .75 | 4702, 5156, 5603, 6041, 6469, 6884 | 102, 95, 87, 80, 73, 67 |
| .80, .85, .90, .95, 1 | 7285, 7670, 8036, 8380, 8701 | 61, 56, 51, 47, 42 |
| Two additional intervals $[0,.44)$ and $[.44,1.72)$ | 4149, 8836 | 39 on the final segment $[1,1.72)$ |

**Cost inequality.** Put $U(g)=g\log_2(1+2^{-1/g})$. For a bit with probability $p$ of zero and any $g>0$,
$$
 p\ge g h(p)-U(g).
$$
Indeed $g h(p)-p$ is concave and attains its maximum $U(g)$ at $p=1/(1+2^{1/g})$. Write $Z_q$ for the number of zeros from continuation index $k$ through $k+q-1$. Give each of a collection of words a positive weight, and let $g_j$ be the total weight covering bit $j$ of this segment. Entropy of each word is at most the sum of its individual bit entropies. Summing gives
$$
 \mathbb E Z_q\ge \sum_I w_I\mathcal H(Y_I)-\sum_{j<q}U(g_j).
 \tag{5}
$$
This is the entropy version of the cost allocation in [overlap.md](../../dynamics/overlap.md#2-simultaneous-lower-bounds-for-bit-costs).

**Shortening a word.** Put $g_*=.39$. Removing $h_0$ terminal bits of a word costs at most $h_0$ units of entropy. When they were covered only with weight $g_*$, the resulting bound on $\mathbb E B^*_{k+q}\ge sk+3\mathbb E Z_q-q$ improves by at least
$$
 h_0(1+3U(g_*)-3g_*)\ge0 .
$$
Indeed $1/g_*<3$ and $1+3g_*\log_2(9/8)>3g_*$. This comparison concerns the **lower bounds** from (5). It requires no monotonicity of actual credit.

* If $q\le k$, start with $[0,1)$ of weight $g_*$ and shorten it to $q$ bits. The normalized lower bound is at least $s-1+3(g_*c(0,1)-U(g_*))>.25368$.
* If $k\le q\le Q$, let $t_1,\ldots,t_{17}$ be the 17 increasing prefix endpoints in the table, $t_0=0$, $t_{18}=1.72$. Take $g_1,\ldots,g_{18}$ from the right column, dividing by 100. Give the prefix up to $t_i$ weight $g_i-g_{i+1}$ for $i\le17$. Give each of the two extra intervals weight $g_{18}=g_*$. These two intervals meet exactly at $\lfloor.44 k\rfloor$ after rounding. Shorten the second one by $Q-q$ bits. Before shortening, the total weight on the rounded segment $[t_{i-1},t_i)$ is $g_i$. Since $U$ increases and the $g_i$ decrease, rounding the endpoints down cannot increase the total penalty. This follows by summation by parts, with $U(g_{19})$ interpreted as zero. The checker verifies
$$
 \sum_I w_I c(I)=.99874964,\qquad
 \sum_{i=1}^{18}(t_i-t_{i-1}) U(g_i)<.5914995.
$$
  Thus the lower bound on $\mathbb E B^*_{k+q}/k$ exceeds $s-1.72+3(.99874964-.5914995)>.00115$.

Either result contradicts the assumed upper bound throughout the selected set. After summing over $q$ and adding the initially discarded seeds the count is at most
$$
 2\cdot2^{(1-1.1\cdot10^{-7})k}
 +4k\cdot2^{(1-10^{-5})k}
 \le 6\cdot 2^{(1-10^{-7})k}.
$$
The ratio $\log_2(4k)/k$ decreases on this range and the inequality holds at $10^8$. Outside this set the continuation credit stays at least $.00115k$ from $k+1$ through $k+Q$. Since $\lfloor1.721k\rfloor-Q\le.001k+1\le.00115k$, this covers the longer endpoint. Starting credit $u\ge0$ pays for the final $u$ extra tests since each loses at most one. The first $k$ continuation steps have the fair-walk approximation proved in [§4 of the shifted-window argument](window.md#4-uniformity-for-a-growing-prescribed-prefix). Dividing the count by the class size, which is at least $2^k-1$, proves the stated survival fraction. Taking $D=0$ proves the unconditional estimate. $\square$

## 6. Explicit count of exceptional blocks

For $D\le k$ use the proof in [scales.md](scales.md) with 35 intervals instead of two. The details below specify every change of constants. Take $k\ge10^8$. Coalesce consecutive discarded positions, merging the first interval with the seed coordinate only when $D=0$ and the interval starts at 0. Distinct surviving coordinates have strictly decreasing 3-adic valuations in order. Hence they have no vanishing nonempty subsum. Their number $d'$ is at most 36. The product estimate for the forms of [scales.md, §1](scales.md#1-projection-failures-have-no-vanishing-subsums) now gives
$$
 \sum_{v,i} A_{iv}\le38/k-1/80000 .
$$
Here $A_{iv}$ denotes the normalized log of a form in that proof. The constant 38 allows 3 for the seed and 1 per ordinary interval. A first surviving interval starting after $k$ still uses the bound on $n-k$. For dimension one this is impossible by the product formula.

Round the differences $A_{iv}-A_{1v}$ upward on a grid of step $1/M$, $M=20\,000\,000$. Keep the centering, divisor 30 and parameter $\mathcal Q=2^{30k}$ of that proof. For $2\le d'\le36$ the normalized log of the twisted height is bounded by
$$
 \frac{38/k-1/80000+3(d'-1)/M}{d'} < -30/N,\qquad N=200\,000\,000 .
$$
The rounded ranges at each place still have length at most 10, so the weights have zero local sums and total of local maxima at most 1. With exponent $1/N$, $\mathcal Q>(d')^N$. All the forms are coordinates or their sum. Thus [Evertse and Ferretti, Theorem 1.2 and (1.7)](https://arxiv.org/pdf/1008.2340#page=5) apply, and the exceptional subspace is excluded by the nonvanishing property. An interval has multiplicative width at most $N\ln(6d')<2^{31}$ in $k$, so it meets at most 32 dyadic blocks. Also $\ln(6d'N)<36$. Including the initial blocks below $10^8$, the count is bounded by
$$
 27+32\sum_{d'=2}^{36}(20M+1)^{3(d'-1)}
 \cdot10^5\,2^{2d'}(d')^{10}N^2\,36
 <10^{970}.
$$
Every failure of the projection, regardless of the conditioning history, has been counted via a dimension and one rounded array. The 19 intervals of §5 need no further union bound on the number of blocks.

## 7. Checks and limits

Run the following from the repository root with assertions enabled.

~~~sh
python3 -B teams/A/check_entropy.py
python3 -B teams/A/test_entropy.py
~~~

[check_entropy.py](check_entropy.py) verifies the arithmetic of the 19 bounds, both credit inequalities, the exceptional block count and the four earlier [overlap comparisons](../../dynamics/overlap.md#3-a-choice-of-weights). [test_entropy.py](test_entropy.py) checks small conditional laws, including repeated initial words, biased subsets and failures of injectivity on small inputs. It checks the entropy inequalities only after testing the corresponding finite projection. These tests cannot establish the projection at unbounded lengths. The external theorem, the argument for all erasure shapes and the conditioning proof are mathematical dependencies. No asymptotic statement here decides a particular seed.
