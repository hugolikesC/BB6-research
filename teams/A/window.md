# A shifted parity window for Antihydra

**Claim.** Let $H(x)=\lfloor3x/2\rfloor$, $e_i=H^i(x)\bmod2$ and $B_t=\sum_{i<t}(2-3e_i)$. For $X\ge2$, $m=\lfloor\log_2 X\rfloor$,

$$
\#\{x\in[1,X]\cap\mathbb Z:\ \exists t\in\mathbb Z,\ m<t\le2.58m,\ B_t(x)<0\}
= O(X^{1-10^{-7}}).
$$

This includes failures following earlier failures. It extends the [reviewed 2.34 argument](../../dynamics/horizon.md). The implied constant remains ineffective. The limiting survival proportions in each **fixed** dyadic class follow just as in that argument. This says nothing decisive about the single seed $8$.

A later [weighted overlap argument](../../dynamics/overlap.md) applies §§1–2 below to reach $2.645m$. [Conditioning on a common word](entropy.md) reuses §1 to get a credit margin through $2.72m$ and a bound on negative credits through $2.721m$. The shorter proof here is independent of both improvements.

The key change is to prove that most seeds still have at least $.5131m$ credit at $m+\lceil .35m\rceil$. We can then restart the test there, charging for the skipped digits in the projection length while counting word pairs only on the first $m$ digits. This needs a version of the projection lemma that works even at short times, where the leading term may vanish or fail to dominate.

## 1. An interval projection with no lower cutoff on the window ratio

Write $b=\log_2 3$ and $P_n(w)=\sum_{i<n}2^i3^{n-1-i}w_i$. Binary parity words of length $n$ are in bijection with seeds mod $2^n$. Indeed
$3^n x=2^n H^n(x)+P_n(e)$ and the first differing bit of two binary words gives the exact 2-adic valuation of their $P_n$ difference. For signed words with digits $-1,0,1$ the last differing digit similarly proves injectivity of $P_n$ mod $3^n$. Also $|P_n(w)|\le3^n-2^n$ for signed words.

Let $m\le n\le T\le3m$ be integers. Consider all signed words $c$ of length $n$ for which

$$
3^n d-P_n(c)\equiv0\pmod{2^T},\qquad |d|<2^{m+1}
$$

for some integer $d$. Fix $\eta>0$ and a positive integer $J$. For all sufficiently large $m$, uniformly in $n,T$ and all unions $I\subset[0,n)$ of at most $J$ integer intervals of total length $K$ with
$$b\max(K,n-m)\le T-m-\eta m,$$
restriction to the complement of $I$ is injective on these words. No minimum separation of intervals is needed.

**Proof.** Suppose two distinct words agree off $I$. Subtract their congruences, writing $D=d-d'$ and
$$
T_* =3^nD-P_n(c-c'),\qquad 2^T\mid T_*,\qquad |D|<2^{m+2}.
$$
$T_*\ne0$ by signed injectivity modulo $3^n$.

Adjoin the empty initial interval $[0,0)$ and merge intervals across all gaps shorter than $\lambda m$, where $\lambda=\eta/(2bJ)$. At most $J$ gaps were filled. The new total length $K'$ satisfies $bK'\le T-m-\eta m/2$. Use $[0,h_0)$ for the resulting initial interval, possibly empty. Write the other intervals in order as $[p_i,p_i+h_i)$. With $U_i=P_{h_i}((c-c')|_i)$, internally indexed from zero, write
$$
W_0=3^{n-h_0}(3^{h_0}D-U_0),\qquad
W_i=-2^{p_i}3^{n-p_i-h_i}U_i\quad(i>0).
$$
Then $\sum W_i=T_*$. Remove all zero coordinates, even $W_0$ if necessary. Each surviving $i>0$ has $0<|U_i|<2\cdot3^{h_i}$. Set $p_0=0$. Let $f$ be the first surviving index.

Use the rational $p$-adic Subspace Theorem in [Varjú, *Diophantine Analysis*, §1.3, Theorem 7](https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf#page=6). The height there is the integer sup norm. At infinity and 3 take the coordinate forms. At 2 replace the first coordinate form by the sum of all coordinates. All three systems are fixed bases once the dimension is fixed. Use $|p|_p=p^{-1}$. At infinity and 3 together each $i>0$ contributes at most $2^{p_i+1}3^{h_i}$, and index zero, if present, contributes at most $2^{m+3}3^{h_0}$. At 2 the sum contributes at most $2^{-T}$ and the other coordinates at most $2^{-p_i}$ each.

If $f=0$, the product over places and forms is therefore at most $2^{J+3+m-T}3^{K'}$. If $f>0$, the bound is $2^{J+p_f-T}3^{K''}$ with $K''$ the length of the surviving intervals only. Here $p_f$ **may exceed $m$**, so it is important to use $K''\le n-p_f$. In that case
$$
p_f+bK''\le p_f+b(n-p_f)\le m+b(n-m).
$$
If $p_f\le m$, use $K''\le K'$ directly. In every case the product is at most $2^{J+3-\eta m/2}$.

The integer sup norm $R$ is at most $2^{m+3}3^n\le2^{8m}$ for large $m$. The product is $\le R^{-\eta/32}$ eventually. In dimension one the product at $\infty,2,3$ for a nonzero integer is at least 1, already a contradiction. Otherwise the cited theorem applies. If failures occurred for unbounded $m$, pass to a subsequence with a fixed dimension and then a fixed nontrivial integer relation among the surviving entries. A single nonzero coefficient is impossible. For the rightmost nonzero coefficient $a_i$, necessarily $i>0$, all earlier terms are divisible by $3^{n-p_i+\lceil\lambda m\rceil}$, including the merged initial term if present. Thus $3^{h_i+\lceil\lambda m\rceil}\mid a_iU_i$, impossible for large $m$ by the bound on $U_i$. This proves the uniform assertion. $\square$

The extra $n-m$ in the maximum costs nothing below because the discarded set contains the whole block $[m,n)$. Its role is to protect the case $D=0$. For example, a proposed extension allowing $T=n=2m$ and only the last digit discarded would fail. Pick consecutive positive integers whose parities at step $n-1$ differ. Such a pair exists by parity bijectivity. Shift both by $2^{n-1}$ to flip both final bits and preserve the earlier bits. The two signed differences have the same $d=1$ (larger minus smaller) and agree except at the last bit. This concerns the congruence lemma, which bounds $d$ and does not bound the two seeds separately.

## 2. A collision bound after skipping digits

Set $n=m+d$, $r=T-n>0$, $Y=H^n(x)\bmod2^r$, and $C_y=\#\{1\le x\le X:Y=y\}$. For a real parameter $0<\theta\le1$ assume
$$
 b((1-\theta)m+d)\le T-m-\eta m .
$$
For fixed $\eta>0$, uniformly for these parameters and large $m$,
$$
 \sum_y C_y^2 \le 4\,2^{(2-F(\theta))m},\qquad
 F(\theta)=1-\theta\log_2(1+2^{1-1/\theta}).
$$

Indeed each ordered collision gives a signed difference $c$ of length $n$ satisfying the congruence above with seed difference in the required range. For fixed $c$, there are at most $4\cdot2^{m-w(c)}$ pairs, where $w$ counts nonzero positions **only in the first $m$ digits**. The first $m$ parities specify a seed mod $2^m$, with at most two positive representatives up to $X$.

Take every cyclic translate $L$ of a strip of $\ell=\lfloor\theta m\rfloor$ positions in the first $m$, counting rotations with multiplicity. Discard the rest of the first $m$ positions and all $d$ skipped positions. This is a union of at most two intervals. Without wrapping, the final omitted strip joins the skipped digits. With wrapping, only one interval of the first $m$ is omitted. The lemma gives injectivity of $c\mapsto c|_L$ with $\eta/2$ in place of $\eta$ since the rounding costs at most $b$. If $\ell=0$, at most one difference occurs and the bound follows directly. Otherwise every initial position occurs with frequency $\theta'=\ell/m$. Hölder applied to the geometric mean of $2^{-w_L(c)/\theta'}$ over rotations gives
$$
 \sum_c 2^{-w(c)}
 \le \prod_L\left(\sum_c 2^{-w_L(c)/\theta'}\right)^{1/m}
 \le (1+2^{1-1/\theta'})^\ell .
$$
Here $c$ ranges over distinct collision differences. A single retained coordinate has one zero and two possible nonzero signs. Since $F$ decreases (see §3), $F(\theta')\ge F(\theta)$. Multiplying by $4\cdot2^m$ proves the estimate. In particular a set of at most $2^{mG}$ values of $Y$ has at most $2\cdot2^{m(1-(F(\theta)-G)/2)}$ preimages, by Cauchy–Schwarz.

## 3. Two entropy estimates

Write $h$ for binary entropy in bits. At most $2^{rh(p)}$ binary words of length $r$ have at most $pr$ zeros for $0\le p\le1/2$, by giving zeros probability $p$ in the independent product measure (the case $p=0$ is immediate). These words also count starting residues mod $2^r$.

Take exact decimals $s=.4994$, $a=.35$, $v=.5131$, $\eta=.00001$ and $d=\lceil am\rceil$. At most $2\cdot 2^{m h((1+s)/3)}$ seeds have $B_m<sm$, with
$h((1+s)/3)<1-1.1\cdot10^{-7}$. Set them aside.

If $B_{m+d}<vm$, the next $d$ digits after $m$ have fewer than $(d+(v-s)m)/3$ zeros. Apply §2 with **zero skipped positions**, $T=m+d$ and $\theta=.77919$. We have $b(1-\theta)+2\eta<a$. The exponent per initial digit of the target set is bounded by
$$
 (d/m) h\left(\frac{1+(v-s)m/d}{3}\right)
 = a h\left(\frac{1+(v-s)/a}{3}\right)+o(1)
 < .32578+o(1),\qquad F(.77919)>.32580 .
$$
Hence the cost of setting aside these seeds also has a power saving larger than $10^{-7}$. For every remaining seed $B_m\ge sm$ and $B_{m+d}\ge vm$. In particular there is no failure during the skip since $d<sm$ for large $m$.

If $B_T<0$ after the skip, put $u=(T-m-d)/m$. Then $v<u\le1.23$ and the $um$ digits after $m+d$ contain fewer than $(u-v)m/3$ zeros. Apply §2 with $d$ skipped positions and
$$
 \theta(u)=1+a-(a+u)/b+\eta,\qquad
 G(u)=u h\left(\frac{1-v/u}{3}\right).
$$
This choice lies in $(0,1)$. The slack $T-m-b((1-\theta)m+d)$ equals $b\eta m-(b-1)(d-am)\ge\eta m$ eventually. The permitted values of $Y$ number at most $2^{mG(u)}$.

The smallest gap $F(\theta(u))-G(u)$ occurs at the right endpoint. In fact, putting $z=2^{1-1/\theta}$, the function $-F'(\theta)=\log_2(1+z)+z/(\theta(1+z))$ increases to $3/2$ at 1, since its derivative is $(\ln 2) z/(\theta^3(1+z)^2)>0$. Hence $(F\circ\theta)'(u)\le 3/(2b)<.95$. On the other hand, $p=(1-v/u)/3<1/5$ gives
$$
 G'(u)=-\tfrac13\log_2(p(1-p)^2)\ge\tfrac13\log_2(125/16)>.95 .
$$
At $u=1.23$ we have $\theta(u)<.35315$, $F(.35315)>.87385$ and $G(u)<.87373$. This leaves a uniform gap exceeding $.00012$.

Sum the Cauchy–Schwarz bound over $O(m)$ final times and add both excluded sets. All exponent losses from rounding and the time sum fit inside the strict margins, and $2^m\le X$. This proves the claim. $\square$

## 4. Uniformity for a growing prescribed prefix

**Corollary.** Fix $0<\delta\le1$. For every integer $0\le D\le(1-\delta)m$ and every class modulo $2^D$, set $k=m-D$ and $u=B_D$, which is constant in the class. A class whose prescribed prefix has already failed has zero survivors. In every other class, put $W=m+\lfloor1.58k\rfloor$. The fraction of positive seeds up to $X$ in that class surviving through any integer horizon **between $m$ and $W+u$, inclusive**, is
$$
 1-\rho^{u+1}+O_\delta(2^{-10^{-7}k}),\qquad \rho=(\sqrt 5-1)/2 .
$$
Both the residue and $D$ may change with $X$. For a fixed prefix this also gives the survival proportion through $\lfloor2.58m\rfloor$ with a power saving by applying the global exceptional-set bound for the last $O(D)$ times if necessary. Uniformity up to the full $2.58m$ for **every** growing prefix is not asserted.

**Projection after conditioning.** Write the seeds in the class as $x=x_0+2^D j$ with $1\le x_0\le2^D$ and $j=0,1,\ldots,N-1$. Then
$$
 2^k-1\le N<2^{k+1}+1,\qquad H^D(x)=H^D(x_0)+3^D j .
$$
In particular $N\le2^{k+1}$. Each length-$k$ continuation word occurs at most twice because $3^D$ is odd. For a collision at continuation index $n$ modulo $2^{T-n}$, the congruence in §1 has $3^{D+n}d$ in place of $3^nd$, where $d=j-j'$ satisfies $|d|<2^{k+1}$. In §§1–3 replace the size parameter $m$ by $k$ throughout. In §1 the only change to the coordinates is an extra $3^D$ multiplying the seed-difference contribution inside $W_0$. **When $h_0>0$ one cannot simply cancel that factor at 3**, since the contribution $U_0$ from the initial digits need not be divisible by it.

Instead, treat the distance between the seed term and the first discarded interval beginning at $p$ as **$D+p$** in the merging rule. When this is at least $\lambda k$, leave the seed term on its own. Its absolute values at infinity and 3 together then contribute just the absolute seed-difference bound. Its divisibility by $3^{n+D}$ gives the required separation from the first ordinary interval, even at $p=0$. When $D+p<\lambda k$, merge as in §1 and charge the extra $D$ as well as the gap $p$. The joint contribution at infinity and 3 of this coordinate is at most $2^{k+3}3^{D+h_0}$, and the added length $D+p$ is within the original gap budget. Other gaps are unchanged. Omitting zero coordinates again only helps. The height bound becomes $2^{8k+bD}\le 2^{(8+b/\delta)k}$, so one can use the fixed exponent $\eta/(4(8+b/\delta))$ in the Subspace Theorem. All forms remain fixed. The case where the first surviving term is an ordinary interval uses exactly the old $p_f$ estimate. This proves the needed projection uniformly and hence the exceptional-set bound $O_\delta(2^{(1-10^{-7})k})$ for negative **continuation** credit between continuation times $k+1$ and $W-D$.

**Stopping and the rate.** A failure after $m$ but by $W$ implies negative continuation credit there since $u\ge0$. If it occurs at $W+j$ for $1\le j\le u$, continuation credit at $W$ must already have been negative, since each step loses at most one. Dividing the exceptional count by $N$ gives the stated error.

For the first $k$ continuation steps compare to a fair walk started at $u$. Over the first $l=\lfloor k/2\rfloor$ steps, each word has either $\lfloor N/2^l\rfloor$ or $\lceil N/2^l\rceil$ representatives by the odd coefficient and the parity bijection. Every event on that prefix therefore has probability within $2^l/N$ of fair. A first failure at continuation step $t$ needs fewer than $t/3$ zeros, with fair probability at most $2^{-t(1-h(1/3))}$. Summing for $t>l$ gives an exponentially smaller error since $h(1/3)<.92$. Up to step $k$, the same tail in the class costs at most $2\cdot2^k/N$ times this bound by counting compatible length-$k$ words. Finally the fair walk ever fails with probability $\rho^{u+1}$ by the first-descent argument in [the original note](../../dynamics/horizon.md). The estimates are uniform even when $u$ varies. $\square$

As a check on the endpoints, a prefix of $D$ even steps has $u=2D$. Its horizon here is $\lfloor2.58m+.42D\rfloor$. A prefix returning exactly to balance gets no extra time. The requirement $k\ge \delta m$ keeps every such class exponentially large.

## Reproducibility and limits

[check_bounds.py](check_bounds.py) verifies the numerical comparisons for this proof and the original table by directed integer squaring. At each binary-log step the current fixed-point mantissa is squared and rounded down. Dividing it by two when needed records the next binary digit, preserving a lower bound. Negating the lower bound for the reciprocal gives an upper bound. The code bounds the non-rational power in $F$ by checking its logarithm in the safe direction. No decimal approximation of a logarithm is trusted.

[test_classes.py](test_classes.py) checks the affine identity after the prefix, conditional collisions, the frequency estimates and the extra-time implication.

[The separate quantitative proof](scales.md) bounds the number of dyadic blocks of lengths where the estimate with an explicit factor 6 can fail.

This is a written proof using the external Subspace Theorem. Neither a finite enumeration of parity words nor the numerical certificate proves that theorem, supplies an effective starting size, or yields an infinite-time survival law.
