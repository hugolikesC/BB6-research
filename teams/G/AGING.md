# The leading 3,048 bits for line 295

This argument bounds the cumulative error in the queue sum from the 3,072-output anchor, even if the writer subsequently reads arbitrarily large entries. It uses the position of each queued entry. It also gives a second route to the exact bit lengths in [SIZE.md](SIZE.md). The timing conclusion still uses the separate [clock estimate](COST.md).

## Window on every future gate

For a queue state $s=(n,Q,x)$ with oldest entry first, write $\ell=|Q|$, $S=\sum Q$, $r=B_{n+1}+x$ and

$$
 D=2^\ell,\qquad W=\sum_{i=0}^{\ell-1}2^{\ell-1-i}Q_i.
$$

The normalized weight of the oldest entry in $2W/D$ is one. Dropping that entry doubles every remaining normalized weight. Define

$$
 A=D(r+\ell+100)+2W,\quad V=A+1024S,\quad
 p=2+[x=B_n+1],\quad J=32pV .
$$

Here $A$ is **local** to this proof and denotes the charge of the current queue. The past-entry sum in [SIZE.md](SIZE.md) does not enter this estimate. For integers $u,w$, our window is

$$
 D\ge32768,\qquad Du+J\le DS,\qquad DS+J\le Dw. \tag{1}
$$

In every complete row of [the queue table](BRIDGE.md) let $m=2^{\text{row bits}}$, so the multiplier is $2,8$ or $64$. Put $a=D'/D$ for the capacity ratio and use primes at the next state. We prove that the window at $(u,w)$ implies the window at $(mu,mw)$.

The row estimates are

$$
\begin{aligned}
 &a\ge1,\qquad 4p'\le3ap,\\
 &S'\le m(S+4r),\qquad mS\le S'+4mr+v,\qquad Dv\le2W,\\
 &A'\le m(A+8D)+32S'.
\end{aligned} \tag{2}
$$

Use $v=0$ except at a permanent take, where $v$ is the old front. There $a=1$, $p=3$ and $p'=2$ because the new register is at least $B_n+3$. Every other row has $a\ge2$, so $p'\le3$ and $p\ge2$ suffice.

For the sum bounds, put $b=B_n$, $b_-=B_{n-1}$ and let $f$ denote the old front. The exact signed errors, computed from the six rows, are as follows.

| Row | $m$ | $S'-mS$ |
|---|---:|---:|
| Up | 2 | $x-1$ |
| Take | 2 | $B_{n+2}-f$ |
| Pair | 8 | $2b+b_-+3x-4$ |
| Small | 8 | $2b+b_- -4f$ |
| Middle | 8 | $b_- -2f$ |
| Large | 64 | $b_- -14b-8f-22$ |

In particular $B_{n+2}\le2r$ at a take or a test, $f<2 B_{n+2}$ at a successful test, and $b_-\le b\le r$. These give the second line of (2). The bound on $Dv$ follows from the oldest summand of $2W$.

For rows without a permanent take, the register $r$ grows by at most three and the length by at most four. Incrementing the front adds $D$ to $2W$. Appending the output list $E$ then multiplies the old $W$ by $a=2^{|E|}\le m$ and adds $W(E)\le16\sum E\le16S'$. This proves the last bound in (2). For a take, write $Q=f::R$ and $E=[u_0]$. Then $2W=Df+2W(R)$, $2W'=4W(R)+2u_0$, $D'=D$ and $r'=r+f+2$. The released $Df$ pays for the change in $r$.

Now $5(8D+4224r)\le A$ since $D\ge32768$. Applying (2),

$$
 5V'\le5m\big(A+8D+1056(S+4r)\big)\le6mV .
$$

Combining with the inequality on $p'$ gives $20p'V'\le18ampV$. In particular

$$
 J'+4amA\le amJ
$$

because $p\ge2$. The second line of (2) gives $D|S'-mS|\le 4mA$. Multiplication by $a$ and addition of the budget inequality prove (1) at $(mu,mw)$. This induction makes no assumption about the number of remaining rows.

At the gate, [the score formula](SIZE.md) implies $|\sigma-16S|\le4(r+\ell+100)$. Since $D(r+\ell+100)\le J$, the same window gives $16u\le \sigma\le16w$.

## Actual initial data and rounding

After 1,546 complete rows and 3,072 emissions, the exact state has $n=14$, $x=1272$, $\ell=3069$, $r=3854$, $p=2$ and $S=q$, the 4,604-bit [formal anchor sum](writer/Definitions.lean). Directly folding the oldest-first entries by $W\gets 2W+v$ gives $W\le2^{4606}$. Hence $J\le D\,2^{1553}$. Take

$$
 u=q-2^{1553},\qquad w=q+2^{1553}.
$$

The row ledger gives $2e+14+4=2(3072)+3069+1$, so $e=4598$ bits have been accumulated. Let $G$ be the total exponent from [SIZE.md](SIZE.md) and $h=G-4598$. With $X$ the final queue sum, the window proves

$$
 2^h u\le X\le 2^h w,\qquad 16\cdot2^h u\le \sigma\le16\cdot2^h w.
$$

Both endpoints $16u,16w$ have exactly 4,608 bits and both give the same integer on division by $2^{1560}$ and rounding down. Thus the score has $G+10$ bits, and its first 3,048 bits are exactly $\lfloor q/2^{1556}\rfloor$.

For elapsed time $T$ including the transition into Z, [COST.md](COST.md) bounds $|3T-3200X^2|$ by $M^4(X+M)$ in the notation of [SIZE.md](SIZE.md). Here $h>M$, $M^4<2^{0.001M}$ and $X<2^{h+4604}$, so $M^4(X+M)<2^{2h}$. Consequently

$$
 \frac{3200u^2-1}{3} < 2^{-2h}T < \frac{3200w^2+1}{3}.
$$

The time endpoints lie in $[2^{9217},2^{9218})$ and give the same integer on division by $2^{6170}$ and rounding down. Thus the time has $2G+22$ bits and the first 3,048 are fixed. [aging.py](aging.py) computes both blocks by exact integer arithmetic. [test_extent.py](test_extent.py) compares the first 2,048 bits of each with the independent shorter-anchor estimates.

## Verification

`python3 aging.py` regenerates the anchor, prints both 762-digit hexadecimal prefixes and checks 2,100 individual rows, including length 14 just below the threshold, length 15 at the threshold and extreme head and tail weights. [Aging.lean](gscore/Aging.lean), [Discount.lean](gscore/Discount.lean), [Leading.lean](gscore/Leading.lean) and [Digits.lean](gscore/Digits.lean) contain the formal score argument. See [the verification status](RESULT.md) for the checks completed so far.
