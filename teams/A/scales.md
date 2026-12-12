# How many scales can escape the signed projection?

This is a second proof for the particular projections in [the 2.58 window](window.md). It makes one part of the ineffective cutoff quantitative. Team E's [quantitative analysis of copies](../E/quantitative.md) suggested checking the interval version of the external theorem here. I checked its dimension condition and the shape of its exceptional space against [Evertse and Ferretti, Theorem 1.2 and (1.7), pp. 515–516](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4) and the [authors' preprint](https://arxiv.org/pdf/1008.2340#page=5). Their interval theorem applies directly to the forms in this problem.

**Result.** There are fewer than $10^{73}$ exceptional dyadic blocks $[2^j,2^{j+1})$ of **integer lengths** $k$, $j\ge0$. Outside them the following bound holds simultaneously for all allowed data. Write $m=\lfloor\log_2 X\rfloor$. Prescribe $0\le D\le m/2$ initial parity bits, set $k=m-D\ge1$, and suppose the prefix survives with credit $u$. Of the seeds up to $X$ with that prefix, at most
$$
 6\cdot 2^{(1-10^{-7})k}
$$
have negative credit at **any** integer time $m<t\le m+\lfloor1.58k\rfloor+u$. In particular $D=0$ gives the explicit factor 6 at horizon $2.58m$. The exceptional blocks are shared by all $D$ and all prefixes. The bound controls how many blocks can be bad. It does not locate them, give a last bad length or single out any seed.

## 1. Projection failures have no vanishing subsums

Let $k\ge10^7$, $0\le D\le k$, $k\le n\le T\le3k$ and $b=\log_2 3$. Consider the signed words satisfying
$$
 3^{n+D}d-P_n(c)\equiv0 \pmod{2^T},\qquad |d|<2^{k+1}.
$$
Take a union of at most **two** discarded intervals of total length $K$, with
$$
 b\max(K,n-k)\le T-k-k/80000 .
$$
A failed projection gives two distinct such words agreeing elsewhere. Subtract their congruences. As in [§1 of the shifted proof](window.md), use the seed coordinate $3^{n+D}(d-d')$ and the interval coordinates
$$
 -2^{p_i}3^{n-p_i-h_i} U_i,\qquad
 U_i=P_{h_i}((c-c')|_i),\qquad |U_i|<2\cdot3^{h_i}.
$$
The sum is divisible by $2^T$ and nonzero by signed injectivity modulo $3^n$.

Coalesce touching intervals. If the first interval starts at 0 **and** $D=0$, add that term to the seed coordinate. Do no other merging. Discard zero coordinates and order the survivors $W_1,\ldots,W_r$ as before. For an ordinary interval the 3-adic valuation is between $n-p_i-h_i$ and $n-p_i$, inclusive, since $3^{h_i+1}>|U_i|$. Thus the valuations strictly decrease from left to right. The seed, when separate and nonzero, has valuation at least $n+D$, strictly greater than the next. When merged with an initial interval of length $h$, its valuation is at least $n-h$, again strictly greater than the next. This remains true after discarding any zero entries. Consequently **every nonempty subsum is nonzero** by its unique term of smallest valuation. A one-digit separation suffices here.

Use the coordinate forms at infinity and 3, and at 2 replace the first coordinate by the sum. Write $A_{iv}=k^{-1}\log_2 |L_i^{(v)}(W)|_v$ for these $3r$ values. All forms evaluate to nonzero integers bounded in magnitude by $2^{k+3}3^{n+D}\le2^{10k}$, including the sum. Thus $0\le A_{i\infty}\le10$ and $-10\le A_{iv}\le0$ at the finite places.

The product calculation in [window.md](window.md) now has **no** cost for filling gaps. A separate seed contributes at most $2^{k+2}$ across infinity and 3, since $3^{n+D}$ cancels. A merged seed contributes at most $2^{k+3}3^h$ there. Each ordinary term contributes at most $2^{p_i+1}3^{h_i}$, with $2^{-p_i}$ recovered at 2 unless it is the first survivor. If an ordinary term starting at $p>k$ comes first, the surviving length $K'$ satisfies $p+bK'\le k+b(n-k)$. Otherwise use $k+bK$. The sum form contributes at most $2^{-T}$. It follows that
$$
 \sum_{v,i} A_{iv}\le 5/k-1/80000\le-12\cdot10^{-6}.
$$
For $r=1$ the product formula already contradicts this. Hence $r=2$ or 3.

## 2. Uniformly bounded weight lists and the interval theorem

At each place round $A_{iv}-A_{1v}$ **up** to a multiple of $10^{-6}$ and denote the result by $B_{iv}$. The first entry is zero. Each other entry has at most $20{,}000{,}001$ choices. Since the original range at one place has length at most 10 and 10 is an exact grid multiple, the rounded range also has length at most 10. Let $\bar B_v$ be its mean over $i$ and take
$$
 c_{iv}=(B_{iv}-\bar B_v)/30,\qquad Q=2^{30k},\qquad \xi=1/15{,}000{,}000.
$$
The weights sum to zero at each place and the sum of local maxima is at most 1. Elsewhere the weights are zero and the coordinates integral. The twisted height $H_Q$ is the product over places of the maximum of $|L_i^{(v)}(W)|_v Q^{-c_{iv}}$. At the three named places the logarithm of the local maximum, divided by $k$, is at most $A_{1v}+\bar B_v$. Thus
$$
 k^{-1}\log_2 H_Q(W)
 \le r^{-1}\left(\sum_{v,i} A_{iv}+3(r-1)\,10^{-6}\right)
 \le -2\cdot10^{-6}.
$$
In particular $H_Q(W)\le Q^{-\xi}$ and $Q>r^{1/\xi}$.

For each fixed dimension and rounded array use the [interval theorem cited above](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4), over $\mathbb Q$. Both dimensions satisfy $r\ge2$. All chosen systems are bases from the coordinates and their sum. By (1.7) every point of the exceptional proper subspace has a vanishing nonempty coordinate subsum, which §1 excludes. Hence the admissible $Q$ above the threshold belong to at most
$$
 10^5\,2^{2r}r^{10}\xi^{-2}\ln(6r/\xi)
$$
intervals of the form $[Q_i,Q_i^\omega)$, with $\omega=\xi^{-1}\ln(6r)$. In terms of $k$ each is an interval $[a,\omega a)$, where $a>0$. Since $\omega<2^{27}$, at most 28 dyadic blocks meet one such interval. Since $\ln(6r/\xi)<29$, the total number of exceptional blocks for either dimension together is at most
$$
 28(20{,}000{,}001^3+20{,}000{,}001^6)
 \cdot10^5\cdot64\cdot3^{10}\cdot15{,}000{,}000^2\cdot29
 <10^{73}.
$$
No list of interval locations is required. In particular no union bound over all choices of $D,n,T$, endpoints or seed classes is missing. All witnesses have already been assigned to one of these arrays.

## 3. From projections to the stated count

A rotating retained strip in the first $k$ digits leaves at most two intervals after also discarding all skipped digits. For a strip that does not wrap the final discarded pieces touch. For a strip that wraps, the complement in the first $k$ is a single interval. These are precisely the projections in [§§2–4 of the shifted proof](window.md). Its first stage has slack per digit greater than $2\cdot10^{-5}-b/k$ after rounding. Its second has at least $b\cdot10^{-5}-(2b-1)/k$ after both roundings. Both exceed $1/80000$ for $k\ge10^7$.

Here are the constants in that argument, with the ceilings retained. The initial low-credit set costs at most $2\cdot2^{(1-1.1\cdot10^{-7})k}$. At $d=\lceil.35k\rceil$ the target entropy bound is at most $.32578k+1$ since the zero fraction decreases on rounding $d$ up and entropy is at most 1. The first projection saves $.32580k$ in the collision exponent, so the next discarded set costs at most $3\cdot2^{(1-10^{-5})k}$. The final gap exceeds $.00012$, so all remaining times cost at most $4k\cdot2^{(1-.00006)k}$. For $k\ge10^7$, $\log_2(4k)\le .0000599k$, by checking the left endpoint and using the decreasing ratio $\log_2(4k)/k$. The three terms total at most the asserted bound. Extra time $u$ is covered by the deterministic loss bound in §4. For $1\le k<10^7$, even the total class size $2^{k+1}$ as an upper bound suffices. $\square$

[scale_check.py](scale_check.py) checks these numerical bounds and the interval shapes. This is a written argument dependent on the external theorem. The simpler qualitative proof in [window.md](window.md) stands independently.
