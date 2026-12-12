# Counting the leading quadratic part of the runtime

This paper argument supplements [SIZE.md](SIZE.md). It uses the explicit raw paths in the group's [proof295](../../proof295/RAW.md) directory. The Lean files there prove reachability. Some hide the exact count inside the proposition `BR`. Here we count **the paths constructed in their proofs**, before that information is hidden. This supplement has no role in deciding whether the machine halts.

Retain $M=q_*2^E$ from [SIZE.md](SIZE.md) and let $X$ denote the live sum just before the final S to M1 step. The estimate to prove is

$$
 |3T-3200X^2|<M^4(X+M).
$$

The deliberately loose error is enough for the leading 2,048 bits. The point is that the error is linear in $X$ up to factors polynomial in the much smaller $M$. Every sum $q$ at an emission up to the gate is at most $X$. Indeed all single-output updates increase the live sum or keep it unchanged, even when removing $v$ because the new value is then at least $q\ge v$. During the final three segments the intermediate sums are at most $4X$.

## 1. The only sources of quadratic cost

A leaf in [Atoms295](../../proof295/Atoms295.lean) costs a fixed number of transitions independent of the tails. [Hub295](../../proof295/Hub295.lean) proves exact sweep lengths linear in the argument and a linear `universal_bounce_core`, of length $50(a+\sum m)+44|m|+42$. Its two repeated bounce lemmas give, for $c$ repetitions, starting parameter $p$ and list $m$,

$$
 B(c,p,m)=c(50(p+\sum m)+44|m|+93)+50c^2,\qquad
 B_{\rm sub}(c,p,m)=B(c,p,m)-54c.
$$

We count the path behind `BR.of_reachesIn`. Both `BR.mono` and `BR.cast_dst` leave it unchanged, and `BR.trans` adds the two counts. In particular `BR 0` need not cost zero. The use of `ReachesIn.trans` and the terminal two literal steps follows the same addition rule. The deterministic raw computation cannot have two different times of first arrival at Z.

In [Streams295](../../proof295/Streams295.lean) there are two constructions in which $c$ can be of order $X$, instead of being bounded by a polynomial in $M$. Their quadratic contributions telescope.

* **Reading a word stream.** Call `eatStream_nonempty` on a positive list of total $S$ including the appended item. Read its items in order. For an item $a$ preceded by $j$ items of sum $P$, the only potentially quadratic call is in `eatStream_base` or `eatStream_step`. When $a\ge2$ it is
  $B(a-2,P,m)$ with $\sum m=P+2$ and $|m|=j+1$. In the first call $P=j=0$ and $m=[2]$. In later calls `eatStream_list_aux` maintains $H=P-1$ and $\sum ms+c=P$, so the list $(ms\mathbin{+\!\!+}[c])\mathbin{+\!\!+}[2]$ and parameter $H+1$ give exactly those values. For $a=1$ use zero. In both cases the difference from $50((P+a)^2-P^2)$ is at most $1024(j+1)(P+a+1)$ by expansion. Summation gives the leading contribution **$50S^2$**.
* **Draining a list.** In `hub_drain_list` the initial $B(H,0,[])$ has leading term $50H^2$. For item $a$ preceded by $j$ items of sum $P$, `hub_drain_list_aux` uses $B(a,2H+P,m)$ with $\sum m=P$ and $|m|=j+1$. Subtracting $50((H+P+a)^2-(H+P)^2)$ leaves exactly $(44(j+1)+93)a$. Summation gives **$50(H+\sum A)^2$** for the initial argument $H$ and the remaining list $A$.

The other drain with a similar name, `sEL1_00_drain_to_hub`, only rearranges the tokens using sweeps. Its contribution is linear up to small factors. The bound for all discarded terms is made explicit in Section 3.

## 2. Leading terms for a row

At a segment entrance write $q$ for that segment's current live sum. All Fibonacci cutoffs, arguments $x$ and oldest entries $v$ are at most $16M$ by [SIZE.md](SIZE.md). In the following table each integer $k$ in a contribution column represents a square $50(kq+\delta)^2$ with $|\delta|<2^{16}M$. Dashes mean the corresponding operation does not occur. Counting the squares retains their entire quadratic part in $q$.

| Path in the raw proof | Word stream | First list drain | Second list drain | Coefficient of $q^2$ |
|---|---:|---:|---:|---:|
| S upper, including S1 | 1 | — | — | 50 |
| S equality, including its Z return | 1 | — | — | 50 |
| S with $2\le x\le B_j$ | 1 | 2 | — | 250 |
| S with $x=1$, small front | 1 | 2 | — | 250 |
| S with $x=1$, entering M1 | 1 | — | — | 50 |
| M1 upper, entering M2 | 1 | — | — | 50 |
| M1 middle | 1 | 2 | — | 250 |
| M2 middle | 1 | 2 | 4 | 1,050 |
| M2 final upper | 1 | — | — | 50 |

Here are the branch checks against [Bounce295](../../proof295/Bounce295.lean), [Last295](../../proof295/Last295.lean) and [Streams295](../../proof295/Streams295.lean).

1. In `bounce_S1` and `bounce_S_gt` the stream total is $q+x-1$. In `bounce_S_eq_mid` it is $q+B_j$. The additional `sEL1_01_to_Z_finish_cons` uses $c=B_{j+1}+1$ repetitions. Neither `bounce_Z1_cons` nor `bounce_Z_gt_cons` has a large repeated bounce.
2. Both branches of `bounce_S_mid` read total $q+x-1$ and use one `hub_drain_list` with $H=q+x-2$ and list sum $q$. For `bounce_S_x1_lt` the stream total is $q$, and the corresponding $H$ is $q-1$ with list sum $q-v$. For `bounce_S_x1_gt` the stream total in `bounce_S_x1_climb_mid` is $q$ and there is no list drain.
3. The M1 upper branch passes through `bounce_M1_climb_mid` with stream total $q+x-1$ and no list drain. The six alternatives in `bounce_M1_mid` each use a stream of total $q+x-1$ and exactly one `hub_drain_list` with list sum $q$ and $H=q+x-2$. Here $x$ is the M1 argument. The remaining repetitions are bounded by Fibonacci cutoffs.
4. In `bounce_M2_mid` the stream total is $q+x-1$ and the first `hub_drain_list` has $H=q+x-2$ and list sum $q$. In both alternatives `m2_m3_hub_finish` takes $p=3q+O(M)$ and list `ms` of sum $q$. Specifically, in its first use $p=3q+B_{j+2}+x-5$, and in its second $p=2(q+B_{j+2}-3)+q$. The added entry $c=B_{j+2}+x$ is small. The second `hub_drain_list` there uses $H=p+1$ and list `ms ++ [c]`. This gives the square with $k=4$. The final `bounce_M2_halt_gt` has just the stream of total $q+x-1$.

Every completed output has coefficient $d=1,3,7$ in [the queue table](BRIDGE.md). The matching row of the table above has coefficient
$50((d+1)^2-1)/3$. For a complete queue row, use the successive path segments in order, including any return via an upper row. If $q'=(d+1)q+h+j$ is the next sum, then $|h+j|<1024M$. Replacing the leading quadratic term by $50((q')^2-q^2)/3$ costs at most $2^{32}M(X+M)$ per output by expansion. The contributions before the gate now telescope to $50(X^2-46^2)/3$.

For the **terminal** path, [Rows295](../../proof295/Rows295.lean) uses S entering M1, M1 entering M2, M2 final upper, and the two literal transitions. The three entering sums are $X,2X-v,4X-v-B_n-1$. Thus its leading term is $50(1+4+16)X^2=1050X^2$. This gives $50+3\cdot1050=3200$ after multiplying the sum of all contributions by three. The initial 53,561 transitions and the two final transitions are included in the residual error.

## 3. Explicit error budget via the exact clock

A second way to verify the list accounting and, in particular, the size of its residual terms is to expand the complete [exact clock](CLOCK.md) in the polynomial ring. The [integer coefficient check](clock_check.py) verifies all branches of that expansion. Let $Z=X+M$. At a row boundary $q\le X$, $l<M$, $m\le lq$, where $m$ is the first moment in the clock. The cutoffs, $v$ and $x$ are below $16M$. Both adjacent climb durations are below $4096M^3$, by the recurrence for $C_j$ and $j\le n<M$, $B_j<4M$.

Each polynomial has at most 32 terms with absolute coefficients below $10^5$. After removing its displayed $q^2$ term, each monomial is at most $4096M^2 Z$. In particular the two climb durations and the moment occur by themselves. The error in one entire row is therefore below $2^{34}M^2 Z$. For a complete row let $K$ be the product of its factors $d+1$. Then $K$ is 2, 8 or 64 and the polynomial coefficient of $q^2$ is $50(K^2-1)/3$. The new sum is $Kq+\delta$, with $|\delta|\le 2^{18}M$ since there are at most four corrections each bounded by $1024M$ and amplified by at most 64. The error in replacing $50(K^2-1)q^2/3$ by $50((Kq+\delta)^2-q^2)/3$ is below $2^{43}M^2 Z$ by expansion.

There are fewer than $2M$ complete rows and one terminal row. Multiplying the bounds by three, including the startup and the fixed initial telescoping correction, gives

$$
 |3T-3200X^2|<2^{50}M^3 Z < M^4 Z .
$$

This proves the estimate without a statistical assumption. [cost_audit.py](cost_audit.py) additionally inventories the 22 repeated-bounce sites in the referenced Lean files. The seven leading coefficients were separately checked by second differences in an interior queue member over 21 literal paths in [raw_check.cpp](raw_check.cpp).


## 4. Independent Lean bound with an explicit allowance

A second proof starts from the [exact Lean clock](CLOCK.md#lean-verification-of-the-row-clock). It uses a larger error allowance than the paper estimate above. The terminal sum is still $X$. Put $D=F_{n+4}$ for the terminal level $n$. Choose $R\ge 2^{100}$ with $20D+100\le R$ and with the terminal front entry at most $R$. Set $H=R^4$. The theorem `Bell295.Clock.elapsed_estimate` in [Telescope.lean](gtime/Telescope.lean) proves

$$
 |3T-3200X^2|\le H^3(X+H).
$$

[Scale.lean](gtime/Scale.lean) propagates the terminal bounds backwards. The queue length never decreases. The register $B_{j+1}+x$ never decreases either, and its final value is $D-1$. We therefore have $B_{j+4}\le R$ at level $j$. Each climb used there lasts at most $(j+3)512R^2\le H$ by the recurrence for its duration. The front value at a take is bounded by the next register, the value at a successful zero test by $2B_{j+2}$, and the final front by hypothesis. No bound on other individual entries is needed.

For each row of starting sum $q$, [Estimates.lean](gtime/Estimates.lean) carries inequalities of the form $|x-kq|\le aH$. The product of two values with parameters $(k,a)$ and $(l,b)$ then satisfies
$|xy-klq^2|\le(kb+al+ab)H(q+H)$.
The analogous list estimate bounds the sum and length separately. Its first moment is at most length times sum. Natural subtraction by an entry with coefficient zero remains valid even when the difference truncates. A choice between branches of equal slope preserves that slope with the two allowances added.

[time_bounds.py](time_bounds.py) parses the relevant arithmetic definitions to propose proofs by combining these inequalities. The generated module `gtime.FeeBounds` proves every one against the original Lean cost and queue functions. For a nonterminal row of duration $C$ and next sum $q'$ the estimates are

$$
 |q'-mq|\le 2^{20}H,\qquad
 |C-kq^2|\le 2^{40}H(q+H).
$$

| Rows | $m$ | $k$ |
|---|---:|---:|
| Upper and take | 2 | 50 |
| Pair, small and middle | 8 | 1050 |
| Large | 64 | 68250 |

The gate has the cost bound with $k=1050$. Since $3k+50=50m^2$ at every complete row, [Balance.lean](gtime/Balance.lean) bounds
$|3C+50q^2-50(q')^2|$ by $2^{100}H(q+H)$. At the terminal gate the analogous term is $|3C+50X^2-3200X^2|$. We can replace $q$ by $X$ in each allowance because the live sums never decrease. The initial $3\cdot53561-50\cdot46^2$ fits one more allowance. There are at most $D$ complete rows and hence at most $D+2$ allowances. Using $D+2\le H$ and $2^{100}\le H$ gives the claimed result.

Run `python3 -B check_lean.py estimate` to reconstruct these modules and their proofs from source. The script only needs the local group proofs and arithmetic definitions, Python 3.10 or newer, and Lean 4.19.0 with Std.
