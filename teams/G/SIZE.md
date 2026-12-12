# The size of line 295's halt

The [halting proof](RESULT.md) works without this extension. Here I derive exact symbolic **bit lengths** for the number of ones and the step count, including the step into Z. The formulas distinguish them from the index of the queue entry. Write $\sigma$ for this machine's number of ones with the last action `1RZ`, and $T$ for its time. Other choices of the final move preserve $T$. Writing zero instead removes one from $\sigma$.

Let $n$ be the terminal level and $I$ the zero-based emission index printed in [RESULT.md](RESULT.md). Put $V_i$ equal to the original value of emission $i$. Define

$$
 L=I+4,\qquad A=46+\sum_{0\le i<I} V_i,\qquad
 K_*=\frac{F_{n+4}-n-7-A-2L}{2},\qquad
 G=n-1+L+3K_*.
$$

**Size theorem.** Using $\operatorname{bits}(a)=\lfloor\log_2 a\rfloor+1$ for $a>0$,

$$
 \operatorname{bits}(\sigma)=G+10,\qquad
 \operatorname{bits}(T)=2G+22.
$$

The two bit lengths end in `158623904507203217` and `317247809014406436` respectively. An expression for $A$ using **6,240 signed terms** is computed below, so evaluating these definitions does not require iterating $I$ times. This is a paper proof with small integer checks. The time estimate uses the [separate cost derivation](COST.md) and is independent of the halting result.

Run `python3 extent.py` for the checks and binary prefixes, displayed in hexadecimal. Option `--terms` prints the exact sparse numerator $49A$. No large power is expanded. The script computes both leading 2,048-bit blocks and the trailing 2,048 bits of $\sigma$. A [second proof using queue weights](AGING.md) extends both leading blocks to 3,048 bits via `python3 aging.py`. The companion `python3 cost_audit.py` checks the inventory and some identities behind the time argument.

## 1. A potential that counts the emissions

Use $B_j,W_j,H(j)$ from the main proof. In a state $S(j,Q,x)$ put

$$
 \mathcal P=H(j-1)+x .
$$

An upper step preserves $\mathcal P$. A take raises it by the actual value removed plus two. An ordinary down/return pair raises it by two. A successful zero test raises it by one or three according as it restarts at two or four. These are all the complete rows before the terminal gate.

There are $n-1$ upper rows and $L$ permanent takes. Write $D$ for the number of ordinary pairs, $U$ for the number of successful zero tests and $R$ for the number of those restarting at four. Each successful zero test increments the front by one. Every increment is eventually taken, because the terminal entry halts at its **first** test. Hence the sum of the values removed is $A+U$. Now $\mathcal P$ starts at $9$ and ends at $F_{n+4}-n+2$. Subtraction gives

$$
 F_{n+4}-n-7=A+2L+2(D+U+R).
$$

Thus $K_*=D+U+R$ is a nonnegative integer. Each contribution to this last count emits two values and adds three to the exponent of the coefficient of the queue sum. In particular the four-output large row contributes twice. Each upper step or take emits one and adds one to that exponent. Therefore there are $n-1+L+2K_*$ emissions before the gate, their total exponent is exactly $G$, and the final queue length is

$$
 \ell=4+(n-1+L+2K_*)-L=F_{n+4}-4-A-2L .
$$

Temporary removals at the entry to M1 are internal to a complete row. Counting them as permanent would break both equalities.

## 2. A short expression for $A$

Use the $2,048$-output anchor $q_*$ in [source.py](source.py). Its initial cumulative shift from the seed is $g_0=3062$. Write $E$ for the exponent immediately before output $I$, relative to that anchor. Each post-anchor singleton transforms the sum by $q'=(d+1)q+h+j$ as in [BRIDGE.md](BRIDGE.md). In a pair at fixed level put $a=B_{j-1}$, $b=B_j$. The successive sums obey

$$
 q'=8q+w,\quad w=2b+a+3x-4,\quad x'=x+2.
$$

If there are $k$ such pairs, the net effect by induction is

$$
 49 q'=8^k(49q+7w+6)-(7w+6)-42k .
$$

Consequently $49q_I$ is formed by shifting $49q_*$ by $E$ bits and adding the signed constants of these formulas, each shifted by the remaining exponent. Here $q_I$ means the sum immediately before output $I$, while the current zero row still has its front temporarily removed. At the anchor $46+\sum_{i<2048}V_i-q_*=768$. Subsequently each correction $j$ subtracts $j$ from the difference between the original cumulative emission sum and the actual live sum. Thus adding $49(768-\sum j)$, summing from the anchor up to but excluding $I$, gives precisely $49A$. The correction at $I$ itself is excluded. The initial output four-tuple contributes 46 only once.

[extent.py](extent.py) constructs this linear combination in `sparse` and collects terms with equal shifts. Since $M=q_*2^E$, bounding every remaining power by $2^E$ yields the direct check $|A-M|<10^{-6}M$. Reduction modulo $49m$ followed by division by 49 evaluates $A\bmod m$ for any $m>0$. To evaluate $K_*\bmod m$ one first forms its numerator modulo $2m$.

## 3. Numerical scales without evaluating huge integers

The actual exponent from the halting certificate is

```text
43092061901764831073892761642787504935624586427471089045193680712864462262501824597114447260675845561744021207065713762076652210749874311011377700603463210317520425871650451317161663680284421858033105973706636859162963933661648039903985558286471971859
```

The rounding bound in the main proof gives $1.329<y-1<1.341$ at the halt, where $y=n-C-E\log_\phi 2$ uses the real constants there. Hence $\phi^{n+4}/\sqrt5=M\phi^{y-1}$. Integer powering proves

$$
 1.895 < 1.618^{1.329} < \phi^{y-1} < 1.619^{1.341}<1.910 .
$$

For instance the first comparison is $1895^{1000}1000^{329}<1618^{1329}$. The Binet correction to $F_{n+4}$ is less than one. Together with the bound on $A$, $n,L<2^{840}$ and $M>2^{10^{250}}$, this gives

$$
 1.342 M<3K_*<1.366 M,\qquad
 1.34M<G-g_0<G<1.37 M,\qquad \ell<M .
$$

The count of complete rows is at most the number of emissions, less than $2M$. All queue lengths at row boundaries are nondecreasing. Put $X$ for the sum at the final gate before the S to M1 move and $g=G-g_0$.

**Uniform sum bound.** Throughout the rest of the orbit every accessed front value is one of the seeds or $V_i$ for $i\le I$, plus at most two. The anchor bounds give a uniform upper bound $9M$. All levels $j$ of complete rows satisfy $j\le n$, giving $B_{j+2}<4M$ by the Fibonacci recurrence. Each restart or take sets $x$ at most $14M$, each upper row decreases $x$, and ordinary pairs stop by $B_j+2$. Therefore every single signed sum correction $h+j$ in the output table, using $j$ here for the signed front change, has magnitude below $1024M$.

Until the writer stops after $I+2$ outputs the stronger correction bound $N=2^{840}$ applies from the anchor. In addition the very next 2,048 pairs are ordinary pairs at level 1199 starting at $x=4$, since $4+4096\le B_{1199}$. Their corrections are also below $N$. The exponentially discounted tail of all remaining errors is bounded by $1024M\,2^{-(E+4+6144)}<1$, since $q_*<2^{3068}$. Applying the same geometric sum estimate as in [RESULT.md](RESULT.md) proves

$$
 \left|2^{-g}X-q_*\right|<N+1.
$$

## 4. Exact score and its trailing bits

Write $v=V_I$, $a=B_{n-1}$, $b=B_n$, $z=B_{n+2}$. In the terminal branch M1 receives a list of sum $2X-v$ and M2 a list $A_2$ of sum $4X-v-b-1$ and length $\ell+1$. The M2 argument is $x_2=v-z+1$.

Use [the raw M2 halt lemma](../../proof295/Last295.lean) and [the two final transitions](../../proof295/Rows295.lean). The physical prefix on the left after entry to Z contributes three ones before `Rword`. The `Rword` part has $6z+22+b+\omega(n-2)$ ones, where $\omega(k)=B_{k+1}+k+(k\bmod2)+2$ counts the ones of `baseT k` by induction. The physical right side `Lword` has

$$
 2(v-2z)+2\sum A_2+|A_2|+1+2(\sum A_2+x_2-2)
$$

ones. The raw left/right names in the Lean encoding are reversed. Adding and simplifying gives the exact formula

$$
 \boxed{\sigma=16X+\ell-3b+a+n+(n\bmod2)+21.}
$$

The Lean streams in [gscore/Weights.lean](gscore/Weights.lean) count the entire infinite tape by eventual prefix counts. [gscore/Final.lean](gscore/Final.lean) derives this expression directly from the literal gate and also shows $\sigma\le T$. Independent literal tests in [raw_check.cpp](raw_check.cpp) include thirteen artificial gate inputs.

The exact low bits of $X$ follow from the last stretch of pairs. The last pending delay is one, so the last crossing stops at level $m=n-1$ and then goes up at $x=B_m+2$. The arrival value of $x$ at level $m$ is at most $V_{I-1}+4<0.501M$, since the preceding emission has $d=1$ and exponent $E-1$. Here $W_m=F_{n+2}-1>0.631M$ since $F_{n+4}<3F_{n+2}$. Thus there are more than $M/16$ consecutive pairs just before the final upper row.

Put $c=B_{n-2}$. The successive additive constants of those pairs, **backwards** from the last, are $5a+c-4-6j$ for $j=0,1,\ldots$. For $r$ no more than three times the pair count, all later terms and the entering sum times the full power of eight vanish modulo $2^r$. Using the two finite geometric identities modulo $2^r$ gives

$$
 X\equiv 2\left(\frac{5a+c-4}{1-8}-\frac{6\cdot8}{(1-8)^2}\right)+a+1
 \equiv\frac{9-21a-14c}{49}\pmod{2^r}.
$$

Division by 49 uses its inverse, which exists because it is odd. This proves the low-bit computation in `extent.py`, including the input level to the last upper row.

## 5. Certified binary prefixes

From the exact score, $|\sigma-16X|<100M$. The [time estimate](COST.md) gives $|3T-3200 X^2|<M^4(X+M)$. Both errors are tiny on the indicated scales. In particular $M^4<2^{0.001M}$ follows by taking $h=\lfloor\log_2 M\rfloor\ge100$ and using $2^h>10^{12}(h+2)$ by induction. Thus the score error divided by $2^g$ and the time error divided by $2^{2g}$ are each below 1. Combining with the uniform sum bound gives

$$
 16(q_*-2N)<2^{-g}\sigma<16(q_*+2N),
 \qquad
 \frac{3200}{3}(q_*-2N)^2<2^{-2g}T<\frac{3200}{3}(q_*+2N)^2 .
$$

The two endpoints of the first interval have bit length 3072, and those of the second lie in $[2^{6145},2^{6146})$. For each interval the floors after shifting to a 2,048-bit leading block agree. This proves the claimed lengths since $g=G-3062$. Finally, $2^{3068}<1.34q_*<1.37q_*<2^{3069}$, with the same strict inequalities after allowing the bounded length offsets. Therefore $\lfloor\log_2\log_2\sigma\rfloor=E+3068$ and $\lfloor\log_2\log_2 T\rfloor=E+3069$. The ceilings and floors here concern this machine alone, and give no maximum over other machines.
