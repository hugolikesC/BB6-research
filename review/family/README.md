# A common verifier for two halting starts

**Lines 125 and 295 halt.** These are distinct starts of the same unpointed transition graph. The two trajectories hit at different events. Their terminal levels, initial states and full queue indices are recorded separately for [125](125.json) and [295](295.json). All emitted item indices here begin at zero after the seed listed in this file.

This verification uses the queue dynamics derived by Team G and the residue idea of [the separate arithmetic reviewer](../orbit295/README.md). It is a fresh implementation, informed by their results. All numerical computations used in its proofs are integer computations. The group has also produced a [different verifier for 125](../../proof295/variants/PROOF.md), and two other checks for 295. Historical novelty of either verdict has not been established.

## From blank to the two seeds

A word in the following table is read on the matching side of the head, nearest cell first. The scanned cell is 0. All cells outside the specified word are blank. Let $P=01101$, $J=0111$, $U=00001$. With $Q$ listed oldest first, the word at level 1 is
$$
 \left(\prod_{w\in\mathrm{reverse}(Q)}P^w J\right)P^x U U\,0001\, J\,011.
$$

| Line | Printed ID | Time | State, position | Word side | Q | x |
|---|---|---:|---|---|---|---:|
| 125 | 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD--- | 52,581 | A, −263 | right | 4,12,26 | 8 |
| 295 | 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA--- | 53,561 | C, 265 | left | 4,4,12,26 | 4 |

[The verifier](replay.py) substitutes each of the twelve actions, obtaining the second graph from the first by replacing ABCDEF with CDEABF and reflecting both movements. This changes the initial state. It therefore performs separate direct simulations from blank and compares all 1 positions with the precise word. On line 125 the up step from this three-entry state adds $42+8-1=49$ and reaches level 2 at register 6. This first step can also be checked by the direct four-entry startup at time 182,882 in the other 125 proof. The raw up lemma itself requires only the indicated positive entries. All subsequent queues have at least four entries. The [formal transfer](../../proof295/Transfer295.lean) and [explicit rules](../../teams/G/BRIDGE.md) then apply to each start.

The queue equations inspect the oldest entry only. For 295 its first pending event is a take at level 2. For 125, after reaching level 2 at register 6, the next up reaches level 3 at register 2. Three pairs and an up bring it to level 4 at register 1. Thus its first pending event has level 4 and delay 1. The line 125 index here exceeds the other verifier's by exactly one because output number zero in this verifier is already in its seed.

## Two independent traversals of an enormous queue

The producer emits the values of the queue rows in order. While producing the initial part, the exact reader consumes each original value before any mutation. On a take at level $n$ with original value $v$ and delay $t$, it subtracts successive widths $B_{n+1}+1,B_{n+2}+1,\ldots$ from $v+t$ until the first strictly negative result at level $m$. Here $B_j=F_{j+3}-2$. An even final difference gives delay zero. An odd difference gives $1+[m\equiv2\bmod3]$. The reader checks the exact special tests before each take. These are precisely the consumption equations proved in the [reader proof](../../teams/G/RESULT.md). It reads an immutable stream. Equivalence to a live producer follows by appending the yet-to-be-emitted suffix to the queue at each producer step. This does not change the current front or control, and the reader ignores every append beyond the prefix of interest. The [ghost-queue transfer](../../proof295/reader/Read295.lean) formalizes this property.

| Quantity | 125 | 295 |
|---|---:|---:|
| Exact produced prefix | 20,481 | 3,072 |
| Anchor sum bits | 30,715 | 4,604 |
| Reader level at anchor | 48,586 | 7,558 |
| Delay there | 1 | 2 |
| Old entries used up to gate production | 8,622 | 561 |
| Level generating decisive output | 18,614 | 1,199 |
| Multiplier-7 outputs through hit | 24 | 10 |
| Explicit compressed-reader evaluations | 169,140 | 12,857 |
| Proof precision in bits | 26,612 | 2,212 |
| Delay at hit | 1 | 1 |

After the initial prefix, the producer never needs to retrieve a newly compressed value. It checks availability of each old value. Ordinarily a pair beginning at register $x$ increments the register by 2 and leaves the sum congruent to $x+B_{n-1}$ modulo 2. Hence after one explicit pair at a fixed level all later pairs at that level have output parities $B_{n-1}+B_n-1\bmod2$ in both positions. The formula $1+\lfloor(B_n-x)/2\rfloor$ gives their number when $2\le x\le B_n$. At a singleton the output parity comes from the old sum's parity plus the additive term. Because the multiplicative factor on the sum is even, the new sum parity is just the net additive term modulo two. Each update is exact for those quantities.

## Certification of the logarithms

Set $h=13050$ on 125 and $850$ on 295. Put $H=2^h$, $S=2^{2h+512}$ and $U=2^{256}S$. The code checks the anchor sum $q_*>2^{2h+300}$. Each individual entry is $(2^b-1)q+\eta$ for $b=1,2,3$, the next sum is $2^b q+\delta$, and both $|\eta|,|\delta|<H$. This is checked explicitly at singletons. The pair bound $2B_n+4<H$ handles both constants of any skipped pair. For the cumulative exponent $e$, division by $2^e$ and the geometric sum give $|q/2^e-q_*|<H$. Each entry differs from $(2^b-1)q_*2^e$ by at most $8H2^e$. The number of possible reader levels is safely below $H$ by the final index check and the bound of seven on the per-item increment.

To compute $\lfloor S\log_2(a/b)\rfloor$ remove powers of two and use $1\le a/b\le2$. Apply 96 square roots to an enclosing integer interval at scale $U$. For an endpoint $x$ the rounded lower and upper updates are $\lfloor\sqrt{xU}\rfloor$ and $1+\lfloor\sqrt{xU-1}\rfloor$. For the resulting root $r$ use $z=(r-1)/(r+1)$, where the upper endpoint is checked to be at most $2^{-96}$. Accumulate lower and upper rounded values of the first $p$ terms of $\sum z^{2j+1}/(2j+1)$. Its remaining tail is less than $4(2^{-96})^{2p+1}<1/U$ by the integer test in the code. Multiplication by $2^{97}$ recovers the original natural logarithm. Divide by the positive interval for $\log 2$, retaining a floor only on agreement. Two rational enclosures obtained by integer square root give the same floor for $\phi=(1+\sqrt5)/2$.

Define $M=\lfloor S\log_2\phi\rfloor$, $A=\lfloor S\log_2\sqrt5\rfloor$, $D_d=\lfloor S\log_2 d\rfloor$, $C=\lfloor S\log_2 q_*\rfloor+A-5M$. Let $\Delta$ be distance to a multiple of $S$. Given the recorded integers $u,v$, verify
$$
 \Delta(vK)-H|vM-uS|>v S\,2^{-h-96}
$$
for each $K=C+D_d$ or $C+D_d-A$, $d=1,3,7$. For all $|j|<H$ the triangle inequality and $\Delta(vx)\le v\Delta(x)$ give $\Delta(jM-K)>S\,2^{-h-96}$. These six bounds cover every threshold, since shifts by $M$ change only $j$ and integer multiples of $S$ make no difference. The total log-scale rounding error is below $(H+30)/S<2^{-h-510}$, with the additive corrections to the reader level included. The relative error in an entry is at most $8H/q_*<2^{-h-296}$. Binet's correction, the level differences, delayed increments and exceptional neighbors have total size below 32. Even half the proven log margin produces absolute separation at least $2^{-h-100}q_*2^e$, since $1-2^{-x}\ge x/4$ for $0\le x\le1$. This is larger than all errors. Thus the exact inequalities in [the base-2 proof](../orbit295/README.md) apply, including the five forbidden neighboring values.

## Verification of every skip

With $Y=nM-C-eS$, the first acceptable offset $k$ is 1 plus the number of the following cuts above $Y$.

| d | Cuts |
|---|---|
| 1 | $M$ |
| 3 | $D_3+M,D_3-M$ |
| 7 | $D_7+M,D_7-M,D_7-M-S,D_7-2M-A$ |

These follow from $\phi^k-1=\phi^{-1},\phi,2\phi,\sqrt5\phi^2$ for the first four offsets. For the last case in each row the next factor strictly exceeds $d$. The checked inequality $\text{lower}+kM\ge bS$ propagates $Y\ge tM$. A hit is precisely $t>0$ and $Y-tM<D_d-M-S$, possible only on a multiplier 7. Every such value is checked as a singleton.

The residue $r=(n+3((J_n-t)\bmod 2))\bmod6$ with $J_n=F_{n+5}-n$ takes values from 0 through 5. For entry parity $u$, index $j=(r+k+3u)\bmod6$ into $(1,1,2,0,0,0)$ to get the next delay $t'$. Update $r$ to $(j+t')\bmod6$ and $Y$ by $(k+t')M-bS$. This identity is also proved in [Tax295.lean](../../proof295/reader/Tax295.lean).

Above $5M$ at the start of a pair, both offsets are 1. Trial periods of up to three pairs check the return to the initial residue. The smallest necessary input at each intermediate pair is translated back to the start. On a repeated cycle the initial values form an arithmetic progression, so testing both endpoints against the maximum requirement is sufficient. If no cycle applies, the code simply executes the pair.

For $u=0$ and $0\le Y<5M$, write $Y=f+iM$ with $0\le f<M$ and $0\le i<5$. For each fixed reduced residue $r-i\bmod6$, start with $f=0$. For each lift follow 20 pairs and clip the allowable increase of $f$ to one less than the distance to every higher cut encountered along the way. Induction on the 40 steps proves that throughout this closed interval the same offsets, residues and delays apply and the final $Y$ increases exactly as much as the input. The verifier compares all five final states and checks their whole image remains below $5M$. Advance to the next uncovered integer. On both starts the six partitions have respectively 20, 19, 22, 19, 20 and 19 intervals. Hence, when omitting a multiple of 20 pairs, the last window depends only on the reduced residue and $f$ after all preceding windows. These are known from division of $Y-3sS$ by $M$ after $s$ omitted pairs. The unknown lift cancels. The last window is evaluated from the certified partition, recovering the exact delay as well as the residue and $Y$.

The index totals match the numbers of explicit and skipped entries. The final gate inequality is strict. The prehalt state then takes C1, F1 in the normalized coordinates. Both calculations use the full last producer row.

## Size of the two final scores

Let $\lambda(x)$ denote the number of binary digits. Write $e_{125},e_{295}$ for the exponents in **this directory's** JSON receipts. The two exact identities are
$$
  \lambda(\lambda(\sigma_{125}))=e_{125}+30714,\qquad
  \lambda(\lambda(\sigma_{295}))=e_{295}+4605.
$$
Use the [score proof](../twin295/magnitude.md). For line 125 replace the initial sum 46 by 42, the number of initial entries 4 by 3, and the constant 8 in the output and exponent formulas by 12 since the starting register is 8. The terminal score formula is unchanged by reflection. For either start, set $U_0=2^{e+\lambda(q_*)-1}$, $Q_*=q_*2^e$. The difference of the original consumed sum $D$ and the live sum just before the decisive emission is bounded by 8,623 times the anchor sum. It counts only the entries removed so far, including the temporary withdrawal. Thus $0.999 Q_*<D<1.001Q_*$. With $N$ the reader level, [crosscheck.py](crosscheck.py) verifies the following rational intervals, using the stored integer floors of the anchor mantissa and $(Y-M)/S$ in millionths.

| Line | $Q_*/U_0$ | $F_{N+4}/Q_*$ | $3(F_{N+4}-D)/(2U_0)$ |
|---|---|---|---|
| 125 | $(1.480,1.481)$ | $(1.375,1.380)$ | $(0.820,0.860)$ |
| 295 | $(1.515,1.516)$ | $(1.890,1.911)$ | $(2.010,2.080)$ |

The signed errors from the smaller terms in the total exponent and the final population estimate together are less than $0.001U_0$, since $K<N$ and $1000(100N+50000)<U_0$. The first binary length therefore lies strictly between $U_0/2$ and $U_0$ on 125, and strictly between $2U_0$ and $4U_0$ on 295. Taking its binary length proves both assertions. A different stop action changes at most one terminal bit. No runtime upper bound is required for this score calculation.

## Reproduction

From this folder, with Python 3.9 or later and assertions enabled, run

~~~sh
python3 replay.py 125 > replay125.json
diff -u 125.json replay125.json
python3 replay.py 295 > replay295.json
diff -u 295.json replay295.json
python3 crosscheck.py
~~~

The first two programs recompute the trajectories without reading a saved receipt. The third checks the external receipt comparisons for both cases, including the offset of one output, and verifies the final rational intervals. Its [log](crosscheck.log) gives both exact binary ranks. For the alternative calculations see [the other 125 verification](../../proof295/variants/PROOF.md), [Team G](../../teams/G/RESULT.md) and [the second 295 verification](../orbit295/README.md).
