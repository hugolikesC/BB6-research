# G · Line 295 halts

**Result.** The machine `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`, line 295 of the [29 November 2026 snapshot](https://wiki.bbchallenge.org/wiki/Holdouts_lists), reaches F reading 1 from the blank tape. The transition into Z is counted. This settles a single member of that snapshot. It does not determine either maximum for six states.

The [integrated Lean theorem](../../proof295/Solved295.lean) proves a first halt from the blank tape. A [strengthened theorem](gscore/Gate.lean) proves the exact emission index and level below. The [raw score theorem](gscore/FullScore.lean) gives the exact bit length of the final number of ones, the bit length of that length, 3,048 leading bits and 3,072 trailing bits for the same execution. The proof below uses exact integer arithmetic after the explicit [machine-to-queue reduction](BRIDGE.md). The group independently checked the [physical transfer](../../proof295/RAW.md) in Lean and reproduced the arithmetic using [a different integer certificate](../../review/orbit295/README.md). The [formal writer](writer/Certificate.lean) and [all 6,241 compressed records](writer/ChunkEq.lean) in this directory pass the Lean 4.19 kernel. See Section 6 for the exact scope of the checks.

The [Lean clock](gtime/Exact.lean) proves the exact first-halt time by arithmetic queue updates with a Fibonacci fuel bound. An [independent symbolic clock](CLOCK.md) uses quadratic polynomials and a ten-dimensional matrix power for long pair runs. A separate [size result](SIZE.md) gives the exact symbolic **bit lengths** of this machine's step count and final number of ones, and checks the last 2,048 bits of the score separately. A [position-weighted queue estimate](AGING.md) gives the first 3,048 bits of each and agrees with the first 2,048 bits from the shorter anchor. The time calculation uses a [cost estimate](COST.md) derived from the raw paths. The halting argument is independent of the size result.

[Machine-to-queue proof](BRIDGE.md) · [Bit lengths](SIZE.md)

## Verification

Run from `teams/G` with standard Python 3.10 or newer and assertions enabled.

```sh
python3 verify.py
```

[verify.py](verify.py) uses [source.py](source.py), [bounds.py](bounds.py) and the embedded machine ID. It verifies the line number if the dated list is present. It generates its own certificate and checks it. The expected outcome is `PASS: the queue reaches the prehalt branch.` There is no floating-point dependency. The machine-to-queue component is a separate proof.

The decisive queue entry has **zero-based emission number**

```text
28728041267843220715928507761858336623749724284980726030129120475242974841667883064742964840450563707829347471377142508051101473833249540674251800402308806878346950581100300878107775786856281238688737315804424572775309289107765359935990372190981317201
```

after the four entries present at startup. Call this number $I$. It is neither a raw step count nor a count of ones. The entry is produced at level 1199 and triggers a halt when examined at level

```text
62070671700603578466089881276436539173364099711521186301885096378940801061933088534536950794115870894614152309898954339810110102400729326532534244042509619043996028822302380635746725764104278707229314189224163469267723825031177905535655683077477395960
```

The key to verification is to separate **writing** the queue from **reading** it. The writer needs only 561 old entries to produce the entire relevant prefix. The reader examines an astronomically longer prefix by grouping repeated affine updates. We do not simulate all the raw transitions.

## 1. Raw reduction and the finite read rule

Use the table established in [BRIDGE.md](BRIDGE.md). All the initial entries and emitted entries are positive. At level $n$ let

$$
 B_n=F_{n+3}-2,\qquad W_n=B_n+1,\qquad H(n)=F_{n+5}-n .
$$

Here $F_0=0,F_1=1$. Then $H(n)-H(n-1)=W_n$. The cumulative function $H$ is strictly increasing for $n\ge1$. Also $W_n$ is odd precisely at multiples of 3, and $H(n)\bmod2=(1+\lfloor n/3\rfloor)\bmod2$ by the period-three parity of Fibonacci numbers.

At $S(1,[4,4,12,26],4)$ the upper branch gives level 2 with $x=2$. The down/return pair gives $x=4=W_2$, ready to take the first entry. We now describe one read from such a checkpoint.

Let $V$ be the original value of the current entry. A zero test means the special case $x=1$ of the table. Pending zero tests are specified by a triple $(n,t,p)$, with $t\in\{0,1,2\}$ and $p=(H(n)-t)\bmod 2$. The first triple is $(2,0,1)$. A positive $t$ means that before the next take, there are tests at levels $n-t+1$ through $n$, in order, with values $V$ through $V+t-1$. At each such level $r$, write $b=B_r,z=B_{r+2}$. Values below $b$, in $[b+2,z-2]$ or in $[z+1,2z-2]$ are safe, and values at least $2z$ halt. We exclude all other cases by finite checks. Upon success, take the current entry, now of value $V+t$, at $x=W_n$.

**Read lemma.** After that take the next triple is given by

$$
 p'=(p+V)\bmod2,\qquad
 m=\min\{j>n:H(j)>H(n)+V+t\},
$$

$$
 t'=\begin{cases}
 0 & H(m)\equiv p'\pmod2,\\
 2 & H(m)\not\equiv p'\pmod2,\ m\equiv2\pmod3,\\
 1 & \text{otherwise},
 \end{cases}
 \qquad n'=m+t'.
$$

The description of pending tests is conditional on earlier tests succeeding. There is no assumption that the pending tests actually succeed.

**Proof.** The equality row followed by the mandatory upper branch enters level $n+1$ at $x=V+t+2$. Each upper branch at $j$ subtracts $W_j$. At level $m$, $x=V+t+2-H(m-1)+H(n)$ is between 2 and $W_m+1$ inclusive. At earlier levels $x$ was at least $W_j+2$. The down/return pair raises $x$ by 2 at fixed level while $2\le x<W_m$. Thus the orbit reaches $W_m$ if $H(m)\equiv p'$, and otherwise $W_m+1$. The first case takes the next entry there. The second enters $m+1$ with $x=1$. Each safe zero test increments the oldest entry and restarts the same level at 2 or 4, both even and at most the width at these levels. This gives a take at the first even width. There is one extra test exactly when $3\mid m+1$. The asserted $t'$ follows, and $(H(n')-t')\bmod2=p'$ in each case. Every loop used has a finite bound since $H$ increases without bound and each pair increases $x$. This also proves the lemma when an upper branch would otherwise appear to arrive exactly at $x=1$. The strict inequality defining $m$ places that case at the preceding level.

## 2. Producing a finite but very long stream

The deterministic writer is `Source.generate`. Its queue starts with the four seed entries. It applies the table with exact sums until $K=2048$ outputs have been made, at a row boundary. Its sum then is $q_*$, a 3,068-bit integer. It retains both the unmodified output list and the current live entries from this prefix. From that point onward only the sum modulo 2 is required by the writer. It computes the controls from $n,x$ and the retained oldest entry. Every access to an old entry is checked against this retained queue. The writer never consults a compressed future output.

Each ordinary pair at $x$ emits first $3q+B_n+x-3$ and then $q_{\rm new}+x+B_{n-1}+2$. The resulting sum has parity $x+B_{n-1}$, and $x$ increases by 2. Thus after one explicit pair every further pair at this level emits two entries both congruent to $B_{n+1}-1$ modulo 2. From $2\le x\le B_n$ exactly $\lfloor(B_n+2-x)/2\rfloor$ further pairs reach the upper or equality row. This proves the only shortcut used in the writer. Each pair multiplies the coefficient of the incoming sum by 8.

For emission $i\ge K$ put $E_K=0$ and $E_{i+1}=E_i+\log_2(d_i+1)$, where $d_i\in\{1,3,7\}$ is the multiplier in the queue table. Every shift here is 1, 2 or 3. For both singletons and runs we know $d_i$, the exact parity of $V_i$ and the exponent evolution. The checked prefix includes $I$ and one more output. It contains 6,241 compressed records after the anchor. It uses 561 permanent takes, all well inside the retained queue. The ten outputs with $d_i=7$ occur at producer levels

$$
43,\ 54,\ 138,\ 174,\ 208,\ 256,\ 269,\ 285,\ 1149,\ 1199 .
$$

The writer also checks $8(I+2)<N=2^{840}$, $E_i<N$ and $|h_i|,|h_i+j_i|<N$ for the two additive terms in the table. For unexpanded pairs $2B_n+2$ bounds the additive terms, by $x\le B_n$ and $B_{n-1}\le B_n$. Every check is against an integer.

**No circularity.** There is now an actual finite run that has produced the needed entries. On that run all entries not yet taken retain their original value except for possible increments at the very front. Independently, the read lemma determines the sequence of takes and tests uniquely from the original stream as far as it is available. The queue never runs empty. Past the end of the computed writer run, the uncomputed newer entries have no effect on which old entry is at the front or on the read lemma. Induction therefore permits reading all four seeds and outputs $0$ through $I$, stopping at the first halt. The early reader cannot change the already determined writer trajectory.

## 3. Certifying every large comparison

The recursion for the live sum before output $i$ gives

$$
 q_{i+1}=(d_i+1)q_i+h_i+j_i,\qquad V_i=d_iq_i+h_i .
$$

As $E_i$ increases by at least 1 and all shifts after a step are positive,

$$
 |q_i\,2^{-E_i}-q_*|<N,\qquad
 \left|\frac{V_i}{d_i q_*2^{E_i}}-1\right| < 2N/q_* < 2^{-2058}.
$$

Indeed the first error is bounded by the sum of $N2^{-l}$ for $1\le l\le i-K$. The verifier checks $q_*>2^{2900}$. The size of the stream does not multiply this relative error.

Put $\phi=(1+\sqrt5)/2$ and use base-$\phi$ logarithms. Define

$$
 L=\log_\phi 2,\quad D_d=\log_\phi d,\quad J=\log_\phi\sqrt5,\quad
 C=\log_\phi q_*+J-5,\quad y=n-C-E_iL .
$$

The exact prefix reader (`first_part`) takes all four seeds and $K$ ordinary emitted entries, checking every exceptional integer explicitly. At that point $(n,t,p)=(4486,2,0)$. In the rest of the proof $n$ never decreases and a level increases by at most seven per read. In particular $n,k,t$ cannot produce material additive errors in any comparison below.

**Upper crossings.** At a candidate $m=n+k$ with $1\le k\le5$, Binet's identity gives

$$
 H(n+k)-H(n)=\frac{\phi^{n+5}}{\sqrt5}(\phi^k-1)-k+\epsilon,\qquad |\epsilon|<2 .
$$

So, subject to the separation proved below, $H(n+k)>H(n)+V_i+t$ is equivalent to

$$
 y>\alpha_{d_i,k},\qquad
 \alpha_{d,k}=D_d-\log_\phi(\phi^k-1).
$$

The first four thresholds are $D_d+1,D_d-1,D_d-1-L,D_d-2-J$. For the fourth, $\phi^4-1=\phi^2\sqrt5$. Given $y\ge0$ the last needed choices are $k=2,3,5$ for $d=1,3,7$ respectively, since $\phi^k-1>d$ there. The implementation certifies nonnegativity for its scaled value, with strictly positive margins for omitted thresholds.

**Zero tests.** At $r=n-t+1+j$, $0\le j<t$, compare $V_i+j$ against $B_r,B_{r+2},2B_{r+2}$. Their respective dominant terms are $\phi^{r+3}/\sqrt5,\phi^{r+5}/\sqrt5,2\phi^{r+5}/\sqrt5$. The three comparison thresholds for $y$ are

$$
 D_{d_i}+1+t-j,\qquad D_{d_i}-1+t-j,\qquad D_{d_i}-1-L+t-j .
$$

Below a threshold the entry is larger than the corresponding dominant term. The separation excludes all five exceptional integers from [BRIDGE.md](BRIDGE.md), even after allowing the additive offsets and the second test's increment. Consequently a halt here occurs exactly when $t>0$ and $y-t<D_{d_i}-1-L$. If the first test is safe the second cannot halt since its threshold is lower. For $d_i=1,3$ this gate is negative and the algorithm maintains $y-t\ge0$ in scaled arithmetic. For $d_i=7$ each test is checked separately at the corresponding record.

**Separation and rounding.** [bounds.py](bounds.py) uses integer units $P=2^{2048}$. A bar over a constant means its integer approximation in these units. For $L,D_3,D_7,J,\log_\phi q_*$ the code uses the floor of the scaled constant. For $C$ it combines the indicated floors. At internal precision $U=2^{64}P$, integer square root encloses $\sqrt5$. To enclose natural logs, reduce the argument to $a/b\in[1,2]$ and use the first 800 terms of $2\sum_{r\ge0} z^{2r+1}/(2r+1)$ with $z=(a-b)/(a+b)$. The tail is below $3^{-1600}<1/U$. All lower operations round down and all upper operations round up. Division by the positive bounds for $\ln\phi$ must yield agreeing floors. This checks the constants without a library transcendental call.

For each of

$$
 R\in\{\bar D_d,\bar D_d-\bar L:d=1,3,7\}
   \cup\{\bar D_7-\bar J\}
$$

the verifier proves for **every** $0\le e<N$ that $\bar C+e\bar L+R$ has distance greater than $G=2^{-900}P$ to any multiple of $P$. For $s=\bar C+e\bar L+R$, sum $\lfloor(s+G)/P\rfloor-\lfloor(s-G-1)/P\rfloor$ over that whole range. Each summand is 0 or 1 and each of the seven sums is exactly 0. The sum of floors uses Euclidean recursion. First extract integer quotients of the step and offset. For reduced $0\le a,b<m$ and $ah+b=cm+r$ with $0\le r<m$, the remaining sum of $\lfloor(ai+b)/m\rfloor$ for $0\le i<h$ equals the sum of $\lfloor(mj+r)/a\rfloor$ for $0\le j<c$ if $c>0$. Count pairs $1\le l\le c$ with $lm\le ai+b$ in each column and put $j=c-l$. If $c=0$ the sum is zero. This proves `floor_sum`, including negative initial offsets by Euclidean division.

All thresholds used above differ from one of these forms by an integer after subtracting $y$. The total scaled-constant error in ordinary units is at most $(N+8)/P<2^{-1207}$. Thus the true log gap exceeds $2^{-901}$. To see explicitly why this suffices, write $M=d_i q_*2^{E_i}>2^{2900}$. Two compared dominant terms in ratio $\phi^s$ with $|s|>2^{-901}$ differ by more than $M2^{-905}$ when one is $M$. This follows from $\ln\phi>1/3$ and $1-\exp(-u)\ge u/2$ for $0\le u\le1$, with larger $u$ easier. The entry error is below $M2^{-2058}$. The additive errors from Binet, the bounded offsets in the thresholds, $k,t,j$, and one-cell exceptional neighbours together are below 32. Therefore the exact integer signs agree in all cases, and no equality or excluded neighbour is being passed over.

## 4. Skipping the reader without sampling

Write $Y=nP-\bar C-E_i\bar L$. The only updates for safe entries are now integer translations. Choose the first allowed $k$ whose lower cut is at most $Y$ in `Bounds.cut`. The last cut is zero. Use the exact parity of the emitted $V_i$, compute $t'$ by the read lemma and apply

$$
 n\gets n+k+t',\qquad
 Y\gets Y+(k+t')P-\log_2(d_i+1)\bar L,\qquad p\gets p'.
$$

For every interval the lower endpoint plus $kP$ is at least $\log_2(d_i+1)\bar L$, verified directly. Hence $Y\ge tP$ at real entry boundaries, starting with the checked anchor. The signs are rigorous by Section 3. Only entries of multiplier 7 can halt. Each is a singleton, never inside a skipped pair.

All long records consist of the pair $3,1$ with the same parity $u$ for both entries. A whole pair preserves $p$. Its evolution on $(n,Y)$ requires only $n\bmod6,Y,p,u$. The old $t$ has no influence on this update. For deterministic skipping we use two finite arguments.

1. **Cycles.** For a trial of at most six pairs force $k=1$ on both halves. At each half the cut inequality becomes a lower bound on the starting $Y$ by subtracting the accumulated translation. Keep the maximum of these bounds. When the total change in $n$ is divisible by 6 the same inequalities apply at every repetition. The starting $Y$ of each repetition is an arithmetic progression. Checking its minimum endpoint against that maximum validates the entire skip. The last pair can be performed explicitly to recover $t$.
2. **Synchronization.** For $u=0$ and $0\le Y<8P$, exactly 32 pairs carry the state into the same range. Furthermore, two starts with the same $p$ and $(n',Y')=(n+h,Y+hP)$ in the range give identical final $(n,Y)$. This finite assertion is proved by `synchronize`. For both $p$ values and all six residues of $n$, begin with the whole half-open interval. After a prefix with total increment $j$ and exponent shift $e$, $Y_{\rm current}=Y_{\rm start}+jP-e\bar L$. Split each interval at the translated cuts, compute the new label $j$, and merge adjacent intervals with equal labels. The verifier checks full coverage and the final output bounds. On every overlap with the representative $0\le Y-hP<P$, the final increments differ by exactly $h$, proving the assertion. The largest row has 27 intervals.

Consequently we may omit a multiple $s$ of 32 even-parity pairs as long as at least 33 pairs remain. At their start the actual $Y$ will be in range. It is congruent to $Y_{\rm old}-3s\bar L$ modulo $P$. Choose the representative in $[0,P)$ and change $n$ by the corresponding integral shift so the equation defining $Y$ still holds. Evaluating the next 32 pairs from this substitute gives the true $(n,Y)$ without knowing the omitted trajectory. Since agreement of $(n,Y)$ alone need not imply agreement of $t$, the implementation always reserves at least one more pair after the 32 synchronizing pairs and explicitly evaluates the final pair.

## 5. Outcome and scope

The first nine multiplier-7 entries pass. At the tenth, $t=1$ and the checked integer inequalities give

$$
 1.33 < (Y-P)/P < 1.34 < 1.60 < (\bar D_7-P-\bar L)/P < 1.61 .
$$

Thus **$V_I\ge 2B_{n+2}$** at the stated halt level $n$. The final zero row enters the prehalt case and then F1. This completes the finite proof for line 295, subject to the explicit dependencies in [BRIDGE.md](BRIDGE.md). The verifier checks that all $I-K$ compressed entries preceding this one were accounted for exactly once in individual updates, repeated cycles or synchronized blocks.


## 6. What has been checked

### Formal proof components

The group uses the same printed table throughout. [Raw295](../../proof295/Raw295.lean) writes a one on the last transition. [Transfer295](../../proof295/Transfer295.lean) proves that a finite `Writes` path from the stated queue seed to the gate yields a first halt with the final transition counted. [Read295](../../proof295/reader/Read295.lean) proves that an emitted prefix suffices for a corresponding read certificate, including any necessary extension past the writer's stopping point.

The [writer interface](writer/Interface.lean) exposes `Produced warmOutputs baseSum margin runs`. It asserts an actual path writing the whole prefix, together with parity and two-sided magnitude bounds for **every** expanded output. The formal route uses the independent review's anchor after 3,072 emissions. This is 1,024 emissions, or 1,536 exponent bits, later than the Python proof in this document. Everything through the gate is on the same trajectory.

* [Warm](writer/Warm.lean) proves that an exact queue with a stored sum and two lists for the two ends executes valid rows. [Anchor](writer/Anchor.lean) checks 1,546 such rows, the 4,604-bit anchor, level 14, register 1,272, and the success of all 3,421 compressed control steps. [Definitions](writer/Definitions.lean) contains the actual executable controls.
* [Bands](writer/Bands.lean), [Pairs](writer/Pairs.lean) and [Rows](writer/Rows.lean) prove the error bound, the repeated-pair induction and all required singleton cases. The sum band keeps $N$ of slack on each side. This absorbs the additive error in an individual output. [Sound](writer/Sound.lean) shows the explicit retained front is always a prefix of the full queue, so every successful control step can be realized.
* [Certificate](writer/Certificate.lean) exports `Bell295.Writer.produced` with axioms `propext`, `Classical.choice` and `Quot.sound`. [ChunkEq](writer/ChunkEq.lean) exports `Bell295.Writer.literalRuns_eq` with `propext` and `Quot.sound`. The latter checks the constructor and both fields of every literal batch against the proved writer. The Python generator [write_chunks.py](write_chunks.py) is outside the trusted computation.
* [Weights](gscore/Weights.lean) and [Final](gscore/Final.lean) separately prove the generic score formula from the physical gate with the same three standard axioms. The proof counts ones on the two infinite streams by stabilization of their finite-prefix counts. The exact raw timing argument in [CLOCK.md](CLOCK.md) and the time error bound in [COST.md](COST.md) are paper results with finite checks.

The group has now checked the full integration in [Solved295.lean](../../proof295/Solved295.lean). The theorem `Bell295.solved295` states `∃ n, 53561 < n ∧ FirstHalt n` from the blank tape. The Lean 4.19 kernel check reported only `propext`, `Classical.choice` and `Quot.sound`. This kernel proof uses [the group replay](../../proof295/jumps/Full295.lean) and [the group comparison theorem](../../review/orbit295/Compare295.lean). Sections 1–5 provide another check using the shorter anchor and a different synchronization proof.

### Additional endpoint and score calculations

These strengthen the unconditional halting result. See [CLOSED.md](CLOSED.md) and [AGING.md](AGING.md) for the arguments.

| Component | Verification status |
|---|---|
| [Assemble.lean](gscore/Assemble.lean) | Kernel checked. `exact_gate_of` takes an exact compressed prefix replay as a hypothesis. |
| [SumValue.lean](gscore/SumValue.lean) | Kernel checked. A gate witness gives the closed consumed sum `originalTotal` from 3,420 affine packets and two final emissions. |
| [Aging.lean](gscore/Aging.lean), [Discount.lean](gscore/Discount.lean), [Leading.lean](gscore/Leading.lean) | Kernel checked as separate modules. All further gates from the anchor have a common leading score block of 3,048 bits, with exact length determined by the total row weight. |
| [Replay.lean](gscore/Replay.lean), [Gate.lean](gscore/Gate.lean) | Kernel checked. Theorems `Check295.Exact.witnessed` and `Check295.Exact.exact_gate` locate the first gate at the stated index and level, unconditionally. |
| [Digits.lean](gscore/Digits.lean) | Kernel checked. `Check295.Exact.first_halt_digits` exhibits one raw first halt with the claimed witness and 3,048 leading score bits. |
| [Tail.lean](gscore/Tail.lean), [Cutoff.lean](gscore/Cutoff.lean) | Kernel checked. The register forces a run of 1,024 pairs at the preceding level and fixes the sum residue. |
| [Residues.lean](gscore/Residues.lean), [SumResidue.lean](gscore/SumResidue.lean), [LowCheck.lean](gscore/LowCheck.lean), [LowScore.lean](gscore/LowScore.lean) | Kernel checked. `Witness.score_low` gives the 3,072 trailing score bits. `Witness.power_low` gives the bottom 3,071 bits of the total row weight. |
| [FullScore.lean](gscore/FullScore.lean) | Kernel checked. `Check295.Exact.scored295` combines both ends of the score and the exact binary scale on the same raw first halt. |
| [Time.lean](gtime/Time.lean), [Exact.lean](gtime/Exact.lean) | Kernel checked. `Check295.Exact.first_halt_clock` charges each raw step from the blank tape, including the last transition. |
| [Telescope.lean](gtime/Telescope.lean) | Kernel checked. `Bell295.Clock.elapsed_estimate` bounds the error in the leading quadratic time term on every successful path satisfying explicit size hypotheses. See the [derivation](COST.md#4-independent-lean-bound-with-an-explicit-allowance). |
| [Examples.lean](gtime/Examples.lean) | Kernel checked without axioms. The arithmetic clock agrees with the 73 row fixtures from C++. |

### Attempts to falsify the conclusion

An exploratory 400-output approximation was discarded. It had no uniform margin argument for the whole exponent range. A second risk was an unverified pending-test count after a synchronization. The verifier always evaluates the extra pair required in Section 4. A third risk was treating arrival at $x=1$ as an ordinary down pair or silently deciding an omitted boundary value. The direct test simulator was corrected to perform the pending test at that arrival. The literal and accelerated updates now agree on all tested equalities and neighbours.

[The separate arithmetic audit](../../review/orbit295/README.md) uses the 3,072-output anchor, binary logarithm bounds by squaring, a rational approximation for separation and a 20-pair interval proof. The run agrees on $I$, the level and the first halting branch. It was an independent implementation with knowledge of the prediction.

[raw_check.cpp](raw_check.cpp) parses the printed table and checks line 295 when the optional snapshot is present. It compares the entire nonblank support to predicted raw checkpoints. The seed is reached after 53,561 transitions. The next three rows take 130,489, 9,889,418 and 30,570,500 more transitions respectively. Tests at level 3 with $x=1$ include front 36 returning safely, 38 halting after 1,400,598 steps with 670 ones, and 39 halting after 1,477,323 steps with 686 ones. These last inputs use explicit artificial checkpoints. The checker makes no prediction at 37. It also takes second differences in a queue member away from the front to isolate the seven quadratic coefficients in [COST.md](COST.md). All 74 paths, 13 scores and seven second differences pass.

### Reproduction

From `teams/G`, using Python 3.10 or newer with assertions enabled, C++17, and Lean 4.19 with Std for the formal modules, run

```sh
python3 verify.py
python3 -m unittest -v test_certificate test_extent test_clock test_artifacts
python3 prior.py
python3 extent.py
python3 aging.py
python3 cost_audit.py
mkdir -p scratch
c++ -std=c++17 -O3 -Wall -Wextra raw_check.cpp -o scratch/paths
python3 clock_check.py scratch/paths
./build-lean.sh
./build-lean.sh gscore/Weights gscore/Final
```

The optional `prior.py` reports which historical archives are present. The first command alone checks the main integer certificate in a few seconds under normal load. The tests compare 4,096 post-anchor entries with an uncompressed writer and actual Fibonacci numbers, check signed floor sums against direct summation, test cut endpoints including the synchronization boundary, and rederive the sparse sum modulo two unrelated moduli using repeated doubling. The low score bits are also recovered from the last 700 pairs starting from two arbitrary sums. [test_artifacts.py](test_artifacts.py) compares the two different anchors modulo $2^{3072}$ and checks that the Python generators reproduce the five published Lean data files byte for byte in memory. Optional `python3 extent.py --terms` prints the exact signed numerator for $A$.

The main writer build uses [Queue295](../../proof295/reader/Queue295.lean), creating a local temporary build if needed. The optional score modules additionally require the group's [raw build](../../proof295/check_raw.sh) through `Transfer295.olean`. [build-lean.sh](build-lean.sh) defaults to the shared one-job wrapper and accepts `LEAN` as an override. The checked modules use no native decision procedure, admitted result or custom axiom.

For a build from source without using the adjacent `.olean` files, [check_lean.py](check_lean.py) reads the imports in `proof295`, `review/orbit295` and `teams/G`. It writes all intermediate files under `scratch/kernel` and runs one Lean job at a time. The following commands list the dependencies and rebuild the integrated first-halt proof. Replace `halt` with `writer` to check only the producer and its literal records. Use `gate` for the exact endpoint and `digits` to include the high score bits. Use `score` for the joint score theorem and `clock` for the [timed proof and fixtures](CLOCK.md#lean-verification-of-the-row-clock). The `all` target includes both extensions, the integrated halting proof and the independent proof of the score formula.

```sh
python3 check_lean.py --plan halt
python3 check_lean.py halt
```

## 7. Scope of the prior-work check

This is a [dated holdout list](https://wiki.bbchallenge.org/wiki/Holdouts_lists). In the tracker snapshot used for this calculation the table has a blank status and category “Bell-like”. The [DeepMind word-run reduction](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH.lean) and its five parts contain the earlier macro machinery used here. In particular, the predictors and the Fibonacci thresholds are theirs. [BusyCoq's TM226](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/Eqv_v3.v#L4651-L4666) proves halting equivalence with `1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA---`. Equivalence by itself leaves the outcome open. The group's [twin proof](../../review/twin295/Twin.lean) addresses that variant separately. The count and score formulas here apply to line 295.

The list used here has SHA-256 `7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca`. [prior.py](prior.py) checks pinned Git blob identifiers against supplied source files and can read optional archived repository trees and pull metadata. Run `python3 prior.py --help` for the source directory options. The original search used the cached [BusyCoq pull requests](https://github.com/ccz181078/busycoq/pulls) through #151 and [DeepMind pull requests](https://github.com/google-deepmind/cryptids/pulls) through #102. The 151 and 97 cached title/body records respectively contain no match for either transition string up to the final action, `TM226`, or “Bell-like”. This search does not rule out unpublished work, unindexed proof files or other encodings. No worldwide priority is claimed.

The contribution here is the explicit producer/reader split, proof that a finite prefix suffices, the threshold and synchronization certificate, identification of the decisive tenth multiplier-7 event, the kernel-checked producer and the separate size analysis. The independently developed group components are linked above.
