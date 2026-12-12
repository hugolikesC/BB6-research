# Exact symbolic step count for the line 295 machine

[clock295.py](clock295.py) gives an exact clock for the [queue table](BRIDGE.md). The separate [Lean clock](gtime/Exact.lean) proves an exact first halt by sums of raw path durations. This supplement derives the expanded polynomials and the pair acceleration on paper. The earlier Lean halting proof is independent of both calculations. The final transition is `1RZ`. This document determines the time of one machine by a finite expression. A much shorter [size computation](SIZE.md) determines its bit length without expanding the expression.

## 1. The expression

Besides the level $n$, register $x$ and oldest entry $v$ when needed, store three numbers for the live queue. In **newest-first** order $A=(A_0,\ldots,A_{l-1})$, they are

$$
 q=\sum A_j,\quad l=|A|,\quad m=\sum jA_j .
$$

Adding a new entry increases $m$ by $q$. Inserting an old entry $v$ increases it by $lv$, and removing the oldest decreases it by $(l-1)v$. These rules prove the summary operations `new`, `old` and `pop`. The two Fibonacci cutoffs $a=B_{n-1},b=B_n$ follow [the main proof](RESULT.md). Define two more registers $c=C_{n-1}, d=C_n$ by

$$
 C_0=159,\quad C_1=412,\quad
 C_n=C_{n-2}+50B_n^2+152B_n+57B_{n-1}+224\quad(n\ge2).
$$

These are the climb durations, distinct from the logarithm constant in the main proof. `Level.up` and `Level.down` implement the recurrences and their inverses.

Use the following finite expression for the time and the score.

1. Compute original entries $V_0,\ldots,V_I$ from the writer in Section 2 of [RESULT.md](RESULT.md), interpreting each emitted value as an integer using [the table](BRIDGE.md). For a long pair run, its starting sum and the first $k$ pairs give the $(k+1)$st pair by the closed form in [SIZE.md](SIZE.md). The 6,241 records together with the exact initial entries specify every requested $V_i$. Prepend the four seeds $4,4,12,26$ to this stream.
2. Start the clock at **53,561**, with $n=1$, $x=4$ and $(q,l,m)=(46,4,32)$. The current front is the first item of the stream. Apply `row` in [clock295.py](clock295.py) to the current registers, adding the returned duration each time. For a permanent take at $x=b+1$ advance to the next original item. A successful zero test increments the current front without advancing the stream. No other complete row changes that front.
3. Whenever $2\le x\le b$, replace the next $k=\lfloor(b+2-x)/2\rfloor$ pairs by **one** multiplication by `pair_matrix(F)` raised to the $k$th power on the column
   $(1,q,l,m,x,q^2,qx,x^2,lx,T)^\top$.
   Here $T$ is the accumulated time. Each pair has $q'=8q+3x+a+2b-4$, $l'=l+2$, $m'=m+5q+b+x-3$ and $x'=x+2$. Expanding products gives the rows of that matrix. Its last row adds the polynomial `pair` below. Binary powering is implemented in `pairs`.
4. At the first terminal result, return the clock including this last duration. Return the score from Section 4 of [SIZE.md](SIZE.md) using the summary just **before** the terminal call.

The proof of termination is the halting certificate. There are $n_{\rm halt}-1$ uppers, $L=I+4$ takes and at most $2L$ successful zero tests. Each maximal run of pairs ends at an upper or a take. Thus even the number of instructions of this integer expression is bounded by $2n_{\rm halt}+5L+5<2^{844}$, independently of the far larger step count. We keep its huge integer powers symbolic. Neither the raw computation nor the sequence of $I$ individual reads was run to completion one by one.

## 2. Elementary duration rules

The references are to the explicit proofs in [proof295](../../proof295/RAW.md), with the segment notation inherited from the pinned [Google DeepMind reduction](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH). We add lengths in each `trans`. A `mono` or `cast_dst` changes no duration. Labels such as `BR 40` are only lower bounds. The terms used here come from [Atoms295](../../proof295/Atoms295.lean) and the *exact* sweep and repetition formulas of [Hub295](../../proof295/Hub295.lean).

For a list of sum $q$ and length $l$, put

$$
 \operatorname{hub}(u,p,q,l)=u(50(p+q)+44l+93+50u),\qquad
 \operatorname{sub}=\operatorname{hub}-54u,\qquad
 \operatorname{core}(p,q,l)=50(p+q)+44l+42 .
$$

The first two count `hub_multi_bounce` and `subhub_multi_bounce` and the last counts `universal_bounce_core`. An omitted list has $q=l=0$. The five basic sweep rates on P, Q, Q behind 10, 20 behind 10 and Q behind 10,10 are respectively $13,37,7,6,15$ per item.

The following rows collect all list operations needed from [Streams295](../../proof295/Streams295.lean). All lengths in a row refer to its argument list. The third column gives the induction or addition used to obtain the expression.

| Operation | Duration | Derivation |
|---|---:|---|
| `sARB_sweep_encBlocks` | $13q+8l$ | P sweep and 8 for each separator |
| `sEL1_10_flush_revL` | $7(q+r)+6l$ | Q sweep with initial count $r$ and one 20 per separator |
| `sARB_01_bounce_r13` | $20r+49$ | $13(r+1)+28+7r+8$ |
| `sARB_01_bounce_chain_r13` | $20(q+r)+14l+49$ | Same turn between the two block sweeps above |
| `sARB_r3_r12_wrap` | $13r+21$ | P sweep then the 21-step wrap |
| `sEL1_r1_4_sweep_revL_step` | $37(q+r)+36l+73$ | Base $37r+73$, each preceding positive item $u$ costs $37(u-1)+73$ |
| `sEL1_r1_4_sweep_chain_H` | $37(q+H+r)+36l+71$ | If $H>0$ add $37(H-1)+35$ to the preceding row. At $H=0$ use the 71-step turn, splitting off the first item when nonempty |
| `chain` in the clock | $37(q+H+r)+36l+87$ | Includes 16 further steps for `to_arb_H` |
| `sARA_sweep_Q` | $15r$ | One 15-step transition per Q |
| `sARA_20_r2_r1*` | $20r+36$ | $6+13r+13+7r+17$ for either suffix |
| `sARA_nil_r2_r1*` | $20r+61$ | Same with 42 replacing 17 |
| `turn` or `sEL1_00_drain_to_hub` | $35(q+r)+36l+71$ | Initial 10, one Q sweep for each count, $l$ turns at 20, one terminal turn at nil |
| `hub_r1_2_step1` | $50(p+r+q)+44l+265$ | $16+13(p+1)+8+13q+8l+13(r+1)+107$ then the chain with $H=p+1$ excluding its final 16 |
| `hub_r1_2_step2_r13` | $50(p+r+q)+44l+345$ | One extra P, and 174 replacing 107 |
| `hub_sweep_to_arb` | $13(p+r+q)+8l+37$ | Two P sweeps and block sweep with 16 and 8 |
| `subhub_r12_step1_nil` | $50r+70$ | Wrap, zero-count bounce, $37r$ |
| `subhub_r12_step2_nil` | $50r+200$ | $13(r+2)+174+37r$ |
| `sEL1_01_20_to_Z_turn_nil` | $20r+152$ | $47+13(r+2)+28+7(r+1)+44$ |
| `sweep` from [Front295](../../proof295/Front295.lean) | $20(q+x)+14l+28$ | Block sweep, $13x+28$, flush with $r=x-1$, then $6+1$ |

For `climbTk_pass` the duration with arguments $(k,u,d)$ is $C_k+50(B_k+1)u$, independent of the carried tail and $d$. In the two base cases, add the displayed sweeps, fixed turns and one subhub step when $k=1$. This gives $159+50u$ and $412+100u$. At $k\ge2$ put $w=B_k$. The recursive path adds

$$
 \operatorname{sub}(w,u+1)+\operatorname{wrap}(u+1+2w)
 +C_{k-2}+\operatorname{bounce}(B_{k-1}+1)
 +37(u+2w-B_{k-2})+47 .
$$

Substitution of $w=B_{k-1}+B_{k-2}+2$ gives the claimed recurrence. `finish` in the code applies `finish_hub_climb` literally in the order of its nine component paths.

## 3. Why the first moment suffices

In `eatStream_nonempty` let $j$ be the number of items before the current positive item $w$ and $P$ their sum. The first item costs $134$ if $w=1$, otherwise
$\operatorname{hub}(w-2,0,2,1)+295+26w$. Both simplify to $50w^2+63w+21$.

For a later item the accumulator is $H=P-1$, and the previous item plus the intervening list have sum $P$ and length $j$. Substituting the sweep table in `eatStream_step` gives a common prefix of $100P+44j+76$. The suffix adds 43 when $w=1$. Otherwise it adds

$$
 100P+44j+204+26w+\operatorname{hub}(w-2,P,P+2,j+1).
$$

Thus either case costs
$50((P+w)^2-P^2)+63w+44jw+6$.
Summing proves the formula for the whole nonempty stream, including any appended argument,

$$
 \operatorname{eat}(A)=50q^2+63q+44m+6l+15 .
$$

For `hub_drain_list` the initial cost is $50H^2+93H$. The $j$th item adds
$\operatorname{hub}(w,2H+P,P,j+1)$, or
$50((H+P+w)^2-(H+P)^2)+(44j+137)w$.
Therefore

$$
 \operatorname{drain}(H,A)=50(H+q)^2+93H+137q+44m .
$$

The two operations called `turn` and `drain` in the code are distinct. For the pair of data $(msL,cL)$ obtained by `revL_split_head`, the identity $msL+[cL]=[H]+A$ with list concatenation gives the same total $H+q$ and $|msL|=l$. Consequently the intervening stack rearrangement costs `turn(H,A)`.

## 4. Composition and branch audit

Here [clock295.py](clock295.py) itself is the arithmetic part of the proof. Its summands follow the listed paths, sometimes grouping terms common to both sides of a split. Use $j$ for the current queue level. The parameter `k'` of the S, M1 and M2 lemmas is $j-2$. All inputs other than the indicated oldest entry are read from the current summary.

| Clock expression | Path counted |
|---|---|
| `up_cost` | `sweep` then `bounce_S1` or `bounce_S_gt` |
| `take_cost` | `sweep`, `bounce_S_eq_mid`, `sEL1_01_to_Z_finish_cons`, `sweep_z`, `bounce_Z1_cons` or `bounce_Z_gt_cons` |
| `middle_cost` | `sweep`, `bounce_S_mid` with the two cases $x<b$ and $x=b$ |
| `small_cost` | `sweep_one`, `bounce_S_x1_lt` with $v<b-1$ or $v=b-1$ |
| `enter_cost` | `sweep_one`, `bounce_S_x1_climb_mid` and the finish in `bounce_S_x1_gt` |
| `m1_middle` | `sweep` and `bounce_M1_mid`, splitting its argument at $b,b+1,b+2,B_{j+1}$ exactly as in the raw proof |
| `m1_upper` | `sweep`, `bounce_M1_climb_mid` and `bounce_M1_gt` |
| `m2_middle` | `sweep_m2`, both alternatives of `bounce_M2_mid` and their shared `m2_m3_hub_finish` |
| `gate_cost` | `sweep_m2`, `bounce_M2_halt_gt` and `final_two` |

The single-line helpers above supply each summand. For example, the M2 final upper branch reads the stream, then costs $\operatorname{sub}(z-1,1)+\operatorname{sub1}(2z-1)+47+13(2z+1)+713+10+30z$ before the last two transitions. The M2 middle branch's final operations are `hub_sweep_to_arb`, the 713-step turn, `turn`, and the two-part drain and final climb of `m2_m3_hub_finish`. In the S middle and small branches the subsequent upper row at level $j-1$ is counted in `row`, as it is for the large four-output case. There is no extra upper step included in a take. Its mandatory upper occurs as the next call.

These references point to [Bounce295](../../proof295/Bounce295.lean), [Last295](../../proof295/Last295.lean) and [Rows295](../../proof295/Rows295.lean). Combined with Sections 2–3, they permit checking the clock against the actual proved raw paths without trusting fitted coefficients.

### Exact polynomial check and independent runs

[clock_check.py](clock_check.py) gives the seven integer polynomials as signed monomials in `FORM`. For example `-200av` denotes $-200av$, using the variable names fixed in Section 1. It expands the clock expressions in a sparse integer polynomial ring, including all equality substitutions. A separate integer field chooses the relevant arm of the code. The comparison is equality of all coefficients. The 15 branches are one upper, one take, two ordinary pairs, two small tests, six M1 middle cases, two M2 middle cases, and the gate. The formulas collapse to one polynomial per complete row, even on branch boundaries. This algebraic check depends on the path derivation above.

[raw_check.cpp](raw_check.cpp) supplies a separate falsification test. It reports elapsed literal steps with no input from the arithmetic clock. [clock_check.py](clock_check.py) reads the explicit start of each raw path, compares its duration, and also checks the resulting number of ones. All 74 paths pass, including startup. The actual seed and its next three rows use 40,643,968 transitions in total.

```sh
mkdir -p scratch
c++ -std=c++17 -O3 -Wall -Wextra raw_check.cpp -o scratch/paths
python3 clock_check.py scratch/paths
python3 test_clock.py
```

The second Python command additionally compares the matrix powers with separate clocks for individual pairs, checks a split power at level 1199 modulo $2^{32}$, and verifies the actual queue summaries for the first 2,048 emissions.

### Parity of the full time

The climb recurrence gives $C_j\equiv1+B_j\pmod2$. Reducing the seven polynomials then gives the parity of the sum of emitted entries on each complete row, and $1+X$ at the terminal gate of sum $X$. The parity check in [clock_check.py](clock_check.py) verifies every combination of the seven input residues $a,b,l,m,q,x,v$ in each form. The emitted sum, including the first writer prefix and all later emissions, is $X+A-46$ by cancellation of the front corrections. Here $A$ is the past-entry sum in [SIZE.md](SIZE.md). Adding the odd startup time gives $T\equiv A\pmod2$. Since $n_{\rm halt}\equiv4\pmod6$, the potential identity $A\equiv F_{n_{\rm halt}+4}-n_{\rm halt}-7\pmod2$ proves that **the halt occurs on an even step**.


## Lean verification of the row clock

The theorem `Check295.Exact.first_halt_clock` in [Exact.lean](gtime/Exact.lean) states `FirstHalt exactTime` for

$$
 T = 53561 + \operatorname{elapsed}(F_{n+4}, \operatorname{seed}).
$$

The level $n$ is the exact [endpoint](gscore/Gate.lean). The functions [row and elapsed](gtime/Bill.lean) use the arithmetic queue alone. On a successful row `elapsed` charges the row and recurs with one less unit of fuel. On a gate it charges that last row. At fuel zero it still inspects and charges the current row once. Every successful row emits at least one item. The [terminal ledger](../../proof295/score/Ledger295.lean) proves
$F_{n+4}=8+A+L+|E|$, with $E$ the list of all items emitted before the gate. This fuel therefore suffices. The finite expression is too large to evaluate in full.

[Prices.lean](gtime/Prices.lean) keeps an exact number of transitions alongside the lower bounds used in the group's sweep proofs. [Branches.lean](gtime/Branches.lean) assembles the charges of the S, Z, M1 and M2 branches. [time_port.py](time_port.py) takes the local Std proofs of [Streams](../../proof295/Streams295.lean), [Bounce](../../proof295/Bounce295.lean), [Last](../../proof295/Last295.lean), [Front](../../proof295/Front295.lean) and [Rows](../../proof295/Rows295.lean) as source. It writes four proof modules under `scratch/generated/gtime`, preserving the [source attribution](../../proof295/NOTICE) and [Apache 2.0 terms](../../proof295/LICENSE). The generated terms prove the exact durations of sweeps, turns and complete rows from the same path segments. [Time.lean](gtime/Time.lean) checks their composition from the 53,561-step seed through the last transition. The kernel checks all generated proofs, including the equality of their endpoints and the arithmetic costs. It reports only `propext`, `Classical.choice` and `Quot.sound` for the exact first-halt theorem.

[Examples.lean](gtime/Examples.lean) separately checks duration, terminal flag and resulting number of ones for each of the 73 row fixtures by kernel reduction without axioms. Running `clock_check.py scratch/paths` also compares that whole file with its reconstruction from the C++ output. The tests exercise the formulas. The time theorem quantifies over arbitrary valid paths and uses the exact gate witness. Its scope excludes the matrix acceleration and the independent polynomial implementation in Python.

Run these commands in `teams/G` with Lean 4.19.0 and Python 3.10 or newer.

```sh
python3 -B check_lean.py --plan clock
python3 -B check_lean.py clock
```

Use `rows` in place of `clock` to check only the general row transfer and fixture tests with their dependencies. If the non-clock prerequisites have already been checked and compiled in the source tree, `python3 -B check_lean.py --timed-only clock` checks only this extension under `scratch/timed`. The default command rebuilds all required modules from source under `scratch/kernel`.
