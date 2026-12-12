# A time and score interval for line 135

Let \(T\) be the number of raw transitions from blank through the halt of
`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`. Let \(N\) be the number of ones on that final tape. Use \(E\) for the **absolute** exponent just before the producer's large test at \(R=588414686\), as in [the phase proof](ANALYSIS.md). In particular, for \(U=2^{408502138}\),
\[
 1.09U<E-4599<1.10U.
\]
The [finite integer expression](formula.py) for this exponent has \(408502139\) binary digits when evaluated. Equivalently \(2E=3(F_{R+4}-D-9)-(R-1)-4K\), where \(K=272334777\) and \(D\) is the sum of the first \(K\) original items.

**Unconditional bounds.** Both \(N\) and \(T\) lie strictly between
\[
             2^{2^{2^{1048576}}}
       \quad\text{and}\quad
             2^{2^{2^{408502139}}}.
\]
More precisely, put
\[
 s=166.042571003845641347598633,\qquad
 u=332.085142007691282695197266 .
\]
Then
\[
 \frac{\log_2 N}{2^E}<s+10^{-24},\qquad
 \frac{\log_2 T}{2^E}<u+10^{-24}.
\]
The ordinary halting test on the multiplier-seven entry produced at \(R\) is a deadline. **If the machine reaches that test**, the same ratios are strictly greater than \(s,u\), respectively. In that case the binary lengths of the binary lengths of \(N,T\) are exactly \(E+8,E+9\). The lower endpoints \(s,u\) require this additional hypothesis. An earlier exceptional halt is allowed in the unconditional bounds.

This is a mathematical argument using the integer checks in [upper.py](upper.py) and the local raw paths proved in Lean. Run `python3 -B upper.py` from this directory, or supply the path to a fresh C evaluation log from the phase proof. The script verifies the small interval calculations and inventories the proof sources. Recomputing the large phase itself requires the separate C evaluation.

## 1. Continue the register calculation past an earlier halt

We count a sequence of register operations, all the way up to the deadline. Its prefix up to the first terminal test is the actual trajectory. Later operations, if any, serve only to bound the number of earlier operations.

Keep the front updates of section 4 of the phase proof at every successful test, including the merges and shifts. Whenever an earlier test would halt, **for the count only**, increment the front by one and set the register to 2. No output list is needed beyond the first halt. The elementary operation on the front and register gives a well-defined continuation because the entire original input through the deadline was supplied by the first pass. If the computation actually halts, we have no need of a literal continuation on the tape.

The proofs of sections 4–6 still apply to this count. The replacement is the ordinary front increment and an even register, so all pending tests, crossing targets, delay choices and bit updates follow the same grouped argument. This remains valid inside a group, on the possibly perturbed or merged front. Every replacement has the same crossing bound as a successful test. No replacement can occur at \(y\ge10\), where the high-level drift proof is used. The first four entries checked just **before** the terminal window exclude any exceptional group straddling its start. Inside the window, all comparisons are separated as in section 6. Consequently the counted sequence always reaches the deadline with the *same* \(n,t,y\), even if it differs from the raw trajectory earlier.

Let \(i\) be the index of the deadline item, counting the four seeds and starting at zero. Since the first pass emitted \(F_{R+4}-D-9-K\) items before the large row and the row has two preparatory outputs,
\[
       i=F_{R+4}-D-9-K+6=\frac{2E+(R-1)+K}{3}+6<E .
\]
Write \(n_*\) for the reader level at this index. The final delay is 1, so we have physical level \(n_*\), register 1, just before testing this item. In particular the front has no outstanding increment. With the notations \(C,L,h,q_*\) of the phase proof,
\[
 \begin{split}
   Q&=q_*2^{E-4599+2},\\
   y_*&=n_*-C-(E-4599+2)L,\qquad 1.888149<y_*<1.888150,\\
   n_*&=6\left\lfloor\frac{(E-4599)L}{6}\right\rfloor+6637.
 \end{split}
\]
For the last equality, \(C+h+2L+y_*\) must be an integer. The scaled proxy gives exactly 6637, with error less than one, and the phase is far from both ends of \([0,6)\). For later estimates \(n_*<14E\) follows already from \(n=7132\) at index 3076 and the maximum advance 14 per group.

## 2. Count the pairs without predicting any earlier exceptions

Let \(D_*\) be the sum of the first \(i\) original items, excluding the deadline. Denote by \(A\) the number of pair rows through this cut and by \(B\) the number of actual take operations in the counted sequence. A merge reduces the latter count relative to \(i\). Let \(S\) be the number of successful or replaced zero tests and \(J\) the number returning at 4. Then \(B\le i,\ J\le S\le 2i\). Tests on a merged front use only the remaining slots of the first item. The shifts transfer a unit to the second item without adding any test slots.

The sum of all taken front values is \(D_*+S\). Indeed a merge replaces two fronts by their sum plus one, a shift adds one to the second front, and every other successful or replaced test adds one to the first front. There is no perturbation across the terminal cut. A pair raises the register by 2, a take adds its actual front plus 2, and a successful or replaced test raises it by 1 or 3. The upward operations from level 1 subtract \(F_{n_*+4}-5-(n_*-1)\) in total. Thus the register displacement from 5 to 1 gives
\[
        2A=F_{n_*+4}-D_*-9-(n_*-1)-2(B+S+J).                  \tag{1}
\]

Section 3 of the phase proof bounds the relative errors of the entries after the writer anchor by \(2^{-4500}\). Their ideal values telescope, since each is the difference between consecutive ideal sums. The seed and 3,072-output prefix has sum below \(2^{5000}\), checked in `upper.py`. It follows that
\[
 \left|\frac{D_*}Q-1\right|<2^{-4000},
 \qquad |F_{n_*+4}-Q\phi^{y_*-1}|<1 .
\]
The second inequality follows by Binet's formula. In particular \(Q<2^{E+8}\), and (1) implies
\[
 \left|\frac{3A}{2^E}-
       \frac{3q_*}{2^{4598}}(\phi^{y_*-1}-1)\right|<2^{-3900}. \tag{2}
\]
Here the linear terms in (1) are below \(30E\), negligible on division by \(2^E\).

## 3. Bound every live queue

At the level of complete rows the level never decreases. Steps to the preceding level *inside* some rows are included in the cost of that row. There are fewer than \(18E\) nonpair rows in the count, including the terminal test, by \(n_*+B+S<18E\). In the actual computation there are at most \(A\) complete pair rows. If the deadline test is reached there are exactly \(A\).

Put \(W=2^{E+32}\). All levels \(r\) at row entrances satisfy \(r\le n_*\), and \(B_{r+2}<F_{n_*+5}<3Q\). The latter bound uses \(y_*<2\) and Binet. Each old front involved before the deadline is bounded by \(D_*+2i\) including possible merges and shifts. The deadline value is below \(8Q\), and the separated window excludes a group reaching across this entry. After a take the register is the old width plus the front plus 2. Pair steps go at most one past the width, up operations decrease the register, and all other successful returns have register 2 or 4. In particular all these individual front values, registers and Fibonacci cutoffs are below \(W/1000\).

Let \(q\) denote the sum of the physical queue, initially 49. Every successful complete row leaves \(q'\ge q\). A take emits \(q+B_{r+2}\), at least the removed front. All tests, including merges, raise the total of old entries by one and emit positive entries. The other rows only add entries. For a pair row the formula is
\[
       q'=8q+2B_r+3x+B_{r-1}-4,\qquad
       q'\ge8q,\qquad q'+W\le 8(q+W).
\]
For any other successful row \(q'+W\le 2^{10}(q+W)\). To see the latter bound, put \(Z=q+W\). There are at most six outputs. The following generous bounds for their individual sizes, in units of \(Z\), follow by addition in the [ordinary](../../reader/Queue295.lean) and [exceptional](../Exceptional135.lean) formulas.

| Branch | Bounds in order of generation |
|---|---|
| up or take | 2 |
| small | 5, 8 |
| middle | 1, 8 |
| large | 1, 2, 32, 40 |
| `mergeB` | 5 |
| `mergeZM` | 1, 16, 24 |
| `shiftLow` | 1, 8 |
| `shiftHigh` | 1, 2, 36, 48 |
| `restore2Z` | 1, 2, 6, 10, 24, 48 |

For instance, in `restore2Z` the reversed intermediate list \(B\) has sum at most \(4q\) since the first two outputs are \(q\) and at most \(2q\). The next three are bounded by \(B.\mathrm{sum}+z,\ 2B.\mathrm{sum}+z,\ 4B.\mathrm{sum}+4z+B_r\) with \(z=B_{r+2}\). The final up adds the preceding live total plus \(B_{r-1}+4\). These are within the table limits. In all cases even six outputs of size \(64Z\) together with the old entries and \(W\) are below \(2^{10}Z\).

The product estimate now gives \(\log_2(q+W)<3A+190E\) at every real row entrance including the first terminal test. If the deadline is reached, its incoming \(q\) also satisfies \(q\ge 2^{3A}\).

## 4. A quadratic cost bound including the extra branches

The assertion `BR k` contains a **lower** bound on the number of steps. To obtain an upper bound we count the particular paths constructed in the proofs. This is the same method as the [ordinary clock derivation](../../../teams/G/CLOCK.md). We also need the extra branches and can use a much looser constant here.

For an encoded base state of mode and two stacks \(L_0,R_0\) use the integer size
\[
                   m=1+|L_0|+|R_0|
\]
in *tokens*. Each P or Q block of one unit has two tokens, and each separator has one. An `encBlocks` or `revL` list of total \(g\) and length \(\ell\) contributes \(2g+\ell\) tokens. The corresponding `encStream` and `encDrainTail` contribute \(g+\ell\). A nonempty `encStreamNoEnd` contributes \(g+\ell-1\). These identities follow directly from [Raw295](../../Raw295.lean), [Hub295](../../Hub295.lean), [Streams295](../../Streams295.lean) and [Extras135](../Extras135.lean). At a row entrance
\[
       m=2+2q+\ell+2x+|\mathrm{baseT}(r)|\le4(q+W),
\]
because \(\ell\le q\) and the recursive tail length is at most \(F_{r+5}\). The latter follows by induction using \(B_r+2=F_{r+3}\).

We split the paths at the following operations. Each takes at most \(2^{30}m^2\) transitions and finishes with at most \(2^{10}m\) tokens, counting the extra unit in the definition of size. We handle the terminal two literal transitions separately. Unexamined tails contribute identically at entrance and exit. Each of the following estimates uses the **entrance** size of the particular operation.

* The constant paths in [Atoms295](../../Atoms295.lean) and the literal turns in `Extras135` use fewer than 1,024 transitions and add fewer than 32 tokens. The single-letter sweeps of `Hub295` use rates at most 37 per unit. The core and both multiple bounces there have their full durations in their statements. Each parameter, repetition count, list sum and length in those durations is bounded by \(m\), by the input encoding. The bounce increases the sum of P multiplicities by at most twice the repetition count, with the list length unchanged.
* For `sARB_sweep_encBlocks`, `sEL1_r1_4_sweep_revL_step`, `sARA_sweep_Q`, `sEL1_00_drain_to_hub` and `sEL1_10_flush_revL` use section 2 of the clock derivation. Their durations are linear with coefficients below 100 and constant term below 100. The displayed outputs replace each list or repetition by a stack with at most twice its former token count plus a fixed number below 16.
* For `eatStream_nonempty` and `hub_drain_list` use section 3 of that derivation. The first duration is \(50g^2+63g+44p+6\ell+15\), where \(p\) is the first moment of the stream. The second is \(50(H+g)^2+93H+137g+44p\), with initial multiplicity \(H\). Here \(p\le\ell g\), and all counts and sums are bounded by \(m\). Both output stacks have size below \(16m\) by their statements.
* For `climbTk_pass` the clock gives \(C_k+50(B_k+1)a\), with \(C_0=159,C_1=412\) and
  \(C_k=C_{k-2}+50B_k^2+152B_k+57B_{k-1}+224\).
  Since \(B_{k-2}+1\le(B_k+1)/2\), induction gives \(C_k\le1024(B_k+1)^2\). The entrance contains Q multiplicity at least \(B_k+1\) and P multiplicity \(a+1\). At exit the P multiplicity is \(a+B_{k+1}+2\), and \(B_{k+1}\le2B_k+2\). The new tail `baseTm1 k` has size at most \(8(B_k+1)\) by the same tail estimate as above.
* Two additional stream operations are `hub_eat_stream_to_arb` and `hub_eat_stream_to_hub`. Their output sizes are below \(16m\) by their statements. They start with a multiplicity \(H\ge2\) and call a multiple bounce \(H-2\) times in the notation of the clock. The subsequent recursive paths `hub_eat_stream_mid_to_arb` and `hub_eat_stream_mid_to_hub` process the remaining positive items one at a time. Each recursive step for an item \(a+1\) uses at most one multiple bounce, with \(\max(0,a-1)\) repetitions. The remaining calls in that step are at most three fixed turns or sweeps of the types `hub_r1_2_step1`, `hub_r1_2_step2_r13`, `hub_r1_2_step2_r12_r13`, `hub_mid_to_arb_end` and `hub_sweep_to_arb`. The first three and the last are linear by the sweep formulas, with the extra `r12_r13` case using a 202-step turn. The `arb_end` case uses three P sweeps, one block sweep and fixed turns. The accumulator \(p\) increases by at most the item being processed, `last` is at most that item, and the list `ms` appends the preceding `last` plus one. Thus throughout, the scalar arguments, list sum and length in these sweeps and bounces are each at most \(4m+8\), allowing for a terminating 2 in the list. There are at most \(m+1\) items and the **sum** of all bounce repetition counts is at most \(m\). For a count \(j\) the bounce duration is at most \(2^{15}jm\) by the hub formula, and each linear sweep or turn costs at most \(2^{15}m\). The initial fixed turns and sweep cost below \(2^{16}m\). This proves the announced quadratic bound.

For clarity about composition, the [source inventory](upper.py) starts at the six complete rows, the ordinary gate and the seven exceptional rows. It finds 41 terminal operations in this decomposition including `final_two`, and 88 intervening proof declarations. The latter are finite case splits and straight compositions, with the recursion already included in the operations above. The casts `mono` and `cast_dst` preserve a constructed path's duration. Equalities used to compose `BR` paths are equalities of base states, so stack token counts also match. Concatenations add the durations. There are 497 textual `trans` occurrences, including unused alternatives. Two helpers `four` and `stopAt` take a path argument and append one upper path or one `final_two`, respectively, at five call sites. Charging an additional join there suffices.

A loose bound of \(2^{1024}\) operations per whole row follows even allowing reuse of intermediate paths. In declaration order each binary join at most doubles the largest available expanded path length. One can charge the joins for the two path-taking helpers at their call sites since each uses the argument once. There are fewer than 1,024 such joins. This count is a direct inspection of the named proofs, with the script providing the list inventory and occurrence counts. It does not assume any complexity bound on Lean's reduction engine.

Consequently a row entering at size \(m\) uses fewer than \(2^{2^{1040}}m^2\) raw steps, and every resulting encoded size is below \(2^{2^{1040}}m\). Indeed after \(j\) operations the size is at most \(2^{10j}m\), and we can sum the corresponding duration bounds for \(j<2^{1024}\). To count final marks, the terminal paths have one-stack tokens \((0,0),(1,0),(2,0),(0,1)\) on the `BaseL` side and the usual `SegR` tokens on the other side. Each contributes at most three ones. The mode and final two transitions add at most four more.

The number of complete rows plus terminal test is below \(A+18E<2^{E+12}\) by (1). Including the initial 60,454 transitions and using \(E>2^{408502138}\), we get
\[
                    \log_2 N<3A+500E,\qquad
                    \log_2 T<6A+500E .                         \tag{3}
\]

## 5. Lower bounds and the integer check

All three possible terminal paths preserve at least the incoming live sum \(q\) as final marks. In `bounce_M2_halt_gt`, `bounce_M2_halt_x1` and `bounce_M3_halt_gt` the left token stack at `sARA` contains `revL` of a list containing the entry \(q\). This entry is `enter1` or its equivalent `g` in the exceptional proof. Each unit of this entry has two Q tokens contributing two ones in total. The literal `final_two` preserves the entire stack after the initial \((0,1)\). Also, each terminal test begins with `sweep_one` and `bounce_S_x1_gt`. The latter uses `bounce_S_x1_climb_mid` with `eatStream_nonempty` on the entire list of total \(q\), costing at least \(50q^2\) by the duration formula above.

At the [unconditionally verified long prefix](SUPER.md), \(q>2^{2^{2^{1048576}}}\). Monotonicity from section 3 gives the claimed unconditional lower bounds at the first terminal test. If this test is the deadline, then \(q\ge2^{3A}\), giving in addition \(\log_2 N\ge3A,\ \log_2 T\ge6A\).

It remains to evaluate the short expression in (2). The proxy for \(y_*-1\) is the signed gate margin plus the cut \(D_7-1-L\). The phase proof gives error below \(2^{-100}\). In `upper.py` add and subtract that tolerance, rounding outward to multiples of \(2^{-112}\). At scale \(2^{256}\), enclose \(\phi=(1+\sqrt5)/2\) by integer square root. Taking 112 successive square roots, always rounding the lower endpoint down and the upper endpoint up, encloses \(\phi^{2^{-j}}\) for \(1\le j\le112\). Multiplying the factors selected by the binary digits of each bound, with outward rounding, therefore encloses \(\phi^{y_*-1}\). The result is between 1.533 and 1.534.

Finally the script multiplies this interval minus one by \(3q_*/2^{4598}\), enlarges each end by \(2^{-3000}\), and checks integer floors after scaling by \(10^{24}\), both directly and after doubling. This allowance exceeds the error in (2) plus \(500E/2^E\) in (3). It gives the stated \(s,u\) and the endpoints one unit higher at the chosen scale. Since \(E+9<2^{408502139}\), the coarser triple-exponential upper bound follows as well.
