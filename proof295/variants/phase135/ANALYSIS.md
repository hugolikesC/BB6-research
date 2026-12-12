# Snapshot line 135 halts from blank

**Theorem.** The six-state binary machine `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` halts from the blank tape. Its first halting transition occurs after strictly more than \(2^{2^{2^{1048576}}}\) raw transitions have been executed. The proof below establishes eventual halting. A separate [uniform strip exclusion](SUPER.md), building on a [shorter finite prefix](LARGE.md), proves the duration bound independently.

A particular multiplier-seven entry forces a halt if reached. This proof allows a halt before that entry. It therefore classifies the machine without identifying its precise stopping point. The proof combines Lean-verified local machine lemmas, mathematical estimates and exact integer computations. The full argument has not been formalized in a proof assistant.

The [full time and score bounds](UPPER.md) put both the runtime and the final number of ones strictly between \(2^{2^{2^{1048576}}}\) and \(2^{2^{2^{408502139}}}\). They give sharper upper endpoints and show what the leading logarithmic digits would be if the selected test is reached.

**Checkpoint for verification.** [The recorded full computation](evaluation.log) gives the integer `phase128 = 0x2dc1ebf412c4d52eecb891b4b248a6444`. From this directory, `python3 -B phase_report.py evaluation.log` verifies the small transcript and replays the 643-entry terminal window with that input. Section 7 explains how to compute the large phase from scratch. Section 8 combines its error bound with the final comparisons.

The table `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` has the [reflected start](../Mirror.lean) D of the [common literal machine](../../RAW.md). [Link.lean](../Link.lean) verifies the exact checkpoint at step 60,454 with level 1, oldest-first entries \([3,6,12,28]\) and register \(x=5\). Its conditional halting theorem uses the ordinary six-row reader. The ordinary reader omits some exceptional inputs. Section 4 gives further Lean-checked local rules and a separate paper argument for grouping those inputs.

We use the [queue](../../reader/Queue295.lean), the [pending-test semantics](../../reader/Pending295.lean), and the [ordinary comparison proof](../../../teams/G/RESULT.md). Write \(F_0=0,F_1=1, B_j=F_{j+3}-2, W_j=B_j+1, H(j)=F_{j+5}-j\). For an original unincremented item \(V\), a reader state \((n,t)\) tests \(V+j\) at levels \(r=n-t+1+j\) for \(0\le j<t\). A successful ordinary read selects the least \(m>n\) with
\[
                   H(m)> H(n)+V+t
\]
and moves to \((m+t',t')\). The bit \(p=(H(n)-t)\bmod2\) changes by \(V\bmod 2\), and \(t'=\operatorname{delay}(m,p')\). The initial reader is \((4,2)\), with \(p=0\). An earlier literal halt always suffices below.

## 1. A small exact prefix specifies an enormous later output

From this directory run

```sh
python3 -B prefix.py
python3 -B tail.py
python3 -B crosscheck.py
```

Keep assertions enabled. [prefix.py](prefix.py) checks the literal start, the first 3,072 outputs and a compressed part of the following sequence. Its reference sum \(q_*\) has 4,605 bits. The exponent accrued **before** this reference point is 4,599. The reader after the seed and those 3,072 outputs is \((7132,2)\), with bit zero and 3,968 successful tests.

From the reference point, every emitted value has the form \(V=dq+h\), where \(d\in\{1,3,7\}\), and \(q'=(d+1)q+h+j\) updates the current physical sum. Let \(e\) count increments by \(\log_2(d+1)\) since the reference point. For
\[
 L=\log_\phi 2,\quad D_d=\log_\phi d,\quad
 C=\log_\phi q_*+\log_\phi\sqrt5-5,\quad y=n-C-eL
\]
the ordinary comparison cuts are specified in the [line 125 proof](../PROOF.md). For the small prefix arithmetic we use the certified [2,048-bit bounds](../../../teams/G/bounds.py). All indices and exponents needed at this stage are below \(2^{840}\).

A large zero test that writes a multiplier-seven item requires \(B_{r+2}+1\le V+j\le 2B_{r+2}-2\). The first 12 such tests occur at levels
\[
154,190,203,220,233,250,296,301,309,1165,1178,1195.
\]
The farther levels checked here use 258 individual reader steps and 136,165,722 pairs of steps skipped by cycles where both crossings have \(k=m-n=1\). Such a skip cannot hide a multiplier-seven emission. Indeed \(y>D_d+1\) for a forced first crossing, hence \(y-t+j>D_d-1\) even at \(t=2\). These signs use the stated strict comparison separation.

Set
\[
                K=272334777,\qquad R=588414686,\qquad F=F_{R+4}.
\]
The index is zero-based including the four seed entries. The next three large rows are at \((K-14,R-30),(K-8,R-17),(K,R)\) in (input index, producer level) order. The last three input positions through \(K\) give

| Index | \(n\) | \(t\) | \(p\) | \(d\) | \(\lfloor 10^6 y\rfloor\) |
|---|---:|---:|---:|---:|---:|
| \(K-2\) | \(R-5\) | 0 | 0 | 3 | 1092507 |
| \(K-1\) | \(R-2\) | 0 | 1 | 1 | 1211667 |
| \(K\)   | \(R\)   | 1 | 0 | 3 | 1771247 |

In the last column the checker computes the indicated floors of the scaled proxy and separately checks the strict enclosing intervals it needs. No equality of the exact millionth floors is needed.

All inputs up to this index are produced by level 38. The direct producer through level 40 takes only 17 entries and produces over a billion outputs. The ordinary reader proof therefore validates actual production all the way to the large row at \(R\). More precisely, the argument follows the prescribed finite inputs by induction on reads. The real queue has the same currently used prefix as the reader, followed by additional entries. Newly emitted entries go behind this prefix. At \(R\) the row has four outputs with multipliers \(1,1,7,1\). The third is the item of interest.

## 2. Count the exponent without enumerating any long block

Let \(D\) be the sum of the first \(K\) original items. At the checkpoint immediately before the large row at \(R\), let \(A\) be the number of pair rows, \(S\) the number of successful zero tests, and \(J\) the number of those tests returning at 4. Since the test on item \(K\) is its first, there is no unconsumed prior increment at this point. Up rows subtract a total \(F-(R-1)-5\). Pair rows add 2 each, takes add their front value plus 2, and tests add 1 or 3. Taken front values sum to \(D+S\). The displacement of the register from 5 to 1 therefore gives
\[
 -4=-F+(R-1)+5+D+2(K+A+S+J).
\]
Up rows and takes each add one exponent unit. The other ordinary rows each add three except that a large row adds six. Thus the absolute exponent \(E\), before the two preparatory outputs, satisfies
\[
    2E=3(F-D-9)-(R-1)-4K.
\]
The decisive phase is
\[
                    h=((E-4599)L)\bmod 6.
\]

[formula.py](formula.py) produces a straight-line program of 86 instructions for \(D\). At \(K\) the early producer is in level 38 with \(x=11222699\). Its 16 removed items, corrected for any increment of the current front, give \(D=q+6802196\), where \(q\) is the current sum before emitting item \(K\). For a block of ordinary pairs let \(a=B_{r-1}, b=B_r\) and \(c=2b+3x+a-4\). One pair changes \(q\) to \(8q+c\) and \(c\) to \(c+6\). Thus \(k\) pairs take
\[
    49q\longmapsto (49q+7c+6)2^{3k}-(7c+6+42k).
\]
Singletons are even simpler. The checker confirms the index and positional exponent 408,497,534 by a separate block description, and also checks two smaller endpoints against fully expanded integers. The residue of \(D\) modulo \(2^{64}\) is 14305638261184206762.

## 3. Error bounds which do not grow with the later read length

At levels through 40 the checker bounds \(|h|,|h+j|<2^{40}\) in the sum updates. At that point \(e>1,600,000,000\). From there through level \(R\), the only old items queried are in the already known prefix through \(K\). Those values, including at most two increments, are below \(2^{409000000}\) by the prefix exponent and sum bound. All Fibonacci terms needed in the row formulas are below \(2^{589000000}\), even by \(F_i\le2^{i-1}\). A register after a take is bounded by a Fibonacci width plus the front and two. Other operations decrease it, reset it or raise it at most to one beyond a width. Inspection of the row offsets gives \(|h|,|h+j|<2^{600000000}\) for this entire part.

Dividing each sum update by its cumulative power of two and summing the geometric errors gives
\[
   |2^{-e}q-q_*|<2^{41},\qquad
   |V/(d q_* 2^e)-1|<2^{-4500}.
\]
Here \(2^{4604}\le q_*\). This estimate holds for every output under consideration, no matter how many occur in a pair block. In particular all these values are positive and strictly increasing, since consecutive ideal ratios are
\(\alpha=(d+1)d'/d\ge8/7\). The possible pairs of multipliers in the suffix are \((1,1),(1,3),(1,7),(3,1),(3,3),(7,1)\).

For a single or merged read, all tested levels are at least 7,131. Binet's formula gives absolute error below one per Fibonacci term. In a comparison at a putative cut, integral shifts below 32 and these errors are negligible compared with \(q_*\). In particular replacing an exact cut by its logarithmic counterpart is safe at a distance exceeding \(2^{-4000}\) in logarithmic units. One can use \(\log\phi>1/3\) and \(1-e^{-s}\ge s/2\) for \(0\le s\le1\). Below we use this only for comparisons with a stated margin. Near the omitted integer strips we keep all possible outcomes.

### An unconditional lower bound on the length of the verified run

Write \(U=2^{408502138}\), \(Q=q_*2^{408497534}\), and \(e_R=E-4599\). The checkpoint before the level-\(R\) large row has a number \(M\) of marked cells satisfying
\[
   1.09U<e_R<1.10U,\qquad
   \lambda(M)=e_R+4607,\qquad
   \lambda(\lambda(M))=408502139,
\]
where \(\lambda\) denotes binary length. These claims use only the finite first pass, without the high-precision phase or any exceptional cases.

Indeed \(1.621<Q/U<1.622\) follows from the explicit anchor. By Binet's formula and the position of item \(K\) in the first reader, \(F/Q\) equals \(\phi^{y_K-1}\) up to less than \(2^{-4000}\). Using \(1.771<y_K<1.772\) gives \(1.449<F/Q<1.451\). Also \(|D/Q-1|<0.0001\), since at position \(K\) the physical sum differs from \(Q\) by less than \(2^{41}\cdot2^{408497534}\), and \(D\) adds only 6,802,196. The formula for \(E\) now gives the displayed bounds on \(e_R\). The function `physical_scale` verifies the small rational estimates.

At the checkpoint the live sum \(q_R\) satisfies \(|q_R2^{-e_R}-q_*|<2^{41}\). The tape contains \(3q_R\) ones in the queue P blocks. All other marks, including three per separator and the recursively defined tail, total less than \(2^{600000000}\). The count of outputs is \(F-D-9-K<F\) by the same accounting as in section 2, and each tail term has at most \(2^{R+6}\) marks. Therefore \(4\cdot 2^{e_R+4604}<M<8\cdot 2^{e_R+4604}\), proving both length formulas.

A raw transition adds at most one 1. Thus **line 135 executes strictly more than \(2^{2^{408502138}}\) raw steps** on blank before any possible halt. This is a lower bound for an actual finite prefix. It does not require or imply that the run terminates.

## 4. Keep the exceptional integer cases

The [standard row transfer](../../Transfer295.lean) alone does not justify ignoring the omitted strips. We instead group at most two original items before returning to the ordinary reader control. A *boundary* below means a state just before processing an original item, with no residual increment of that or any later original entry. The pending tests are part of this processing.

For a test at level \(r\), abbreviate \(b=B_r,c=B_{r+1},z=B_{r+2}\). The actual front is \(v=V+j\), and the next unmodified original entry is \(w\). In the following table only the old part of the queue is shown. All later newly written entries are behind the supplied prefix. The machine restores the control at level \(r\) with the displayed register or halts.

| Exact input | Old front after successful test | Register | Additional condition |
|---|---|---:|---|
| \(v=b\) | \(w+v+1\) in place of \(v,w\) | 2 | |
| \(v=b+1\) | \(v,w+1\) | 2 | \(w<c\) |
| \(v=b+1\) | \(v,w+1\) | 4 | \(c+2\le w<c+z\) |
| \(v=b+1\) | halt | | \(w>c+z\) |
| \(v=z-1\) | \(w+v+1\) in place of \(v,w\) | 4 | |
| \(v=z\) | halt | | \(w\ge z\) |
| \(v=2z-1\) | \(v+1,w\) | 4 | |

**Machine-checked local rules.** [Extras135.lean](../Extras135.lean) supplies ten word reductions adapted under [Apache 2.0](../../NOTICE). [Exceptional135.lean](../Exceptional135.lean) composes them into the seven displayed rows. The corresponding statements, in table order, are `mergeB`, `shiftLow`, `shiftHigh`, `haltShift`, `mergeZM`, `haltZ` and `restore2Z` in namespace `Bell295.Variants.More`. The index is `k = r-2`. In each statement the list order is reversed to agree with the raw word. A `Back` proof exhibits a finite positive-duration return, with at least one positive new output and all old entries as specified. A `Stops` proof exhibits a positive finite trajectory to the literal halt state.

With Lean 4.19.0 on the path, run `../check_135.sh` from this directory, or pass `--have-raw` if the common raw modules are already checked. [The recorded axiom lists](axioms.log) use only `propext`, `Classical.choice` and `Quot.sound`. The grouping and arithmetic below remain separate mathematical arguments.

For independent finite checks run `./check_strips.sh` with a C11 compiler. [strips.c](strips.c) starts in the original orientation of line 135 and uses the literal twelve-entry table. It checks the complete tape on each successful return by comparing the output word and total number of 1s. [The 28 test cases](strips.csv) cover all seven rows at four levels, a total of 1,193,671,385 raw steps. These are regression tests, independent of the general Lean statements.

**Derivation from word runs.** The needed additional rules are in Google's pinned [Part2.lean](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH/Part2.lean) and [Part3.lean](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH/Part3.lean). Set their index \(k'=r-2\). The final element in the reversed list is the oldest item. Apply the ordinary sweep to each arriving register. For a return to the previous level with register \(B_{r-1}+5\), one ordinary up reaches register 4 at level \(r\). For the two halting returns the head has mode sARA with first left token \((0,1)\), so [final_two](../../Rows295.lean) applies. The branch names make the substitutions checkable.

* At \(v=b\), `bounce_S_x1_eq_cons` followed by `bounce_M1Z_cons` leaves \(w+b+1\).
* At \(v>b\), `bounce_S_x1_gt` enters M1 with argument \(v-b\). For \(v=b+1\), `bounce_M1_x1_lt` returns directly when \(w<c\). Otherwise `bounce_M1_x1_gt` passes \(x=w-c\) to M3. With \(2\le x<z\), `bounce_M3_mid` restores reversed entries \([c+1+x,b+1]\). With \(x>z\), `bounce_M3_halt_gt` gives the final control.
* At \(v=z-1\), M1 has argument \(c+1\). Apply `bounce_M1_eq_cons` and `bounce_M2Z_cons` with new oldest entry \(w+z\).
* At \(v\ge z\), `bounce_M1_gt` enters M2 with argument \(v-z+1\). At 1, `bounce_M2_halt_x1` applies since \(w>z\). At \(z\), `bounce_M2_eq` restores \(2z=v+1\).

The short prefix through the relevant output is physically available before the reader needs these exceptional rules. In more detail, one may establish production through level \(R\) using only the safe, exact first pass, then continue from there. The separate analysis starting at the 3,072-output reader anchor concerns a prefix of this same deterministic read. A successful ordinary step emits at least one item. In the extra nonhalting branches the intermediate words just listed also add entries at the back, with positive exponents by the input inequalities. Thus the untouched suffix never has to supply an empty-front case. One extra original beyond any exceptional pair suffices for lookahead. The terminal window will have no exceptional tests at all.

**Why the cases suffice.** For two adjacent items the quotient \(w/v\) differs from \(\alpha\) by less than \(2^{-4000}\). The constant comparisons in `highperiod` in [tail.py](tail.py) bound \(\phi\) between 1.618033 and 1.618034. They verify a gap exceeding \(10^{-3}\) between either \(\alpha\) or \(1+\alpha\) and either \(\phi^a\) or \(2\phi^a\), for \(1\le a\le17\). This excludes \(w=c,c+1,c+z\) in the \(b+1\) case, since \(c+z\) differs from \(B_{r+3}\) by 2. Also \(w>z\) in the \(v=z\) case by the growth ratio.

If \(v=b\) or \(v=z-1\) and one test remains, the next test is on \(w+v+1\) at level \(r+1\). The comparisons then use powers \(\phi,\phi^3\) relative to \(b\), or \(\phi^{-1},\phi\) relative to \(z\), and the corresponding doubled upper threshold. The negative power is less than one whereas the merged ratio exceeds two. Hence no second exceptional strip is possible. For \(v=b+1\), a remaining test of this front is strictly small. The perturbed next item \(w+1\) is tested strictly later than \(r\), if at all. In the single-item calculation below the first crossing advances at most five levels followed by at most two levels of delay. Thus test levels on \(w+1\) and their upper Fibonacci indices differ from \(r\) by between 1 and 10. They too avoid every exceptional strip. At \(v=2z-1\) the behavior on the two old entries agrees with incrementing \(v\) in the usual way.

**Boundary arithmetic.** Each successful special test exits with an even register 2 or 4. The ordinary pair traversal to equality or overshoot therefore depends only on the width parity, including after these exceptional returns. For a standard single read, use the usual crossing target. At a merge in test number \(j\) the new entry is \(w+V+j+1\), and \(t-j-1\) tests remain. The target becomes exactly \(H(n)+V+w+t\). In the shift case the first target is \(H(n)+V+t-1\), with exactly one additional unit carried on \(w\). Read these two items as a group. The final target parity in all cases is the entering bit plus the sum of original values read, modulo two. This is the reason for grouping. For an ordinary read the bit identity follows from \(H(n)-t\equiv H(n)+t\pmod2\) and the delay rule, so the two opposite perturbations cancel even though the intervening crossing can change.

At every boundary, \(y\ge t\). The starting strict inequality follows by comparing \(7132-C\) with 2. For a single ordinary or perturbed item, the first crossing \(k\) is at most 2, 3 or 5 for \(d=1,3,7\) respectively. Indeed \(\phi^k-1>d\) at those upper indices for \(y\ge0\). For the preceding cuts use \(D_d-\log_\phi(\phi^k-1)\). Whether or not a comparison lies very near its cut, the selected \(k\) has
\[
       y+k-\log_2(d+1)L>0.01 .
\]
For example, for \(d=7,k=4\) the crossing requires \(y\ge D_7-2-\log_\phi\sqrt5-2^{-4000}\), which suffices. The remaining finite bounds use the same cuts. For a merge put \(A=(d+1)(d'+1)\le64\). The ideal combined value is \((A-1)q_*2^e\). Since a merge starts with a test, \(y\ge1\). The crossing occurs by \(k=9\), and at its actual crossing
\[
 \phi^{y+k-(\log_2 A)L}>
      1+\frac{\phi^y-1}{A}-2^{-4000}>\phi^{0.01}.
\]
In each case the new \(y-t\) is the expression in the exponent on the left, or its single-item counterpart. Thus a successful group advances at most 14 levels, including any delays. A failed test, including a halt in the extra table, settles the halting question immediately. This argument makes no assumption that the huge read avoids all exceptional strips.

## 5. Why only one terminal phase matters

Group the producer output into singleton emissions and blocks of consecutive standard pairs with constant parity. There is at most one pair run per level. Set apart its first pair, which fixes the sum parity. The remaining pairs at level \(r\) both have parity \((B_{r+1}-1)\bmod2\), odd exactly at \(r\equiv2\pmod3\). The total number of blocks including all separated singletons through the desired point is at most \(12R\). Indeed there are \(R-1\) up rows, \(K\) takes, at most \(2K\) successful tests of at most four outputs each, and at most three blocks per level from its pair run. These bounds count generously.

When comparing a block boundary with the grouped reader, use the first reader boundary at or after the cut. This shifts a cut by at most one item. Put \(Y_0,Y_1\) for the incoming and outgoing \(y\) at these aligned cuts. For \(k\) standard pairs of constant parity we use
\[
 \begin{array}{ll}
 \text{even:}&Y_1\le\max\{64,Y_0+64-0.32 k\},\\
 \text{odd:}&Y_1\le Y_0+64+1.68 k .
 \end{array}
\]
A singleton satisfies \(Y_1\le Y_0+64\).

Here is the proof. At \(y\ge10\) every first crossing is forced, no test is near an exception, and one item increments \(n\) by at most three. At constant even parity the map on \(n+3p\bmod 6\) is \(z\mapsto z+1+\operatorname{delay}(z+1,0)\). Inspection of six cases in `highperiod` shows that after four items each six more have total level advance 12. Over \(k\) pairs the advance is then at most \(4k+9\), allowing four transient items and five residual items. For odd parity the elementary bound is \(6k\). Subtract \(3kL\), with \(4.320<3L<4.322\). A dropped initial item or partial pair costs less than six extra units. If any boundary before or within the block is below 10, start this calculation just after the last such boundary. Its successor has \(y<24\). The remaining high suffix has bounded excess in the even case and at most \(1.68k\) plus bounded excess in the odd case. If a group crosses the final cut, it started below 10 and the same 24 bound applies to its endpoint. These estimates are all within the allowance 64. The singleton bound follows directly from the maximum group size and advance.

Let \(k_2,k_1\) be the actual numbers of pairs at levels \(R-2,R-1\), respectively. The last three rows of the input table in section 1 determine them. After the take at \(R-5\), the first crossing is at \(R-2\), so both intervening levels including \(R-3\) have no pairs. At this crossing the register reaches equality. After the next take it crosses at \(R-1\), overshoots there by one, and enters the first test at \(R\). Subtracting the traversed widths from the entering register gives
\[
  2k_2=H(R-2)-H(R-5)-V_{K-2}-2,\quad
  2k_1=H(R-1)-H(R-2)-V_{K-1}-1.
\]
Thus \(2(k_2+k_1)=F-F_R-V_{K-2}-V_{K-1}-7\). In units of \(F\), the upper bounds for the two entries are 0.260 and 0.346, from \(3\phi^{-5.092}\) and \(\phi^{-2.211}\) with room for the errors. The function `ratios` checks these by integer powers. It also checks \(F_R/F<0.146, F_{R-1}/F<0.091, F_{R+2}/F>0.381\), with the Binet correction much smaller than the retained margins. We conclude
\[
                    k_2+k_1>0.123 F,\qquad k_1>0.015 F.
\]

All earlier odd levels are at most \(R-6\). Their total number of pairs is at most
\[
 \frac12\sum_{j\ge0}F_{R-3-3j}\le\frac{F_{R-1}}4,
\]
where the sum stops at positive indices and \(2F_i=F_{i+2}-F_{i-1}\). This includes any possible earlier progress of the reader through a multiplier-seven item, which itself is a singleton. If such an earlier test halts, no further estimates are needed.

Consequently just before the two final even blocks the bound on \(y\) is \(7132+768R+1.68F_{R-1}/4\). Set aside the first parity-setting pair of each block and retain the final 320 pairs of the second one. Between the two constant blocks there are only a take, an up and the next parity-setting pair. Apply the even bound twice. If the first maximum selects 64, the last \(k_1-321\) pairs alone remove any excess of those singletons. Otherwise the combined damping is decisive, since
\[
             1.68\cdot0.091/4 < 0.32\cdot0.123 .
\]
The margin exceeds \(0.001F\), more than \(7132+1000R+10^5\) even by \(F_{j+2}\ge2F_j\). This proves \(0\le y\le64\) at the aligned cut before the final 320 even pairs. No lower-growth assumption on an odd run was needed.

## 6. Check all possible final incoming states

At the checkpoint just before the large row the current sum has even parity. Indeed it was most recently updated by the up with \(x=B_{R-1}+2\), leaving parity \(W_{R-1}\bmod 2=0\). The bit of the entire unmodified stream preceding the checkpoint equals the initial bit plus the sum of those entries modulo two. Since there is no residual increment, their sum is the physical queue sum plus \(D\), both even. All of the terminal pairs are even. The first preparatory output is the even sum, and after withdrawing \(V_K\) the next one has parity \(V_K+(V_K-B_R-1)=0\pmod2\). The up emission itself is odd. Immediately before it the preceding pair left sum parity \(x+B_{R-2}\), so the up output has parity \(B_{R-2}-1\), which is odd. The reader's bit is thus 1 on the terminal pairs. It becomes 0 on the up emission and remains 0 during the two preparations.

Let \(h\) be the phase defined in section 2. At the beginning of the window the position \(C+eL\), reduced modulo six, is
\[
                  (C+h-961L)\bmod6.
\]
[tail.py](tail.py) uses an input in units of \(2^{-128}\), with absolute circular error at most two units. Its safety tolerance \(2^{-100}\) covers this, the errors in \(C,L\) at the small 2,048-bit scale, and the physical errors of section 3. It excludes all exceptional strips in the four entries immediately preceding the cut, so no grouping can straddle it. In detail, for a given exponent shift and multiplier \(d\), the offsets of the \(b,z,2z\) cuts modulo an integer are just \(D_d,D_d,D_d-L\) on the \(y\) axis. The more distant crossing cuts for 7 are unnecessary here. The check uses both fractional distances at each entry.

The upper and lower bounds on \(y\) restrict the incoming level modulo an additive multiple of six to at most 65 integers. The verifier advances **every** such possibility. It uses all 640 pair entries, the final up emission and both preparatory emissions. At each step the same fractional-distance check ensures the exact crossing agrees with its scaled proxy. The final crossing choice in a list of cuts follows from \(y\ge0\) and the strictly negative true lower threshold there. [crosscheck.py](crosscheck.py) independently checks the same exponent formula, three singleton parities and terminal state against complete grouped reads at levels 296 and 1,178. The incoming delay is unnecessary for these steps, since the bit is known, each multiplier is 1 or 3, and \(y\ge t\) excludes the gate when \(D_d-1-L<0\). The final delay itself is recovered at the last crossing.

Acceptance requires all choices to coalesce and the next delay \(t\) to be positive, with
\[
                     y-t < D_7-1-L
\]
by more than the tolerance. The multiplier-seven entry then satisfies the exact gate at the first pending test. The literal machine must halt in that case, either there or earlier. For orientation, the approximate passing intervals in the phase variable from section 2 are

| Left endpoint | Right endpoint |
|---:|---:|
| 2.188413411 | 2.713803391 |
| 2.750022577 | 3.428762306 |
| 4.144642980 | 4.392543119 |
| 4.428762306 | 4.509673682 |

The intervals come from the proxy map and serve only as a guide. The certificate tests the phase directly against all required strict separations. No probability model or random choice of phase is used.

## 7. A high-precision phase using only integers

[phase.c](phase.c) computes the phase, with arbitrary-size integer operations supplied by GMP. Its full evaluation is a substantial resource commitment. It limits live allocations requested through GMP to 580,000,000 bytes, in addition to program overhead and at most two temporary files totaling approximately 102 MB. The cap fails closed on an excess. A benchmark can be run at smaller precisions. With 64-bit C and the GMP headers and library available, run from this directory

```sh
python3 -B formula.py --header > program135.h
cc -O2 phase.c -lgmp -o phase
./phase --benchmark 1000000
./phase --benchmark 8000000
```

Use `./phase --evaluate` for the full calculation. Supply its printed hexadecimal `phase128` value as the argument to `python3 -B tail.py`. The benchmark mode skips the true exponent and does not determine the phase.

### The logarithm formula

For \(a,b>0\) put
\[
 I(a,b)=\int_0^\infty\frac{dx}{\sqrt{(x^2+a^2)(x^2+b^2)}}.
\]
The substitution \(u=(x-ab/x)/2\) followed by symmetry about zero gives
\(I(a,b)=I((a+b)/2,\sqrt{ab})\). Indeed
\[
 u^2+(a+b)^2/4=(x^2+a^2)(x^2+b^2)/(4x^2),\qquad
 u^2+ab=(x+ab/x)^2/4.
\]
The arithmetic and geometric iterations converge to a common positive value denoted \(M(a,b)\), by monotonicity after the first step and the mean identity at a limit. Squeezing the integral between the two equal-argument integrals gives \(I(a,b)=\pi/(2M(a,b))\).

For \(0<t<1\) define \(J(t)=I(1,t)\). A change of variable gives
\[
 J(t)=\int_0^\infty\frac{dx}{\sqrt{(1+x^2)(1+t^2x^2)}}
      =2\int_0^{1/\sqrt{t}}\frac{dx}{\sqrt{(1+x^2)(1+t^2x^2)}}.
\]
The second equality uses \(x\mapsto 1/(tx)\). Since \(1-(1+s)^{-1/2}\le s/2\), replacing the second factor by one changes the latter expression by at most
\(t^2\int_0^{1/\sqrt t} x^2/\sqrt{1+x^2}\,dx\le t/2\). Its new value is
\(2\operatorname{asinh}(1/\sqrt t)=\log(4/t)+2\log((1+\sqrt{1+t})/2)\), and the added log term lies in \([0,t/2]\). This proves
\[
                          |J(t)-\log(4/t)|\le t/2 .
\]

Choose \(n=408502400,\ m=n+128,\ t=4\cdot2^{-m}\), and let \(a=M(1,t), b=M(1,t/\phi)\). With \(X=J(t),Y=J(t/\phi)\) we have
\[
      \frac{b}{m(a-b)}=\frac{X}{m(Y-X)}.
\]
Now \(X\) differs from \(m\log 2\) and \(Y\) from \(m\log 2+\log\phi\) by at most \(2^{1-m}\). Both \(Y-X\) and \(\log\phi\) exceed \(1/3\), and \(\log 2<1\). Hence the last quotient differs from \(L\) by at most \(21\cdot 2^{1-m}<2^{-n-122}\).

### Error of the integer iteration

Inside `mean`, write \(S=2^{n+160}\). The integers \(u,v\) with auxiliary exponent \(s\) stand for \(u/S\) and \(v/(2^s S)\). Initially \(u=S, s=m-2\) and \(v=S\) or \(\lfloor (\lfloor\sqrt{5 S^2}\rfloor-S)/2\rfloor\), respectively. The second initial choice encloses \(S/\phi\) from below within one unit. The arithmetic operation rounds down the average to the grid \(1/S\). The geometric operation uses
\[
 v'=\lfloor\sqrt{uv\,2^{s\bmod 2}}\rfloor,\qquad
 s'=\lceil s/2\rceil .
\]
When \(s'=1\) the extra scale is removed by taking \(\lfloor v'/2\rfloor\) and setting \(s'=0\). Successive floors in these formulas are exactly one downward rounding on the final grid.

The implementation checks at most 150 iterations and both integer operands at least \(S2^{-40}\) throughout. Thus each local rounding loses at most a factor \(2^{40}/S\) in relative terms. The two mean operations are increasing and homogeneous. Induction gives a total relative deficit bounded by \(151\cdot 2^{40}/S\) in each rounded component. The stopping test requires common scale and \(0\le u-v\le2\). The true mean is between the true components. Using \(u/S\) therefore incurs relative error below \(160\cdot 2^{40}/S<2^{-n-112}\), allowing for the two remaining grid units and division by the lower endpoint.

For the ratio, \((a-b)/a=(Y-X)/Y>1/(3m)>2^{-31}\), since \(Y<m\) and \(m<2^{29}\). Subtracting the two rounded means amplifies their relative errors by at most \(2^{32}\). The quotient stays within \(2^{-n-76}\) of \(L\), including the original logarithm formula error. The program performs the positive division by sixteen chunks of binary long division. Its integer \(A\) therefore has \(|A-2^n L|<2\).

Finally the exact exponent routine verifies \(0<E-4599<2^{408502200}\). The phase computed by multiplying by \(A\), shifting right by \(n-128\) and reducing modulo \(6\cdot 2^{128}\) has circular error less than two units of \(2^{-128}\). Only this small value is used by the terminal verifier. All decimal bounds above are terminating rationals.

## 8. Computed phase and conclusion

The 408,502,400-bit calculation completed. [evaluation.log](evaluation.log) records the exact C output, including the following checks.

| Quantity | Bit length | Low 64 bits, hexadecimal |
|---|---:|---|
| \(D\) | 408502139 | `c687d6343b1f17aa` |
| \(F_{588414690}\) | 408502140 | `52eb07cd5a7261d8` |
| \(E-4599\) | 408502139 | `d294ca657cfc9e60` |

Both integer means stopped after 54 updates. The phase output was
\[
  H=973154540924090144049968078515623060548 .
\]
Section 7 gives circular distance below \(2\cdot 2^{-128}\) between \(H/2^{128}\) and the true phase \(h\). In particular
\[
                    2.859844<h<2.859845 .
\]
The integer run used about 1,907 CPU seconds and a maximum of 527,131,824 bytes of simultaneous GMP allocations. Timing and peak usage can vary. These resource measurements have no role in the proof.

Using the full \(H\) above, the [terminal check](tail.py) starts with **64** possible incoming levels modulo the common multiple of six. It verifies that the necessary cuts before the window are separated. It then propagates all possibilities through 320 pairs, one up emission and two preparatory emissions. The smallest cut separation in the 643 entries exceeds \(0.00008657747\), far above the tolerance. All choices coalesce with delay 1. The signed gate margin in the scaled proxy is between \(-0.715202\) and \(-0.715201\). Section 6 bounds the error by far less than this margin. Hence the actual multiplier-seven entry meets the ordinary halting gate at the first pending test, provided the machine has continued until this point.

By section 4 every earlier test in the relevant prefix either progresses or halts. Section 5 bounds the incoming states for all such continuations. Consequently any run still active when it reaches this terminal test must halt there. Each alternative is a finite raw halt. The proof does not require the exact gate to be the first one, and it does not yield an exact raw transition count.

### Reproduction and scope

After compiling as in section 7, run

```sh
./phase --evaluate > fresh.log
python3 -B phase_report.py fresh.log
```

[phase_report.py](phase_report.py) checks the three low words independently using arithmetic modulo \(2^{65}\), verifies the terminal comparisons and compares the result with [phase_result.json](phase_result.json). Checking the distributed log alone treats the phase value as input. Running `./phase --evaluate` reproduces the large arithmetic that establishes it. The initial local evaluation used the same C function via a small dynamic loader and a separate memory watchdog. The standalone executable calls the same function with identical parameters.

The [independent audit](../../../review/orbit135/README.md) checks the short prefix, the exponent formula, the cycle calculations and the final window by a separate implementation. [Additional event locations](FUTURE.md) include the nine other nearby and later large rows for comparison. None of those auxiliary locations is needed to infer halting from the selected test.
