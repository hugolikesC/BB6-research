# Three machines and one binary countdown

Lines 53, 316 and 512 of the [snapshot](../../sources/515.txt) all pass $10^{115}$ individual steps without a halt in the [saved calculation](run.json). The proof of the acceleration is below. They remain open in this investigation.

## Shared program

| Line | Original table | Map of ABCDEF into the first table | Steps to E | Head | Right word |
|---|---|---|---:|---:|---|
| 53 | 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC | ABCDEF | 12 | −2 | 0101 |
| 316 | 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC | CDEFAB | 6 | −2 | 01 |
| 512 | 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD | EABCDF | 0 | 0 | empty |

The right word includes the scanned cell. The rest is blank. Substitution in all twelve entries proves the indicated isomorphisms, with the nonstandard starts accounted for by the first short paths. For an undefined action use 1RZ. The [local Lean proof](Sweep.lean) takes two infinite stacks, nearest cell first, with the head on the right stack. Z is absorbing for the proof that a segment ending live cannot have halted earlier. Its lemma hazard proves the prehalt at four moves on the terminating word, and halt gives the fifth move.

## One sweep

Use $X=01$, $U=001$, $W=0001$. Start in E with a blank left side. Read complete tokens from the right. Replace each in place by the recorded word on the left, leaving E at the next cell.

| Token | Recorded word in physical order | Cost |
|---|---|---:|
| X | 10 | 2 |
| U | 111 | 3 |
| W | 1110 | 6 |

A leading 1 stops the forward scan without a step. A leading 00001 halts in five. A leading 00000 in nine steps leaves one extra 1 on the left and E on the first 1 of 1100 followed by the unconsumed suffix. This list exhausts the possibilities and the blank tail eventually forces a turn unless there was an earlier turn or a halt.

For the return, let $j$ count extra ones on the left after the recorded words. E scans 1, followed by suffix $R$. The initial turns set $j=0,1$ respectively. Pop the most recent recorded word by this table.

| Token | Incoming j | Outgoing j | New suffix | Cost |
|---|---:|---:|---|---:|
| X | 0 | 0 | $10R$ | 4 |
| X | 1 | 1 | $01R$ | 4 |
| X | 2 | 1 | $10100R'$ | 15 |
| U | any | same | $101R$ | 3 |
| W | 0 | 2 | $10R$ | 4 |
| W | 1 | 0 | $10101R$ | 7 |
| W | 2 | 0 | $10110100R'$ | 18 |

When $j=2$, the invariant $R=10R'$ is established by W at zero and preserved by U. For U the total left run has at least $3+j$ ones so the three removed leave the same $j$. All rows are the finite identities scanX through backW2 in Sweep.lean. Thus induction on the recorded tokens applies them to an arbitrary outer context. The first forward word is X for all nonempty checkpoint inputs here, so $j\le1$ when the return finishes. The empty initial seed simply takes the blank turn. The edge identity for 0 gives a new right word $010R$ after four steps. For 1 it gives $01001R$ after eight. The new head displacement from the original checkpoint is $-2-j$, since removal of the recorded words leaves the scanned 1 just after the extra $j$ ones, and the edge moves back over those ones and respectively two or three additional blank cells plus the final adjustment. Equivalently, the incoming head is $j$ cells right of the old head, and the edge moves it $2+2j$ cells left. Both outputs start with X. This proves closure of the representation.

## Batching the countdown

Write the word, dropping exterior zeros and greedily treating 01 as X, as
$$
X^{g_0}b_0X^{g_1}b_1\cdots b_{m-1}X^{g_m},
\qquad B=\sum_{i<m}2^i b_i .
$$
The nonnegative gaps are lengths in X tokens, and other symbols are literal bits. Greedy tokenization agrees with right-to-left insertion because occurrences of 01 cannot overlap. A new leading zero pairs with a literal 1, and adjacent X runs merge.

Suppose $B>0$, $j=v_2(B)$, $g_0>0$, each of $g_1,\dots,g_j$ is positive and $g_j\ge3$ if $j>0$. The scan is $X^{g_0}$ followed by $U X^{g_i-1}$ for $1\le i\le j$, then a 1. Its return keeps flag 0 throughout. Thus the cost is $4+6\sum_{i=0}^j g_i$. If $j=0$, the replacement begins $010(10)^{g_0}=X^{g_0+1}0$. Otherwise it begins
$$
010(10)^{g_0}\prod_{i=1}^j 101(10)^{g_i-1}.
$$
The initial 101 completes two extra X's after the first $X^{g_0+1}$. Use $(10)^{g-1}101=1X^g$ and the last $(10)^{g_j-1}=1X^{g_j-2}0$. Thus $B$ decrements by one, $g_0$ increases by $1+2[j>0]$, and for $j>0$ gap $g_j$ decreases by two. All other gaps are unchanged. A zero gap after the changed bit, or changing the highest bit with no final gap, could retokenize or trim the suffix. The restrictions below prevent both.

For a proposed batch of $n$ sweeps let $h=B-n$. If the last gap is zero, keep $h\ge2^{m-1}$. For a zero internal gap at $i$ allow at most $B\bmod 2^{i-1}$ sweeps. This stops before the first decrement visiting bit $i-1$ or higher. For a positive internal gap $i$ the decrements charging it have counters congruent to $2^i$ modulo $2^{i+1}$. At most $\lfloor(g_i-1)/2\rfloor$ such charges are allowed. The counter distance to the first forbidden charge is
$$
(B-2^i)\bmod 2^{i+1} + 2^{i+1}\lfloor(g_i-1)/2\rfloor .
$$
Take the minimum of these limits and $B$, or skip zero if $g_0=0$. These rules prove inductively that every decremented word meets all hypotheses. The first zero gap also blocks every higher gap, so those need no more restrictions.

Set $c_i=\lfloor B/2^i\rfloor-\lfloor h/2^i\rfloor$. Gap 0 increases by $n+2c_1$. Each internal gap $i$ loses $2(c_i-c_{i+1})$. To compute the total time, the $n$ successive visits to gap 0 see its starting size plus the number of earlier moves plus twice the number of earlier even counters. For gap $i>0$ the $c_i$ visits are at quotients $\lfloor B/2^i\rfloor$ down to $\lfloor h/2^i\rfloor+1$. Each visit sees its starting size minus twice the number of earlier odd quotients. Consequently counting previous alternating events among $k$ visits requires only $\sum_{d=0}^{k-1}\lfloor d/2\rfloor$ or $\sum_{d=0}^{k-1}\lceil d/2\rceil$, equal respectively to $\lfloor(k-1)^2/4\rfloor$ and $\lfloor k^2/4\rfloor$ for $k>0$. Six times the total visited sizes plus $4n$ is the time. This is the second implementation's method in [verify.py](verify.py). The first in [timed.py](timed.py) uses sums of consecutive integers corrected for parity.

## Verification and limit

A saved event is one maximal allowed batch, possibly empty, and one direct sweep. Both implementations agree through 10,000 events per start. The [log](verify.log) also gives separate direct step comparisons at event 180 for head, state and number of ones. The two replays check the complete compressed word by digest at the large endpoint. The Lean proof checks the local equalities only. The composition proof and the numerical replay are separate.

Run the following in this directory after building the root's .tools/run and putting Lean 4.19 on PATH.

~~~sh
lean Sweep.lean
python3 timed.py test
python3 timed.py verify run.json
python3 verify.py ../../.tools/run
~~~

The halting test is whether the scanner ever sees 00001 **at a token boundary**. Larger X gaps can move or remove those boundaries. For instance the different input E on $X^9$ does halt after 3,474 sweeps and 10,303,085 transitions. No invariant of arbitrary positive leading X lengths suffices on its own.
