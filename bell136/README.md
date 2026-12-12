# Canceling entire tape sweeps on three six-state machines

The [fast simulator](fast.cpp) skips two traversals of arbitrarily long lists of unequal words. A second rule groups repeated round trips into a single arithmetic update. The rules preserve elapsed time, head displacement and both infinite tapes. They apply only on the checked word patterns. Rejection means inconclusive, and any finite run reported here leaves the ultimate halting question open.

| [List line](../sources/515.txt) | Literal table | Image of ABCDEF | Start after renaming |
|---|---|---|---|
| 136 | `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` | ABCDEF | A |
| 472 | `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` | DEABCF | D |
| 481 | `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` | CDEABF | C |

[Check all 12 actions under the permutations](basis.py). Use 1RZ for the missing halt. See also Google's existing [word-run analysis of line 136](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC.lean). The construction below works directly from the 12 actions and uses a separate pair of word stacks.

## Run it

From the repository root with Python 3.9 or later and Clang or GCC supporting C++17 and 128-bit integers, run

~~~sh
mkdir -p .tools
./build-cxx bell136/fast.cpp -o .tools/fast136
./build-cxx bell136/literal.cpp -o .tools/literal136
python3 -B bell136/basis.py
python3 -B bell136/tokens.py --raw 2000000 --turns 2000
python3 -B bell136/validate.py
./build-cxx bell136/synthetic.cpp -o .tools/synthetic136
python3 -B bell136/synthetic.py
python3 -B bell136/benchmark.py 20000
for i in 136 472 481; do .tools/fast136 "$i" 1000000; done
~~~

A turn begins in state D, sweeps to the right, returns to the left and ends back in D. The optional third parameter `tape` gives both complete words nearest first, with the unprinted tails all zero. Use `trace` for every turn, `sample` for every batch endpoint and `unbatched` to suppress the last shortcut. The turn argument counts complete turns after the blank entrance, so the exact clock is an output.

| Start | 1,000,000 turns, raw steps including entry | Head | Ones |
|---|---:|---:|---:|
| A | 483,458,779,369 | −658,607 | 368,368 |
| D | 479,994,402,890 | −568,668 | 392,555 |
| C | 484,028,151,245 | −501,801 | 395,400 |

[Measured times](timing.txt) compare a literal [C++ interpreter](literal.cpp) with the accelerated path at 20,000 turns. Across the three tests the observed wall-clock ratios were about 181 to 239. Each test checked the exact tape, clock, head and state. Timings vary by machine and load. The [slower integer version](tokens.py) was checked at every turn through two million raw steps of each start using a Python set of marked positions and the original table, as recorded [here](raw.txt). Additional [complete-tape comparisons](comparison.txt) test the bulk path with and without batching. No timing measurement is used in a proof.

### Adversarial cases

The first release inserted a spurious token in the rare marker case 00111. After matching 00 and two tokens 0, the next token must already start with 1. The rule writes that 1 back, leaving the entire next token unchanged. The implementation now checks for that next token and preserves it. A rerun of the million turns above recorded zero uses of this branch in all three trajectories and exactly the same clocks, positions and populations. The [synthetic test](synthetic.py) specifically exercises this branch and other junctions. It confirmed [1,384 accepted turns](synthetic.txt) against literal execution across 79,839 raw transitions, and both word programs rejected the same 2,020 unsupported inputs.

## Primitive tape semantics

Let $L,R$ be nearest-first half-tapes, eventually zero. In $D(L,R)$ the head reads the first symbol of $R$. In $B(L,R)$ it reads the first symbol of $L$. In $P(L,R)$ the state is C and the head reads the first symbol of $L$, with $0R$ immediately to its right. Write $U(L,R)=P(L,1R)$. In $Z$ the geometry is as in $D$.

In the following table each displayed prefix is replaced, with the two arbitrary suffixes left untouched. A dot is an empty prefix. Each row is a finite calculation. [basis.py](basis.py) checks the exact coordinates, final state, displacement, all writes and the absence of reads outside the named cells. This establishes universality over the unspecified tails. The cases are disjoint and exhaustive in D, B and P.

| Before | After | Steps | Movement |
|---|---|---:|---:|
| D(·,1) | P(·,·) | 1 | −1 |
| D(·,01) | D(11,·) | 2 | 2 |
| D(·,0010) | Z(1001,·) | 4 | 4 |
| D(·,00110) | D(10001,·) | 5 | 5 |
| D(·,00111) | B(11001,·) | 6 | 4 |
| D(·,0001) | B(101,1) | 4 | 2 |
| D(·,0000) | B(111,0) | 6 | 2 |
| B(1,·) | B(·,1) | 1 | −1 |
| B(0,·) | P(·,·) | 1 | −1 |
| P(0,·) | D(1,0) | 1 | 1 |
| P(11,·) | D(100,·) | 4 | 2 |
| P(10,·) | B(11,0) | 2 | 0 |

Blank starts A, D, C reach $D(111,1^m)$ with zero tails. The respective triples (time, position, $m$) are (10,0,1), (13,1,2) and (15,1,3).

## Word rules and proof

Put $Y_k=(10)^k1$ for $k\ge0$. The token 0 represents a *single one*. The marker represents 00. For any nonnegative $h,k$ the following rules are exact. Continue to suppress the two identical unprinted tails.

| Before | After | Steps | Movement |
|---|---|---:|---:|
| U(11,·) | U(·,10) | 10 | −2 |
| U($10\,1^h0$,·) | U(·,$1^{h+1}01$) | $h+5$ | $-h-3$ |
| U(0,·) | D(111,·) | 3 | 3 |
| D(·,11) | U(·,·) | 1 | −1 |
| D(11,$Y_k$) | D($1^{2k+1}00$,·) | $5+2k$ | $1+2k$ |
| D(·,001101) | D(1111,10) | 14 | 4 |
| D(·,00111) | D(1111,1) | 12 | 4 |
| D($1^h0$,0000) | U(·,$1^{h+2}0$) | $h+10$ | $-h-2$ |
| D(11,10000) | D(111,1110) | 19 | 1 |

For the first row apply P11, D1, P10, B1 twice and B0. For the second apply P10 then B1 exactly $h+2$ times, then B0. This also handles $h=0$. For the third apply P0, D01. For the fourth use D1. For the fifth write $Y_k=1(01)^k$, apply D1, P11, then D01 exactly $k$ times. For the sixth use D00110, D1, P10, B1 twice, B0, P0, D01. For the seventh use D00111, B1 twice, B0, P0, D01. For the eighth use D0000, B1 exactly $h+3$ times and B0. For the last row use the fifth with $k=0$, the eighth with $h=1$, then U0. Summing times and displacements proves the table including all base cases.

The left stack stores a group $1^a0^g$ where $g$ is one or two, with infinitely many zeros below the bottom. At a right turn, D11 becomes U with a right remainder. If the right pair consists of tokens 0 and 1, the remaining tape starts with 01. After $b>0$ uses of U11, the junction is $(10)^b01=Y_{b-1}001$. This explains the marker and following token 0. All other accepted pairs leave a word beginning with $Y_j$ or a blank. Then $(10)^b Y_j=Y_{j+b}$ or $(10)^b$ on a blank is $Y_{b-1}$ on a blank. An odd left group has one mark left after the U11 applications, so the second U rule applies with $h=0$ across a double gap or with $h$ equal to the next group across a single gap. An even group exits by U0. The [integer program](tokens.py) spells out these choices. Words outside the accepted patterns cause a failed check.

## Moving an entire list without expanding it

A normal stored left group with label $x\ge1$ denotes $1^{2x-1}00$. A right label $x$ denotes $Y_x$. Let $P$ be a list of $s$ positive labels in physical left-to-right order and $S$ their sum.

* During D, with a leading left group of length $a\ge3$, consuming $P$ saves that group with length $a-2$, moves every label except the final one to the left unchanged, and leaves the last label $k$ active with length $2k+1$ and a double gap. The fifth rule proves this by induction. The next consumption shortens $2k+1$ to $2k-1$. Total cost is $5s+2S$ and displacement is $s+2S$.
* During U, if the right word begins $Y_1$, popping a normal group $x$ performs $x-1$ U11 rules and one odd-group rule with $h=0$. This restores $Y_1$ at the front and inserts $Y_x$ immediately behind it. Cost is $10x-5$ and movement is $-2x-1$. Popping a whole list moves it intact at cost $10S-5s$ and displacement $-2S-s$.

The C++ representation splices the doubly linked list itself, with run-length encoding of equal labels. Length and sum are updated arithmetically. No loop visits the middle labels to calculate the clock.

## Repeating round trips

Suppose the left side is exactly 111 on a blank, and the right side begins with $P$ followed by at least three tokens 0. The complete turn prefixes two labels 1 to $P$, deletes three tokens 0, and leaves the rest unchanged. The time is $12S+19$ with displacement $-3$.

For nonempty $P$, add the D cost above, one step for D11, then $10(S-s+1)+5s$ for U through the $s$ positive labels including the active one. The left group saved from length 3 now has length 1, which costs 5 and inserts another $Y_1$. The final U0 costs 3. The movement sum is $-3$. For empty $P$ the path is D11, U11, the odd-group rule with $h=0$, then U0. This costs 19 and has the same displacement. At each round $S$ increases by two. With at least $3m$ tokens 0, the batch of $m$ turns therefore costs
$$
m(12S+19)+12m(m-1)
$$
and moves the head $-3m$. This holds for any remaining tail. The simulator checks integer limits before large arithmetic operations and aborts on an unknown pattern.

## Kernel check

Run `./bell136/check.sh` from the repository root with Lean 4.19.0 and Std. [Raw136.lean](Raw136.lean) derives the primitive transitions and the variable-length sweeps. [Round136.lean](Round136.lean) proves `Bell136.cancel`, `Bell136.batch` and `Bell136.no_early_halt`. The [kernel output](round.log) lists only propositional extensionality and quotient soundness. The stronger batch theorem permits arbitrary unobserved tails on both sides. It consumes exactly $3m$ available left zeros and $3m$ right ones and restores the leading left 111. The clock is expressed equivalently as $m(12m+12S+7)$.

These theorems certify the local rewrites and general repeated round trip. Applying the rules at the concrete million-turn checkpoints still relies on the executable simulator. They do not assert that the required patterns occur forever.
