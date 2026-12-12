# Compound increment rules without overflow tests

[Team F](RESULT.md) · [Synthesis](compose.cpp) · [Masks](compound.out) · [Coverage](compound.log) · [Outcome check](compose_check.py) · [Checked counts](compound.check)

Relax [the ten-identity theorem](SYNTH8.md) to six operations on longer words. No hypothesis is made on the time spent on any local operation, the overflow, the terminal path or the blank initialization. Running times include a write-one halt. On these hypotheses the **only** runs above 3,017,970,060 steps are again the eight known giants of [EIGHT.md](EIGHT.md), up to state naming and reflection.

The tape words are written in physical order. Q< reads immediately to its left and V> immediately to its right. An operation must leave its entire input at the specified first exit with the stated contents, state and direction. Assume

| Before | After |
|---|---|
| Q> 1 | 1 Q> |
| 10 Q< | Q< 01 |
| 1 V> 10 | 101 Q> |
| 1 V> 111 | 1001 V> |
| 100 Q< 010 | 111101 Q> |
| 100 Q< 0111 | 1111001 V> |

The first two imply 1 Q< 0 → Q< 01. Consequently the six rules implement a full ordinary increment on the same three-bit digits as in EIGHT.md. Cross all h trailing digits 111, leaving the next 100 against 0 followed by 3h+1 ones then zero. If h = 0 use the fifth rule directly. Otherwise use the sixth rule and h−1 applications of the fourth. The third completes the return to the rightward Q. The original zero digit becomes 111 and the h ones become 100. This is enough for ordinary increments. The search explicitly allows different overflow behavior.

## Coverage and rerun

Use the following commands from this directory, with C++17 and Python 3.10+.

```sh
../../build-cxx compose.cpp -o compose
./compose 100 0 >repeat.out 2>repeat.log
cmp repeat.out compound.out
cmp repeat.log compound.log
python3 compose_check.py repeat.out
python3 eight_more.py
python3 eight_test.py
```

The first rule forces Q1 = 1RQ. Thus V differs from Q because the fourth rule changes bits on an all-one word. Set Q = B and V = E. Whenever a job needs a new instruction, that slot must contain a nonhalting action. If the head reads an end cell, any immediate exit must be exactly correct. Intersect those necessary conditions over the jobs that need the slot. Choose one such slot and branch over every remaining choice. Replaying each job from its start detects wrong exits. It can also stop when a configuration repeats, or after 6n·2^n steps are completed inside a word of n bits, as then some configuration has repeated.

The four other state names are introduced in first-use order. Ties for the next slot are broken by fixed job order. This order and all pruning commute with renaming the other states. Count every new name with the multiplicity of the available names. A reserved halt requires at least one free slot. If f slots remain, exactly 25^f−24^f fillings contain a halt. All other tables are trivially infinite. The first-exit conditions on a completed table fix all choices in the search up to this state naming.

The search visits 12,343,596 nodes and finds 242 masks, of multiplicity 24 each. Of these 218 have one hole, 23 have two and one has three. The maximum five variable job times are 6, 6, 11, 20 and 21 respectively. The number of labelled tables containing at least one halt is 75,504 with the pair Q,V fixed. Testing six starts gives 453,024 cases. The multiplicity is over the distinguished roles. We make no distinct-table assertion after varying the roles.

[The checker](compose_check.py) independently verifies every local first exit, then tries every filling and every root of each mask. It canonically names all states reachable in the transition graph in breadth-first order from the root, mirrors left first moves, and discards only unreachable instructions. Of the 8,489 distinct reachable descriptions, 28 have [explicit stack parameters](compound.cert), 19 have [two-block replays](compound.pairs), eight have the exact giant proofs and eight have the two further proofs below. The remaining runs are checked directly, by translated repetitions, reachability or the regular invariants in [proof.py](proof.py).

| Outcome | Weight |
|---|---:|
| Ordinary halts | 162,552 |
| Giant halts | 192 |
| Infinite | 290,280 |
| Total | 453,024 |

The maxima among ordinary halts are 3,017,970,060 transitions and 10,594 ones. TM6 is again the largest by time, with the highest score shared among four of the giant machines. See [EIGHT.md](EIGHT.md) for those exact values.

## Two families of infinite runs

The following cases are already known as nonhalting. Compare [FARv4](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/FARv4.v#L18), [CTLv2](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/CTLv2.v#L27) and [RWL_mod_v5](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/RWL_mod_v5.v#L4436). Here are short independent arithmetic proofs with exact charges. [eight_more.py](eight_more.py) verifies the initial segments, new local identities and small turns. Throughout use the notation of EIGHT.md, with D = 100, U = 111, Q = B, H = F, V = E and ε = 0 for F1 = 0RA or ε = 2 for F1 = 1LD. The first nine jobs in EIGHT.md still hold with β = λ = 0.

### An unbounded sequence of returns

Use either

    1RB0RD_1LC1RB_1RD0LB_0LA1RE_1RF0RA_1RZ0RA
    1RB0RD_1LC1RB_1RD0LB_0LA1RE_1RF0RA_1RZ1LD

The machine enters L(11 D^3 1 D,1) at time 196 or 218 respectively. Starting in C adds four transitions to this time and starting in D adds one. All six entries are checked.

Suppose the left word is 11 D^a 1 D^b with a,b positive and w = a+b even, and the unary length is one. Saturate the b inner digits at cost S(b,0,1), leaving m = 2^b ones. In the first overflow the 3b+1 trailing ones are crossed, a turn on 000 is made and b triples are processed. This leaves 11 D^(a−1) U D^b 1 with E facing 110 then m ones. The replacement rule E> 110 → 0 B< 01 takes six steps. The preceding 10 is then turned in two. Thus the result is

    L(11 D^(a−1) U D^b,m+1)

at an overflow cost of 12b+15+ε. Saturating w digits from value 2^b leaves exactly 2^w unary ones. The left word is now 11 U^w. Cross 3w+2 ones, turn, then process 3w+3 ones in triples. The following E on zero writes 1 entering F. Since 2^w = 3j+1, the next run ends with a 10 exit and a rightward Q entering blank. Using 1(001)^j = D^j 1 and the length-zero return gives

    L(11 D^(w+1) 1 D^j,1)

at cost 12w+19+2^w+2ε. As j = (2^w−1)/3 is odd and positive, the next sum w+1+j is even and strictly larger. This proves infinitely many positive-duration returns.

### A final rightward drift

Use either

    1RB0RD_1LC1RB_1RD0LB_1RC1RE_1RF0RA_1RZ0RA
    1RB0RD_1LC1RB_1RD0LB_1RC1RE_1RF0RA_1RZ1LD

These enter L(11 D^5 1 D^4,1) at time 757 or 803. Saturate the inner b = 4 digits, leaving m = 16 unary ones. At the same overflow point as above use E> 1101 → 00 B< 01 in seven steps. A further turn on 000, an exit on the m = 3·5+1 ones and the length-zero return then yield

    L(11 D^4 U D^4 U D^5,1)

at overflow cost 12b+23+m+2ε. Saturating 15 digits from value 2^10+2^5 leaves 31,712 unary ones. Now cross the entire left word, turn, process the 48 ones, and take E on zero as above. Here 31,712 is 2 modulo 3. After all triples the last two ones take E to A to D at the first exterior blank. This phase costs 12·15+14+31,712+2ε. The two entry times to this blank are 2,011,969,462 and 2,012,032,968. Instructions D0 = 1RC and C0 = 1RD now carry the head rightward forever.

## Two-block replay

[duo.py](duo.py) follows the idea of [BusyCoq RWLAcc.v](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/RWLAcc.v) in a separate weighted implementation. Each row of compound.pairs specifies the table, word width, number of two-block steps, total raw time and final ones. The cut divides two nearest words, with the head on one of the two adjacent cells. Simulate until the head leaves their union or halts. After an exit put both rewritten words behind the head in physical order. During a rightward passage, if the direction and state are unchanged and the new adjacent word behind the cut equals the old one, precisely the same transition applies across every further copy of the same incoming word. Each copy has the same cost and leaves one more copy of the same rewritten word behind. The mirrored argument handles a leftward passage. This proves the compression used in each of the 19 finite replays. No extrapolation from an observed trend is required.
