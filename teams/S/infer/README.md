# Coupled counters with variable spacers

This directory contains a word-rule synthesizer, a finite certificate of its output, a Python accelerator and a separate trace checker. The input is [the November snapshot](../../../sources/515.txt). All calculations start in A on an initially blank two-way tape. An undefined instruction is interpreted as 1RZ, with the final transition counted.

| Line | Transition string |
|---|---|
| 67 | `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` |
| 237 | `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` |

Reflecting the second tape and mapping ABCDEF to DABFCE gives the first transition graph on every live action. The second blank start becomes D. The two actual stops map to the same slot. For a terminal move the reflected simulator reverses the normalized direction, so the physical move on the original table is right. The checker uses the original table on every literal step.

## Finite results

[returns.jsonl](returns.jsonl) records two exact endpoints at $2^{60}=1,152,921,504,606,846,976$ steps, including every bit from the first to the last mark. The data and the two programs agree on these results. No classification follows.

| Line | State | Head | Ones | First and last marks | Literal steps | Batches | Individual gate returns |
|---|---|---:|---:|---|---:|---:|---:|
| 67 | A | −2 | 122 | −211 to 293 | 101,554 | 233 | 17,550,141,947,184,279 |
| 237 | E | −4 | 133 | −288 to 213 | 105,072 | 238 | 16,069,705,472,151,245 |

Each batch handles two simultaneous carries over different physical encodings. One 237 batch accounts for $2^{52}$ gate returns. The whole trace occupies 8,845 bytes. The first and last marks are positions with a 1, not the farthest cells visited. A missing guard leads back to literal execution and exhausting the literal work cap is inconclusive.

## Reproduction

Use Python 3.9 or later, standard library only, in this directory. On the shared machine prepend `../../../compute-slot` for longer tests.

~~~sh
nice -n 18 python3 -B synth.py | cmp - rules.json
nice -n 18 python3 -B guard.py
nice -n 18 python3 -B replay.py < returns.jsonl
printf '67 1152921504606846976\n237 1152921504606846976\n' |
  nice -n 18 python3 -B paired.py trace | cmp - returns.jsonl
printf '67 10000000\n237 10000000\n' | nice -n 18 python3 -B paired.py query
nice -n 18 python3 -B test_paired.py
~~~

The last command checks 720 synthetic returns on arbitrarily padded exterior bits, 452 short blank-prefix endpoints, witness regeneration, both large traces and fourteen corruptions of witnesses, batch commands and claimed endpoints. See also the [common benchmark](../bench/README.md).

## Search and local proof

The search fixes the guest state A on line 67 and a left/right split. All words below are in physical order, with the head on the first cell of the right word. A gate return executes a nonempty right excursion until A scans the last left cell. A left excursion then brings it back to the original position in A. Both excursions change the tape. During a local test, [guard.py](guard.py) rejects any read outside the supplied word, any undefined instruction, or any incorrect exit state, position or clock. Induction on the tested transitions makes the verified segment valid for every exterior tape.

### Right excursion

[synth.py](synth.py) tests two possible effects of an A entry from the left. A word can return left in A immediately, or it can exit right in A, wait while a suffix returns, then exit left in A on the altered word. The second test starts at the last cell of the altered word, so the two segments use no cell of the intervening suffix. Searching to length 13 produces the following prefix code. All tests are rechecked from [rules.json](rules.json).

| Kind | Input | Output | Forward steps | Reverse steps |
|---|---|---|---:|---:|
| Digit 0 | 000 | 010 | 5 including return | — |
| Digit 1 | 010 | 000 | 3 | 3 |
| Spacer | 001000 | same | 8 | 10 |
| Spacer | 0010100 | same | 11 | 15 |
| Spacer | 0010101000000 | same | 37 | 25 |
| Spacer | 0010101000010 | same | 15 | 47 |

Consequently a finite string of digits 1 and spacers followed by a digit 0 describes a complete return. Apply forward segments, turn on 0 and apply the reverse segments in the reverse order. This increments the binary value with its least significant digit nearest the gate. The spacers stay in place. Any number of them may occur at each gap. The cost is 5 plus 6 per digit 1 plus the displayed combined time for each crossed spacer.

### Left excursion

A candidate consists of two equal length binary words $Z,O$ that differ at one bit and a fixed adjacent guard $G$. The search enumerates widths 1 to 4 and guards of length 2 to 5 and tests the two finite returns $ZG\to OG$ and $ZOG\to OZG$. It then searches for the following stronger witness. Every accepted row has five finite segments. Let $d=|Z|=|O|$ and write $u$ for a buffer length. Positions start at zero on the left of the tested word.

1. Drain $G$ from its last cell in A, exiting left in state $P$ and leaving $UW$ with $|U|=u$.
2. Start on cell $d-1$ of $OU$ in $P$, exit left in $P$ and leave $UX$.
3. Start on cell $d-1$ of $ZU$ in $P$. After the indicated ticks the tape is $OV$, the head is at $d+j$ and the state is $Q$.
4. Start at $j$ on $VX$ in $Q$ and reach $d+j$ in $Q$ on $ZV$.
5. Start at $j$ on $VW$ in $Q$ and exit right in A on $G$.

The certificate row format is $[Z,O,G,u,j,\ell,t_0,t_1,t_2,t_3,t_4]$. The checker derives the other words and states from the table. Here $\ell$ is the least index visited before a read in segment 3. For all integers $a\ge0$, induction first on $a$ applications of segment 2 and then on $a$ applications of segment 4 gives

$$
Z O^a G \longrightarrow Z O^a U W \longrightarrow Z U X^a W
\longrightarrow O V X^a W \longrightarrow O Z^a V W
\longrightarrow O Z^a G .
$$

In this display the first arrow consumes $G$ **in place**. The full tape immediately after it is $Z O^a U W$. The clock is $t_0+t_2+t_4+a(t_1+t_3)$. The initial $\ell$ cells of the top digit $Z$ can be arbitrary because the only segment touching that digit is segment 3, which never inspects those cells. Its output has exactly the same leading cells. This relaxation is used only on the highest zero that can be flipped once before the next parse. A lower digit must match its whole codeword. The two repetitions can both be empty.

The search found six witnesses. For example $Z=1000$, $O=1010$, $G=1111$, $U=W=00$, $X=1010$, $V=10$, $P=A$, $Q=C$, $j=0$. The five costs are $4,12,7,4,6$, with $\ell=2$. This case costs $17+16a$ ticks for the left excursion. On the blank runs the first two witnesses in the file suffice, both with $G=111$ and different codes. All six are tested.

## Composing many returns

Decode contiguous left and right digit lists with values $x,y$ and widths $k,l$, measured in digits. For each batch choose a positive count $N$ with $x+N<2^k$ and $y+N<2^l$. These inequalities guarantee a zero for every carry, including the last, on both sides. In the relaxed top-digit case the first flip of that digit can be followed only by operations on strictly lower digits. The complete return restores $G$, keeps the gate state and head, and rewrites only the touched digits. Induction gives values $x+N,y+N$.

Let $s(z)$ be the number of 1 bits. The total count of trailing ones crossed while adding $N$ to $z$ equals $C(z,N)=N+s(z)-s(z+N)$, since every carry flips those ones to zero and exactly one zero to one. A spacer of cost $e$ immediately before digit $i$ in the right scan, indexing from zero, is traversed exactly $\lfloor(y+N)/2^i\rfloor-\lfloor y/2^i\rfloor$ times. These are the increments for which the lower $i$ bits overflow. Summing gives the exact batch clock

$$
N(t_0+t_2+t_4+5)+(t_1+t_3)C(x,N)+6C(y,N)
+\sum_{(i,e)}e\left(\left\lfloor\frac{y+N}{2^i}\right\rfloor-
\left\lfloor\frac{y}{2^i}\right\rfloor\right).
$$

Every term is calculated as an integer. [paired.py](paired.py) uses a binary search on the strictly increasing total when the time budget cuts through a candidate batch. It compares the available left guards by the number of ticks covered, then handles any final incomplete return with the literal interpreter. These modules are sufficient guards. Nothing proves that such guards occur forever.

## Independent replay

A trace row has the form `[line, cutoff, commands, endpoint]`. A command `[gap, rule, N]` asks for exactly `gap` literal transitions followed by $N$ gate returns under the indicated zero-based left witness. The last command `[gap]` has no batch. The endpoint stores the line, elapsed clock, state, head, population, minimum and maximum marked coordinates and all bits within that interval. A dot denotes no marks.

[replay.py](replay.py) uses a set of signed positions and the original table. Its only imported project component is the local module checker. For a digit with initial bit $b$ and $v$ visits, the final bit and number of carries are given by the remainder and quotient of $(v+b)/2$. The latter is the next digit's visit count. A spacer charges its fixed cost on every visit before the next digit. The checker pays the left base cost per return and the extra pump cost per carry, then pays for right digits according to the numbers of stops and carries. This procedure never needs to evaluate the aggregate formula, estimate a maximal batch or inherit the accelerator's decoded integer counters. It compares the final marked positions and all endpoint fields exactly. This is mathematical and software verification without a proof assistant.
