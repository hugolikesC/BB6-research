# A 33-digit counter in the fifth shell

[Team F](RESULT.md) · [Literal checks and formula](counter33.py)

The normalized table

    1RB0LE_1RC1RZ_1LD0RF_0RA1LE_0LD1LF_0LA0RE

halts after **1,918,461,384,155,419,673,421** transitions and leaves **34,359,738,525** ones. This includes the final move into Z. The halting status is already in [BusyCoq UBRRBAHaltv1.tm19](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/UBRRBAHaltv1.v#L74), whose block size suggested the width six. The following is a separate weighted proof.

## Notation and first exits

Each letter in a tape word below denotes six cells in physical left-to-right order.

    O 000000    T 000100    J 000011    A 110011
    K 011110    B 111100    G 100111    H 100100
    P 111111    U 011111    V 111110    Z 111011

A state followed by < reads the cell immediately to its left, a state followed by > the cell immediately to its right. The marked state is distinct from the letters in a tape word. In the following table the input state stands at the central cut and the output state is shown at the new cut. No exterior bit is read. The last row halts within the window.

| Input | Output | Steps |
|---|---|---:|
| O D< T | JA C> | 21 |
| A C> B | AA C> | 12 |
| A C> H | F< GB | 21 |
| A C> G | F< GP | 21 |
| A F< G | F< GG | 14 |
| J F< G | KK F> | 33 |
| K F> G | KK F> | 12 |
| K F> B | D< TG | 33 |
| K D< T | D< TB | 14 |
| K F> P | UV F> | 18 |
| V F> G | VK F> | 12 |
| V F> B | F< HG | 33 |
| V D< T | F< HB | 14 |
| U F< H | D< TH | 10 |
| K F> Z | UG, halt | 11 |

Run `python3 counter33.py` to check all 15 identities directly, the full blank prefix, the arithmetic, 988 short increment examples and five terminal paths. The program imposes no pattern outside a local job. It checks that no step reads outside its two words.

## The checkpoint

Write W for the fixed binary suffix

    110010 010010 010010 011110 010010 010010 011100

and X(y) for the 33 digits of y with least significant digit first. Each 1 is G. Zero is H in the first place and B everywhere else. The checkpoint is

    D< T B^n X(y) Z W

with blank exterior. The initial checkpoint has n = 0 and y = 1 at time 34,175, head −235, as verified by literal stepping.

The first seven rules bring the head to

    K^(n+2) F> b

followed by the higher digits and Z W. Here b is B for y even and P for y odd. The cost is 21 + 12n + 21 + 14n + 33 + 12n = 75+38n. Indeed the first rightward sweep deposits J A^(n+1), then the leftward one turns n+1 copies of G into input for a second rightward sweep.

For y even, use K F> B, then pass n+1 copies of K leftward. This gives the checkpoint at n+1,y+1 with total cost 122+52n.

For y odd and below 2^33−1, let h ≥ 1 be the number of trailing ones. Consume P for 18 steps, pass h−1 copies of G for 12 each and meet the next B. For h = 1 the marker V faces this B and the 33-step job leaves F< HG. For h > 1 a K faces it, the 33-step job leaves D< TG, and h−2 further K jobs and one V job leave F< H B^(h−1) G. Thus both routes use 33+14(h−1) steps and leave U immediately behind the returning head. The U job costs 10 and the remaining n+1 copies of K cost 14 each. The new checkpoint is again at n+1,y+1, with cost 124+52n+26h. All higher digits are unchanged.

## Summation and halt

Put N = 2^33−2. Over all N increments starting at y = 1, the sum of h is N+1−33 because each increment changes the binary digit sum by 1−h. Exactly N/2 of these inputs are odd. The time at the all-one checkpoint is therefore

    34,175 + 26N(N−1) + 122N + 26(N+1−33) + N.

Now b = P. After the preliminary sweep, consume P then pass 32 copies of G. This time the next letter is Z and the terminal job applies. The additional cost is 75+38N+18+12·32+11. The final tape word is

    K^(N+1) U V K^31 U G W

with blanks elsewhere. Counting its ones gives 4N+165. The local path to this first halt is deterministic and each preceding job has a nonhalting exit.
