# Two positive return maps at distance four

The following are independently derived weighted versions of known nonhalting cases. See [Indv1.nonhalt190](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/Indv1.v#L589) and [Indv3.nonhalt591](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/Indv3.v#L1792). Below, words read left to right with blank cells outside. `python3 returncheck.py` compares the first 32 checkpoints of each with direct stepping. The proof uses the complete first-return derivations, independent of those samples.

## Left gap

The table is `1RB1RA_1RC1LB_1LD0RF_1RA0LE_1RZ1LD_1RA1RF`. At t = 141 it reaches F scanning the first blank immediately after

    1^n 0 1^(4n−1)

for n = 3. This returns to the same form with n increased by one in 5n² + 21n + 18 steps.

1. Four moves F0, A0, B0, C0 reach D looking left across 4n+2 ones with a final 1 to the right. Each D1, E1 pair converts 11 to 10 while moving left. At the separator the moves D0, A1, A0 enter B. Sweeping through the ones to the left by B1 reaches B at the blank preceding 1^(n+4)(01)^(2n). This has used 5n+13 steps.
2. B0 and C1 give F on the first cell of the y-run in 1^x 0 1^y (01)^(2k), with x = 1, y = n+3 and k = n.
3. For k positive, scan y ones by F1, do F0, A1, A0, sweep left through y+4 ones by B1 and repeat B0, C1. This maps (x,y,k) to (x+1,y+3,k−1) in 2y+9 moves.
4. The last scan crosses 4n+3 ones to the blank. Summing these costs gives the claimed time. No E0 rule is used, so the same infinite run holds for every choice of that instruction.

## Right gap

The table is `1RB1RA_1RC1RZ_1LD0RE_1LF1LC_0LD1RC_1RA0LE`. At t = 188 it reaches E scanning the blank after the entire displayed word, **including the ending zero**,

    1^(4p+1) (01)^(2q+1) 0

with (p,q) = (0,3). The return is (p,q) ↦ (q,p+1).

Write D(x,k,r) for D on the last cell of 1^x followed by 1^k r. Interpret a missing right word as blank.

* E0, D0, F1, E0 and repeated D1, C0 convert the last 2q pairs. In 4q+4 moves we have D(4p+1,4q,001).
* From D(x+2,2b,0r), in 4b+6 moves we get D(x,2b+3,r). The incoming D1, C1, E1 create the first 01, then C1, E1 write b more such pairs. C0 writes a 1, and D1, C0 convert the b+1 pairs back to ones.
* From D(x+2,2b+1,r), the same rightward scan ends with a C1, giving E scanning r after the word 1^x (01)^(b+1) 0 in 2b+4 moves. If r starts with zero, four more moves E0, D0, F1, E0 and another left sweep are possible.
* Combine the preceding two rules. The configuration D(x+4,2b,0(01)^j) goes to D(x,2b+2,0(01)^(j+1)) in 8b+18 moves. Apply p times starting at b = 2q and j = 1.

Now g = 2q+p and j = p+1. From D(1,2g,0(01)^j), do D1, C0, D0, F0 on the blank left margin. Scan 2g+3 ones by A1. The eight steps A0, B0, C1, E0, D0, F1, E1, C0 give D(2g+5,2,(01)^(j−1)) at cost 2g+15. Apply the even rule j times. Each actual pair contributes the 0 of the rule and one additional 1, until the last application takes a blank. These j applications have costs 10+8i for i from 0 to j−1. This leaves D(2g+5−2j,4j+1,blank). One final odd rule in 4j+4 steps gives the desired return. All counts are nonnegative for every p,q ≥ 0, since the last x before the odd rule is 4q+3.

The total return time is

    4q + 4 + sum_{i=0}^{p−1} (8(2q+i)+18) + 2g + 4j² + 10j + 19.

Both maps iterate for arbitrarily many positive-duration rounds. An earlier halt is impossible since a halted configuration lacks a successor.
