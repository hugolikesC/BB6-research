# Exact times and scores of eight related halters

[Team F](RESULT.md) · [Raw rules and coefficients](eight.py) · [Tests](eight_test.py) · [Values](eight.log)

In the wider inverse search three tables reduce to cases in [BusyCoq SOBCv3.v, modules TM5–TM12](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/SOBCv3.v#L78-L1147). That file already proves halting of all eight. I use its checkpoints and the three successive binary counter phases. Here I derive exact raw costs, compare the scores and give one common short proof for all eight. The initial state is A. The final instruction always writes 1 and enters Z.

Put

    p = (2^96 − 1)/3 = 26,409,387,504,754,779,197,847,983,445
    M = 2^p

For every table the answers have the form

    time = 2M² + A M + C
    ones = (M+B)/3.

Each row of [eight.log](eight.log) gives the module number, machine, exact integers (p,A,C,B), and two residues (time,ones) modulo 2^64. The time winner among the eight is TM6. It shares the highest score with TM5, TM8 and TM10. All eight times are less than 2^(2^97), hence less than the mxdys time. Indeed A < 2^110 and C < 2^220 by direct integer calculation, so the time is below 4M². The mxdys score alone exceeds a tower of six twos by [the central recurrence](../../champion/PROOF.md).

Run `python3 eight.py` and `python3 eight_test.py` with assertions enabled. The first checks the exact start and local instructions. The second independently checks 905 finite samples or substitutions per machine. The identities for unbounded widths follow below.

## Parameters

| Case | Machine | Initial time |
|---|---|---:|
| 5 | `1LB0RB_0RC1RE_1LD1RC_1RB0LC_1RF0RA_1RZ0RA` | 171737 |
| 6 | `1LB0RB_0RC1RE_1LD1RC_1RB0LC_1RF0RA_1RZ1LB` | 172355 |
| 7 | `1LB0RB_0RC1RF_1RZ1RD_1LE1RD_1RB0LD_1RF0RA` | 171737 |
| 8 | `1RB0RD_1LC1RB_1RD0LB_0RB1RE_1RF0RA_1RZ1LD` | 171753 |
| 9 | `1RB0RF_1LC1RB_0RD0LB_1RZ0LE_1RE0RA_1RD1RE` | 171751 |
| 10 | `1RB0RD_1LC1RB_1RD0LB_0RB1RE_1RF0RA_1RZ0RA` | 171135 |
| 11 | `1RB0RD_1LC1RB_1RD0LB_0RF1RE_1RE0RA_1RZ1RB` | 171135 |
| 12 | `1RB0RD_1LC1RB_1RD0LB_1RF1RE_1RE0RA_1RZ0LE` | 171143 |

| Case | Q | H | V | β | ε | λ | η | terminal word f |
|---|---|---|---|---:|---:|---:|---:|---|
| 5 | C | F | E | 0 | 0 | 2 | 0 | 001111 |
| 6 | C | F | E | 0 | 2 | 2 | 0 | 001111 |
| 7 | D | F | F | 0 | 0 | 2 | 0 | 0001 |
| 8 | B | F | E | 0 | 2 | 0 | 0 | 001111 |
| 9 | B | E | E | 2 | 0 | 0 | 2 | 0011 |
| 10 | B | F | E | 0 | 0 | 0 | 0 | 001111 |
| 11 | B | E | E | 0 | 0 | 0 | 0 | 0001 |
| 12 | B | E | E | 0 | 0 | 0 | 2 | 0011 |

## Literal identities

Write words in physical order. The marker Q< reads the cell just left of the marker and Q> the cell just right. A is the actual state A. The following jobs read only inside the indicated finite input. Each gives the exact output and exit at the indicated time. The last uses blanks following 11, as many as needed to fill the length of f. Its cost is 4+ζ with ζ = 4 for length six and 0 otherwise.

| Before | After | Cost |
|---|---|---:|
| 1 Q< 0 | Q< 01 | 3 |
| 10 Q< | Q< 01 | 2 |
| Q> 1 | 1 Q> | 1 |
| 00 Q< 0 | 111 H> | 4+β |
| 1 H> 1 | 10 A> | 1+ε |
| V> 1 | 0 A> | 1 |
| V> 0 | 1 H> | 1 |
| A> 11 | 01 V> | 2 |
| 0 A> 0 | 01 Q> | 1+λ |
| A> 101 | 001 Q> | 3+η |
| V> 11 then blanks | f Z> | 4+ζ |

The checker `micro` tests each row on the raw table. In particular H acts like V on its first 1, with ε additional steps and a required 1 immediately to the left. Every use of H below has that 1.

Let a = β+ε, e = a+λ, D = 100, U = 111. Define

    L(x,m) = x Q< 010 1^m
    R(x,m) = x 101 Q> 1^m

with blanks beyond the finite words. If unspecified, x can include any untouched left context. Three identities will be used repeatedly.

1. Each trailing 1 crossed to the left before 0 becomes an extra 1 just after that 0 in three steps.
2. A rightward Q crosses j ones in j steps. At the following 0, the second row applied to the previous 1 and this 0 takes two steps. Moving back left over the remaining j ones takes 3j steps. Thus R(x,j) reaches L(x,j+1) in 4j+4 steps after a further application of the second row to the 10 of the marker. If there are m more ones beyond that 0 they concatenate to give L(x,j+1+m) for the same cost.
3. On entering H with 3h+1 ones then 0, a run of h triples becomes (001)^h with V poised on the next bit if h is positive. The final 10 becomes 01 with a right-moving Q. The total cost is 3h+2+ε+λ, also valid for h = 0. On 3h+2 ones then 01 the same h triples are followed by 1101 becoming 0001 with a right-moving Q in 3h+4+ε+η total steps.

## Three saturations and two overflows

Use D and U for binary digits zero and one, least significant on the right. From L(x D U^h,m), cross the 3h trailing ones. The last two zeros of D together with the next zero become 111 followed by H. This leaves 3h+1 ones and a zero to process. By the third identity and 1(001)^h = D^h 1 the result is R(x U D^h,m). Including the rightward excursion gives L(x U D^h,m+1) at total cost

    12h + 10 + e + 4m.

A width w counter of value y needs N = 2^w−1−y increments to become full. The sum of the h values is N−w+popcount(y), since each increment changes the number of one digits by 1−h. Saturation increases m to m+N and costs

    S(w,y,m) = N(22+e+4m) + 2N(N−1) − 12(w−popcount(y)).

**First overflow.** When m = 1+3b the rule is

    L(x D 1 U^n,m) → L(x U D^n 1011 D^b,1)
    cost F(n,m) = 12n + 5m + 18 + 2a + λ + η.

Cross 3n+1 ones, turn on 000, process 3n+2 ones then 01. The result is x U D^n 10001 Q> followed by m−1 ones. Cross those m−1 ones, turn in two steps and move back over m−1 ones. This leaves x U D^n 1000 Q< 0 followed by m ones. Turn on 000, process m = 3b+1 ones and the next blank, then use R at length zero. The sum of costs is

    9n+3 + (4+β) + (3n+4+ε+η) + 4(m−1)+2
        + (4+β) + (3b+2+ε+λ) + 4.

**Second overflow.** For any m,

    L(x D 1011 U^n,m) → L(x U,3n+4+m)
    cost G(n) = 21n+30+e.

Cross 3n+2 ones and use the second row on 10. This leaves x D Q< 010 followed by j = 3n+3 ones, a zero and m ones. Turn and process 10 in 6+e steps to give x U 101 Q> with that same suffix. Use the rightward excursion with those extra m ones. This takes 9n+6 + 2 + (6+e) + 4j+4 steps.

**The actual inputs.** A literal replay from blank ends at L(11 D^9 1 D^96,1) at the listed time, with the leftmost 1 at position −10 and head at 307. Apply S(96,0,1), leaving 2^96 ones on the right. Use F(96,2^96) to obtain L(11 D^8 U D^96 1011 D^p,1). Apply S(p,0,1), leaving M ones on the right. Use G(p) to obtain L(11 D^8 U D^95 U,3p+4+M). The final counter has width 105 and value y = 2^96+1. Apply S(105,y,3p+4+M), leaving

    r = 3p+4+M+2^105−2^96−2.

This is 2 modulo 3, since p is odd and M ≡ 2 modulo 3.

**Terminal phase.** In L(11 U^105,r) cross all 317 ones, then turn using two exterior zeros and the adjacent zero. The resulting 111 H> faces 318 ones then 0. Write 106 triples 001, use V on 0 and continue on r ones. Write (r−2)/3 triples 001 and apply the terminal row. The final words have exactly

    110 + (r−2)/3 + popcount(f)

ones. The cost is 951 + (4+β) + 318+ε + 1 + r−2+ε + 4+ζ, or r+1276+β+2ε+ζ. The output reaches Z for the first time since no valid row can pass through Z. Adding the initial time and the six displayed costs gives the stated polynomial. In particular the quadratic term comes solely from S(p,0,1), which is 2M²+(20+e)M−22−e−12p.
