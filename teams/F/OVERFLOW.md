# A four-instruction mutation with nine expanding rounds

[Team F results](RESULT.md) · [Research index](../../INDEX.md)

The table is **`1RB0LF_1RC1RZ_1LD0RF_1RA0LE_0LD1LD_0RD0RB`**. It differs from the champion at A1, E1, F0 and F1. Dahoas proved halting in [BusyCoq PR 19](https://github.com/ccz181078/busycoq/pull/19), consolidated in [PR_SOBC.v, module TM1](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/PR_SOBC.v#L1-L1088). I used that source for the digit interpretation, participating raw rewrites, checkpoint and terminal suffix. The work here adds an exact weighted derivation with a finite straight-line integer expression for **both** time and score, a simpler update for the compressed words, an explicit comparison with mxdys, and independent raw-cell checks. There is no priority claim.

The exact answer for this machine is given by [overflow.expr](overflow.expr), using binary +, −, × and unary pow2, all over natural numbers. The final labels are `time` and `ones`. The following derivation defines the same integers without the file. Useful checksums are

| Quantity | Residue modulo 2⁶⁴ |
|---|---:|
| T, including the move into Z | 55,600,528 |
| Final ones | 4,711 |

Both numbers are smaller than a tower of twos of height 24. The machine cannot improve either champion lower bound.

## Literal transitions

Write each half-tape **nearest first**, with the head reading the first symbol on the right. Encode a digit 0 by 100 and a digit 1 by 111, with six ones and infinitely many zeros at the outer end of the left stack. All words below are strings, concatenation is implicit. Let U = 011 and V = 010101. For digits x and unencoded right word r, L(x,r) has head E reading 1010r. R(x,r) has head C reading 11r. C(x,r) has head C reading 1r. Each has the left stack encoding x. Put R_m = 1 U^m 01 followed by blanks. A round starts in L(X,R₂).

Every identity below is checked in `micro()` of [overflow.py](overflow.py). Lowercase x and r denote unexamined context. When x is present, only the first bit of its encoding, always 1 even at the header, is needed. A terminal 01 in the two turning rules is followed by blanks.

| Before | After | Steps |
|---|---|---:|
| L(0x,1r) | L(x,1Ur) | 19 |
| L(10x,1r) | R(11x,Ur) | 40 |
| L(11x,1r) | L(x,1Vr) | 6 |
| R(x,Ur) | R(0x,r) | 3 |
| R(x,UVr) | R(10x,Ur) | 28 |
| R(x,01) | L(x,R₁) | 48 |
| L(empty,1r) | C(00,r) | 48 |
| C(x,Ur) | C(1x,r) | 7 |
| C(0x,Vr) | C(001x,r) | 28 |
| C(1x,Vr) | L(x,1U01r) | 13 |
| R(x,UU01r) | C(000x,r) | 9 |
| C(1x,01) | L(x,R₀) | 13 |

From blank, take 5,406 transitions to L(X,R₂) for X = (10)^9 11010011000011. The literal check includes all six left header cells.

## Saturation

Parse x greedily from the near end into tokens 0, 10, 11. A dangling 1 is disallowed. Each increment I passes leading tokens 0 unchanged and changes each leading 11 to 10. It stops by changing the first 10 to 11. Its intrinsic cost c from L(x,1r) to R(I(x),Ur) is 40 plus 22 per passed 0 and 34 per passed 11. This follows by nesting the first five raw identities. Repeated use of the fourth, sixth and first identities takes R(x,U^m 01) to L(x,R_(m+1)) in 48 + 22m steps. Hence a full increment from L(x,R_m) increases m by two and adds 70 + 22m to c.

Saturating X changes every token 10 to 11. Compute the count n of increments and their **sum of intrinsic costs** I by starting with (0,0) and processing tokens from the far end. Each new pair uses the old n.

| Prepended token | New count | New intrinsic cost |
|---|---|---|
| 0 | n | I + 22n |
| 11 | 2n | I + 74n |
| 10 | 2n + 1 | I + 74n + 40 |

Indeed, 11 passes a carry, becomes 10 and is restored by the next increment. An initial 10 first needs one extra increment. For a compressed run of a tokens 10, set Δ = (n + 1)(2^a − 1). The resulting pair is (n + Δ, I + 74Δ − 34a) by summing the geometric progression. Starting from m = 2, the right turns add 22n² + 92n to I.

## Overflow and the next round

Process the saturated tokens far to near, starting with y = 00 and cost O = 48. The following updates follow from the last six raw identities and the intrinsic increment. They compute the return from L(saturated X,1r) to C(y,r).

| Prepended token and current y | New y | Add to O |
|---|---|---:|
| 0, any y | 1y | 26 |
| 11, y = 0x | 001x | 34 |
| 11, y = 1z | 000 I(z) | 28 + c(z) |

In the third case, the outgoing six steps, the 13-step turn and the nine-step closing rewrite add 28. The increment must stop inside z. The finite checks require this each time.

There are 2 + 2n right blocks U. Cross them in 7(2 + 2n) steps, finish in 13, then perform one increment at m = 0. Since y starts with 0, that increment costs 34n + 40 + 70. It turns 1^(2n+1) y into (10)^n 11 tail(y). The next right counter is again 2. Thus the exact round adds

**I + 22n² + 140n + 137 + O.**

The first round gives n = 1,535. The new X starts with (10)^1535 followed by 11010101010101010101000000001010011. From the blank tape this takes exactly **52,171,735** transitions.

### Avoiding expansion

Put P = 10. Use a list of pairs (a,b) for the concatenation of words P^a b, each b a short string. The first round can use the uncompressed X. For the next eight rounds process each finite b with the overflow table, after saturating it. Use seed 00 at the far end and seed 0010 for each other b. Keep the cost starting at 48 only once.

For any preceding P^a with a ≥ 2 the saturated run consists of a tokens 11. If the current intermediate word is 0x, the resulting word is 0010 P^(a−2) 1x and the additional cost is 34a. If it is 1z the result is 0010 P^(a−2) 0 I(z) and the cost is 34a + c(z) − 6. These identities follow by induction using the last two rows of the overflow table. In either case the next short word can operate on just 0010, leaving the rest untouched. In particular, computing I(z) must never need unknown digits after that prefix.

After the final increment, prepend (n,110). Replace each old (a,b) by (a−2,w), where w is 1x or 0 I(z) as above, except use a−1 for the very first old pair. This exception follows from 11 tail(0010) = 110 P. All exponents entering these eight rounds exceed the required minimum, as checked using integer lower bounds. All short words parse and every local carry terminates in the known part. These checks depend on finite bit strings, never on modular guesses about leading digits.

## Last phase and score

After nine rounds saturate once more, computing n and I for this last phase. The last finite saturated word has length 51, ending in **0111100011011**. Everything before this suffix parses as 0 or 11. Let z and p count those two tokens, including all compressed pairs in p. The first and third raw rules skip these tokens at cost 19z + 6p. At the remaining suffix, 896 steps reach B reading 1. The next transition writes 1 and halts. This finite run uses the left blank exterior and only the initial 10101 on the right. It leaves exactly 34 ones in the tested area. No farther right cell has been examined. Consequently the last phase adds

**I + 22n² + 92n + 19z + 6p + 897**

and the final score is **34 + 2(2 + 2n) + 1 + 2z + 3p**. The disjoint exterior contributions come from the U blocks, the ending 01, and the U and V copies left by skipping. Every step in the derivation is deterministic, with no rule out of Z. This establishes the first halt.

## Comparison and testing

The second round alone has **n = 4095 · 2^1535 − 1**. Indeed its finite tail contributes 4,094, followed by the 1,535 identical prepended tokens. Each later full round and the terminal phase have at least 2^n − 1 increments, since the preceding round creates n leading tokens 10. In particular the final score already exceeds 2^1535, and the time bounds that score from above. This proves strict dominance over both finite maxima from the other tables through distance four.

Write B₀ = 1, B_(j+1) = 2^(B_j). Let L be the number of digits at a round start. Initially L = 32. We have n < 2^L, I ≤ (40 + 22L)n and O ≤ 48 + L(112 + 22L), since the intermediate overflow word has length at most L+2 and c(z) ≤ 40 + 22(L+2). The output length is exactly L + 2n + 3. Thus with a common bound b ≥ 65,536 on L and elapsed time, the length and elapsed time after a round or the terminal phase are below 2^(4b) ≤ 2^(2^b). The score is also below this since every new 1 costs a transition. Start with b = B₄ and use ten phases to get B₂₄.

For comparison, in the [champion recurrence](../../champion/PROOF.md), g(6) = 63 > B₃ and g(x) = 2^x − 1 takes integer x > B_j to g(x) > B_(j+1). Seven updates and a new seed already pass B₁₀. The next counter runs more than 15 increments since the first h is at least 20, so the champion’s score alone exceeds B₂₄.

Run the following from this directory.

```sh
python3 overflow.py reproduced.expr
cmp overflow.expr reproduced.expr
../../build-cxx literal.cpp -o literal
python3 overflow_test.py
```

The independent C++ tape simulation checks the entire first round, ending at head position 9,309 with 6,219 ones. The Python checks include 1,188 short literal rounds, 40 expanded substitutions of the actual buffer shapes and the raw terminal segment. No finite samples are used to infer recurrence for larger exponents.
