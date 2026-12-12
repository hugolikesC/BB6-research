# The width-three holdout has one exact arithmetic gate

[Team F](RESULT.md) · [Research index](../../INDEX.md)

**Target** — line 14 of [the snapshot](../../sources/515.txt#L14), `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---`. Use `1RZ` for the final instruction. This is the only listed representative with the three local counter operations at width three in [the screen](frontier.log). The flip is longer than the geometric minimum for every one of its codes. [DeepMind’s pinned word-run file](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH.lean) already groups local updates. I derived the following arithmetic return and time analysis from the raw table. I make no priority claim.

**Result.** Starting at d = 12 and x = 1,620, follow [the arithmetic map](map14.py) until x = 2^(d−1). The machine halts from blank **if and only if** that equality occurs. No other failure of the map can occur on this orbit. The first checkpoint is at time 70,717. Each successful return has the exact cost in [weighted14.py](weighted14.py). At equality the remaining cost is 84·2^(d−1) + 8d − 64 and the final score is 6d+1. This is a reduction, with the equality question unresolved.

## Raw calculus

Read the tape in its physical order from left to right. Denote a cut by P | S. C(P,S) and B(P,S) put the corresponding state on the first symbol of S. L(P,S) and E(P,S) both have tape P 0 S. L puts B on the last symbol of P, E puts E on the first symbol of S. Unwritten cells at the ends are zero. Let W(x) consist of the low bits of x first, with three zeros after each bit and zero padding. T(x) = 1 W(x). A left digit zero is 111 and a left digit one is 011. Write D(d,v) for d such digits representing v, with the low digit **last**. A checkpoint is

    L(D(d,0), T(x)).

The machine on blank is there at t = 70,717 with B at position 27 and exactly 42 ones for the seed above. This is checked by [test14.py](test14.py) without acceleration.

The following rules are raw transitions with arbitrary untouched context. Concatenation is implicit.

| From | To | Cost |
|---|---|---:|
| L(P1,S) | L(P,1S) | 3 |
| L(P0,S) | C(P11,S) | 4 |
| E(P,1S) | C(P01,S) | 1 |
| E(P,0S) | L(P0,S) | 1 |
| C(P,11S) | E(P1,S) | 2 |
| C(P,10S) | B(P11,S) | 2 |
| B(P,0S) | C(P0,S) | 1 |
| B(P,10S) | L(P,1S) | 3 |
| B(P,11S) | Z with left P01 and right S | 2 |
| C(P0,0S) | C(P11,S) | 3 |
| C(P0 1^n,0S), n > 0 | L(P,1 0^(n−1) 1 S) | n+6 |

For the last rule C0 writes the right 1, the n moves D1 erase the run, D0 turns and E0 goes back. The moves B1, F0, E0 complete the rewrite. The following abbreviations are direct compositions.

| Input to C after P | Result | Cost |
|---|---|---:|
| 111S | C(P101,S) | 3 |
| 110S | C(P111,S) | 7 |
| 1000S | C(P1111,S) | 6 |
| 100S | C(P110,S) | 3 |
| 1010S | L(P11,1S) | 5 |
| 1011S | halt | 4 |

### Ordinary transfer

Use ν for the exponent of 2 dividing a positive integer. L(P011,S) becomes E(P111,S) in 12 steps. L(P111,S) becomes L(P,111S) in 9, and E(P,111S) becomes E(P011,S) in 3. Thus L with v > 0 reaches E with v−1 and the same right word in 12+12ν(v) steps. For k ≥ 0,

    E(P, 1 (1000)^k 0 S) → L(P, 1 0^(4k) 1 S)

takes 8+10k steps by E1, k uses of C on 1000 and the last C rule with n = 4k+1. This increments the right value. Until the available left value or the recognized right digits run out, m transfers take

    42m + 12(pop(v−m)−pop(v)) + 10(pop(n)−pop(n+m)).

Here n is the initial value on the right and pop counts one bits. The formula follows from the change in pop under one decrement and one increment. The transfer needs only the input through the first zero digit encountered in each increment. Nothing beyond that zero is read.

### Initial sweep

Set b = 2^(d−1). For d ≥ 1 the two L rules move 3d ones and consume a blank on the left. The d uses of C on 111 leave C(P01,T(x)), with P = 111 (011)^(d−1) = D(d,b−1). So far this costs 12d+4. With y = floor(x/2), the next 17 steps leave L(P,S) with

    S = 100001 W(y)   if x is even,
    S = 100010 W(y)   if x is odd.

For even x use C on 1000 then the last C rule with n = 5. For odd x use C on 110 then n = 4. The same statement with W(y) replaced by arbitrary context holds if the corresponding first five input bits agree.

## Misaligned words

At a pending carry the right word is 1 (1000)^h followed by the displayed suffix. The letters in this table are names of right words, independent of the control states.

| Name | Suffix | Allowed h |
|---|---|---|
| A | 11 000 W(x) | any |
| B | 101 000 W(x) | any |
| C | 1001 000 W(x) | any |
| D | 1001 0 W(x) | any |
| E | 1001 W(x) | 0 |
| F | 100101 0 W(x) | 0 |

All h+1 visible right digits equal 1. A **prepared** word with initial value n has these digits set to the bits of n, preserving the other symbols. It takes 2^(h+1)−1−n ordinary transfers to get to this carry. T denotes complete alignment and allows all remaining ordinary transfers. The initial sweep therefore gives T(2) for x = 0, D at h = 0 with argument floor(x/2) prepared at 0 for x odd, and A at h = ν(x) with argument floor(x/2^(h+1)) prepared at 2 for positive even x.

The function `body(h,c,x)` in [weighted14.py](weighted14.py) is part of the exact definition. Its seven outputs are cost, gain g, fee a, new preparation n, new h, name, argument. With a positive left value v, first decrement it, use E1, and scan h times by C on 1000. This costs 13+12ν(v)+6h. We now have C(Y 0 1^(4h+1), suffix), with Y the d-digit word for v−1. The body pays its stated additional cost and reaches L with d+g digits and value 2^g v−a. For a prepared output, apply the ordinary transfers just described. Combining the fee and these transfers gives w in `carry` of [map14.py](map14.py). For an aligned T output the argument of that unweighted map is the resulting right value before the final discharge.

### Derivation of the body

For ease of checking all branches, write Q = Y 0 1^(4h+3), p = floor(4(h+1)/3), e = (h+1) mod 3 and s = 2^(p−1). If e = 0 then Q is already a digit word of length d+p and value 2^p v−s. For the other branches, and where explicitly used below, the common gap calculation is

    L(Q,1U) → C(Z 01, 1^e U)
    Z = Y 111 (011)^(p−1).

The L rules and p uses of 111 give this in G(h) = 13+12h+3p steps. The value of Z is 2^p v−s−1. Let y = floor(x/2) unless specified. The formulas below always use the first zero rule for C with positive n by counting the terminal ones of its left tape.

* **A.** Use 110 then n = 4h+4. The result is L(Y,1 0^(4h+3) 1 0 W(x)), giving D at h, prepared at zero.
* **B.** Use 1010 to reach L(Q,1 00 W(x)). For e = 0 this is already T(0) if x = 0, or B at k = ν(x) prepared at zero, with argument floor(x/2^(k+1)). Otherwise apply the gap calculation. For e = 2 use 110 then n = 4 to give E prepared at zero. For e = 1 and even x, use 1000 then n = 5 to give T(2) if x = 0, or C at k = ν(x) prepared at 2. For e = 1 and odd x the right word is 1001 000 W(y), so the remaining body is C at h = 0 with left prefix Z in place of Y. This uses the body alone, without a second initial decrement.
* **C.** Put k = ν(x+1), u = floor(x/2^(k+1)). Scan 100, then k+1 copies of 1000 and apply n = 4k+4. This gives L(Q,1 0^(4k+3) 1 000 W(u)) at cost 19+10k. For e = 0 the result is C at k prepared at zero. Otherwise apply the gap. For e = 2, 110 then n = 4 give D at h = 0 with argument x+1, prepared at zero. For e = 1 and k positive, 1000 then n = 5 give T(2x+4). For e = 1 and k = 0 there are 2+ν(u+1) consecutive copies of 1000. Scan these, then take n = 9+4ν(u+1) to get the same T(2x+4).
* **D with x even.** Scan 100, then 1000, then n = 4 to get L(Q,1 0001 0 W(y)). For e = 0 this is D at zero prepared at zero. Otherwise apply the gap. For e = 2, 110 then n = 4 give F at y prepared at zero. For e = 1, 1000 leaves C(Z 0 1^5,10 W(y)). If y is even, 1000 then n = 9 give T(4) when x = 0 or B at k = ν(x) prepared at 4. If y is odd, 1010 reaches L(Z 0 1^7,1 00 W(floor(y/2))). Apply the gap at h = 1, then 110 and n = 4, to give E prepared at zero.
* **D with x odd.** Scan 100 then 1010 to reach L(Q 011,1 00 W(y)). For e = 0 the left value is 2^(p+1)v−2s+1. The right word is T(0) when y = 0 or B at k = ν(y) prepared at zero. Otherwise use L on 011, E1 and n = 1 to get L(Q 111,11 0 W(y)) in 20 steps. The next gap takes G(h+1)−3 steps because one of its initial ones is already on the right. For e = 1 the new remainder is 2. Use 110, then k = ν(y+1) copies of 1000 and n = 4k+4. This gives C at k prepared at zero. For e = 2 the new remainder is zero. The rule n = 1 gives T(1) when y = 0, or A at k = ν(y) prepared at 1.
* **E.** Here h = 0. For x even, 100 then 1000 then n = 4 give L(Q,1 0001 W(y)). Use the gap, then 1000. For y even take 1000 and n = 9, giving T(4) when x = 0 or A at k = ν(x) prepared at 4. For y odd take 110 then n = 8, giving D at h = 1 prepared at zero. For x odd use 100 then 110 and n = 3. This gives L(Q,1 0010 W(y)). After the gap the next word is exactly the input to the D body at h = 0 and argument y, with Z in place of Y.
* **F.** Here h = 0. Use 100 then 1010 to get L(Q 011,T(x)). Process the trailing 011 and increment x to x+1 in 20+10k steps, k = ν(x+1). At L(Q 111,T(x+1)) shift the six ones and the preceding zero and take two copies of 111, costing 28. This leaves C(Y 111 011 01,1 W(x+1)). If k = 0 use 110 then n = 4 to give D at zero prepared at zero. Otherwise use 1000 then n = 5 to give A at k prepared at 2.

In every branch with k derived from the first 1 of a positive integer z, the unread argument is floor(z/2^(k+1)). When derived from the run of low ones of z, k = ν(z+1), the unread argument is again floor(z/2^(k+1)). Preparation amounts always fit the visible digits. The C and D calls inside B and E above use only the indicated suffix and one bounded subcall. [test14.py](test14.py) verifies body times and the full resulting tapes at 10,752 different inputs, and checks that the prepared version unfolds to the unweighted one. The general proof is by the displayed rewrites.

## Why the carries cannot exhaust the left tape early

The following argument also proves the arithmetic map terminates at every allowed input. Interpret a name, h and x as a purely arithmetic call. Its outcome is a triple (g,U,R) meaning total width gain g, final left value 2^g(v−U) and final right value R before the terminal ordinary transfers. A T value r gives (0,0,r). A local update (j,w) followed by (i,U',R) gives

    (i+j, (w+U') / 2^j, R).

All fees w are positive. The inequality v > U is therefore sufficient to justify every intermediate decrement, preparation and carry. At the end the ordinary transfers take the remaining left value to zero. The next checkpoint has width d+g and right value 2^g(v−U)+R.

### Termination and bounds

It is useful algebraically to count the E-odd row as (1,1) then D at zero with argument floor(x/2). Only the combined operation is needed on tape. All recursive arguments decrease except A to D at the same x, B to E at the same x, and C in residue e = 2 to D at zero with x+1. For x ≥ 2 this last call either stops or goes to an argument at most floor((x+1)/4) < x. At x = 0,1 the extra calls D₀(1), D₀(2) go to C₀(0), E(0) respectively, both terminal. Other zero calls end in at most a short chain through B₀, C₀, D₀, E or F, with D₀(0) terminal. Thus finite evaluation and induction on call depth are legitimate.

Here and below subscripts on letters indicate h. For all calls,

| Name | Upper bound for U | Upper bound for R |
|---|---:|---:|
| A_h | 2^(h+1) + x + 2 | x+4 |
| B_h, C_h | x+2 | 2x+4 |
| D_h | x+2 | x+4 |
| E | 2x+2 | 2x+4 |
| F | x+2 | 2x+4 |

The following details give the inequalities for the induction. In these bounds s = 2^(p−1) as before. When k counts low zeros, put a = 2^k and x = a(2u+1). For low ones use x = a(2u+1)−1. Always substitute the bound on the child into (w+U')/2^j. For R the claims follow by substitution of the child argument, using R(D₀(1)) = 4 for the C row with x = 0 and e = 2. In particular a D call can pass at most floor(x/2) to a child and its own terminal values are at most 4.

* The A row is exact addition of 2^(h+1) to D. F even costs at most (4+x/2+2)/4. F odd costs at most (4a+u+2)/4 with x = a(2u+1)−1. E odd costs at most (1+floor(x/2)+2)/2. E on x = 4u+2 costs at most (5+u+2)/2. For positive x divisible by 4, E costs at most (4a+u−1)/2. E(0) costs 1.
* For B in residue e = 2 the bound is 1/2+(2x+4)/2^p with p ≥ 2. For e = 0 and x positive it is 1/2+(2a+u+1)/2^p with p ≥ 4. For e = 1 and x even positive it is 1/2+(2a+u)/2^p. The remaining terminal cases cost at most 1.
* C in residue e = 0 has bound 1/2+(2a+u+1)/2^p with p ≥ 4, using low ones. For e = 1 the cost is at most 1. For e = 2 it is at most 1/2+(x+5)/2^p with p ≥ 2.
* Define H = 2^p(U(D_h(x))−1/2). The bounds below are immediate after expressing x in each specified form. For an odd x in the first or third residue with x > 1, put x = 2a(2u+1)+1. For an odd x in the middle residue put x = 2a(2u+1)−1.

| e | Condition | Upper bound on H |
|---|---|---:|
| 0 | even | x/2+3 |
| 0 | odd > 1 | (2a+u)/2 |
| 0 | 1 | 0 |
| 1 | 0 | 1 |
| 1 | odd | (2a+u+2)/2 |
| 1 | 4u+2 | (6+2u)/4 |
| 1 | positive multiple of 4, x = a(2u+1) | 2a+u−2 |
| 2 | even | x/2+4 |
| 2 | odd > 1 | (4a+u+1)/4 |
| 2 | 1 | 1/4 |

This proves the table for D and the following sharper bounds. In the e = 0,1,2 rows the minimal p is 4,1,2 respectively. For h ≥ 1 in the middle row we even have p ≥ 5.

    H ≤ 2x+8.
    U(D_h(x)) ≤ 3/2+x/8                     if h ≥ 1.
    U(D₀(x)) ≤ 5/4+x/4                      if x is not a positive multiple of 4.
    U(D₀(a(2u+1))) ≤ a+u/2−1/2              if a = 2^k ≥ 4.

### Preserving a domain with one remaining test

Work with d ≥ 12, b = 2^(d−1), 0 ≤ x < 2b and x different from b/2 and 3b/2. The seed satisfies this. Suppose also x ≠ b. Put L for the total initial deficit including all calls, so the next right value is x' = 2^g(b−L)+R and b' = 2^g b.

* x = 0 gives L = 1, g = 0 and R = 2, hence x' = b+1.
* For positive even x put h = ν(x) and y = floor(x/2^(h+1)). The initial preparation and A action give L = 2^(h+2)−2 + U(D_h(y)). The exclusions imply h ≤ d−3. If h ≤ d−5 then y < b/2 and L < b/4−2+3/2+b/16 < b/2. For h = d−4, y ≤ 7 and p ≥ 12, so H ≤ 22 gives U < 1 and L < b/2. For h = d−3, y ≤ 3 and U ≤ 3/2+3/8 < 2, hence b−2 ≤ L < b. In this last case x' ≤ 2·2^g+7 < b'/2.
* For odd x let y = floor(x/2) < b. We have L = 2 + U(D₀(y)). If y is not a positive multiple of 4, this is less than b/2 by the sharper bound. If y = a(2u+1) and 4 ≤ a ≤ b/4, the bound 2+a+u/2−1/2 < b/2 follows from u < b/(2a) and a ≥ 4. The only other case is y = b/2, when L ≤ b/2+3/2 < b. Its first D step has gain 1 and fee b−3, making the deficit b+1 relative to 2b. It goes to B_(d−2)(0), which adds at least p = floor(4(d−1)/3) bits, with R ≤ 4. Thus x' < b'/2 here too.

Every case has L < b. This proves the needed strict inequalities even before a preparation, since future fees are nonnegative. Either L < b/2, giving x' > b'/2, or the upper bounds above give x' < b'/2. Also x' < 3b'/2. Indeed for x > 0 the terminal R is at most b+3 and g ≥ 2, except x = 1 which gives g = 1 and R = 4. This establishes the domain at the next checkpoint and leaves only the single separate test x = b. Width never decreases.

## What happens on equality

For x = b we give the full terminal path. Positions in this paragraph are zero-based indices in the right word of L. All unlisted bits are zero.

1. At 12d+21 after the checkpoint, v = b−1, width d, the right 1s are at 0, 5, 4d−2. Transfer b−1 times from n = 2. Only the low d digits are used. At time 42b−19 the left is unary again and the 1s are at 0, 1, 4d−3, 4d−2.
2. Another initial sweep of 12d+21 gives v = b−1 and right positions 0, 4, 4d−2, 4d−1. One transfer costs 20. The D₀ body and its initial decrement use 87 more steps, exactly the zero-argument computation, preserving the two distant bits. This gives width d+1, v = 2b−6 and positions 0, 9, 4d−5, 4d−4. Elapsed time is 42b+12d+109.
3. Transfer b−5 times from n = 4 to b−1. The time is 42b−178−10d since pop(2b−6) = d−2. The left value is now b−1 and the right word is 1 (1000)^(d−2) 1011. Decrement in 12 steps, use E1, scan d−2 copies of 1000, then use the four-step halt. This takes 6d+5 steps.
4. The remaining left digits represent b−2 in d+1 digits, contributing 2d+5 ones. The appended 0 and 4d−7 ones together with the final three writes of 1 contribute 4d−4 more. Thus time from equality is 84b+8d−64 and score 6d+1.

These deterministic paths never use a transition from Z. If the test never succeeds, each return adds positive finite time, so there are nonhalting configurations at unbounded times. Conversely the explicit terminal computation proves the other direction.

## Checks and remaining gap

```sh
python3 test14.py full
../../build-cxx run14.cpp -o run14
./run14 1000000 10000000000000 50000 >replay14.log 2>replay14.stat
cmp long14.log replay14.log
cmp long14.stat replay14.stat
```

[Weighted checks](weighted14.log) · [Long run](long14.log) · [Summary](long14.stat). The C++ code stores maximal one-bit intervals of the right value and left deficit. Adding or subtracting a power of two flips the corresponding carry or borrow run. At the end of a return it adds the high bit and subtracts each left-deficit interval by two endpoint operations. A million successful returns reach d = 174,632,084. This computational prefix cannot establish that the equality is avoided forever. The admissible warm start (d,x) = (12,91) reaches equality one return later. Thus the domain above cannot alone prove divergence.

### Independent dense replay

`python3 replay14.py` uses the timed preparation rules to recompute all one million returns with [a second bit representation](replay14.py). It agrees on all 45 published checkpoints, including the final width and the high and low 64 bits. [The replay log](replay14.log) also hashes the resulting dense array of 256-bit limbs. The first 991 returns are additionally checked by full Python integer equality.

In this replay, read n low bits, append a temporary 1 at position n, and compute the gain g. Take the answer only if 4n > 3g+3. Indeed, the constant-output finishes in [the prefix proof](CODES14.md) could only occur after shifting at least n bits to reach argument zero or one. The phase 4l−3g in those rows is at most 2, ruling that out. In a regular finish m = (3g+3)/4 < n, so the added 1 lies outside the determining prefix. The full right value can then be updated by dropping m−1 low bits, subtracting W−4 and the last low bit, and adding the new leading power of two. The deficit is checked strictly below that power on every iteration. If the guard fails, the code requests more low bits before acting.

[One-return precursor count](CODES14.md) · [Limits on possible invariants](DENSITY14.md)
