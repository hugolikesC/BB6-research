# Moving a displaced bit on line 144

The machine is `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` from the [November 2026 list](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt). **This reduction is conditional.** It explains how to perform a complete shift without counting out the underlying Turing machine steps. It also identifies the exact inequalities needed by two local operations. The proof does not settle whether the blank run eventually halts.

## 1. Letters and return rules

Use the nearest cell first on both half-tapes. Unwritten cells are zero. Write J(w) for D scanning the first symbol of w, with just one adjacent 1 on the left. All cells farther left are zero. The blank machine reaches J(11111) in nine steps.

Let f(w) describe a positive finite computation from D on w to the adjacent cell on the left, preserving the whole left tape. The return time works for every choice of left tape. Write E(v) for a return in E with right word v and A(v) for a return in A with right word 00v. From J(w) an E(v) return leads to J(11v) in three more steps. An A(v) return leads to J(11111v) in ten more steps. No finite path ending in a nonhalting state can have encountered the absorbing halt.

Put X = 1111, Y = 0001, Z = 0000 and S_k = Y X^(k+1) for k ≥ 0. Two operations P and Q act on answers. The following identities stand for actual positive returns when the indicated calls exist.

    f(0w) = E(1w)                 f(11w) = P f(w)
    P E(v) = A(v)                 P A(v) = Q f(v)
    Q E(v) = E(Xv)                Q A(v) = A(Zv)

If f(w) = E(v), then f(100w) = A(1v). If f(w) = A(v), then f(100w) = E(1Xv). All these rules are proved directly from the table in [Safe144.lean](Safe144.lean).

## 2. The ordinary counter

Set B(w) = f(111w) and C(v) = A(0v). A carry g(w) = v means B(w) = C(v). An ordinary suffix is a finite sequence of Z, Y and S_k blocks followed by blank or by a single 1 called a tag. Here the tag may stand alone or follow any block. This slightly enlarges the language used in the single-shift theorem.

    g(Zw) = Yw                         g(Yw) = Z g(w)
    g(S_k w) = S_k g^(2^k)(w)          g(t) = Yt for either end t
    f(1 X^(k+1) w) = E(1 X^(k+1) g^(2^k)(w))

The last formula follows by induction. Each extra X calls the preceding row twice. The value of either end is zero. For the other words use

    V(Zw) = 2V(w)
    V(Yw) = 2V(w) + 1
    V(S_k w) = floor(V(w)/2^k).

Then g is total on ordinary suffixes and V(gw) = V(w)+1. The proof inducts on separator depth, then on the digits at a fixed depth. In the separator case the 2^k calls increase the inner value by exactly 2^k, so rounding down still gives an increase of one. See `batchRow`, `batchSep` and `plusValue` in [Counter144.lean](Counter144.lean).

## 3. Two integer tests for a stack of operations

Write a stack K as a string of P and Q, outermost first. For example KP means that P is applied before K. Lean stores the list in reverse order. Define two capacities a and e starting at (0,0) for the empty string.

    KP has (2e+1, a)
    KQ has (floor(a/2), 2e).

A transformation D_E takes K to L such that K E(w) can be computed as L f(w) for every w. More precisely, a proof of the latter computation supplies a proof of the former. D_J takes K to L with the corresponding property for K C(w) and L B(w). These transformations use only the following rewrites. The symbols E and J in their subscripts distinguish the two operations.

    D_E(KPP) = KQ
    D_E(KQ)  = D_E(K) PP
    D_E(KQP) = D_J(K) QP
    D_J(KP)  = D_E(K) P
    D_J(KQ)  = D_J(D_J(K)) Q

For instance Q C(w) = C(Zw), B(Zw) = C(Yw) and B(Yw) = Q B(w). These explain the two calls in the last line. For the third line, Q P E(w) = A(Zw) = C(000w) and B(000w) = Q P f(w).

D_E exists exactly when **e ≥ 1** and decreases e by one. D_J exists exactly when **a ≥ 2** and decreases a by two. These tests concern the specified decrements. Failure of a test says nothing by itself about the underlying machine halting. The weight #P + 2#Q is preserved, where # counts occurrences. Induction on this weight works even for the last rule since the first inner operation preserves its smaller weight.

There is also a useful estimate for the other capacity. Define signed heights A, E starting at zero, updated by KP to (E+1,A) and KQ to (A−1,E+1). D_E preserves E. If 2^j divides e, it changes A by at least 2j−2. D_J preserves A. If 2^j divides floor(a/2), it changes E by at least 2j−2. The two recursive calls for D_J(KQ) use consecutive integers, one of which has the extra factor of two. [Stack144.lean](Stack144.lean) proves these estimates together with the raw computation and both integer tests in `decAvailable`, `decE_iff` and `decJ_iff`.

## 4. Passing the displaced bit

A checkpoint J(1^(4h+2) T) with h ≥ 1 requires the computation

    K B(bT),       K = P^(2h−1),       b = 1.

Write B_c = 000c for either bit c. The following moves preserve the computation in the sense that the new one suffices to prove the old one.

| Input at bT | New stack | New displaced bit | Remaining suffix |
|---|---|---|---|
| b B_c U, with b and c not both 1 | D_J(K) Q | b OR c | U |
| b S_k U | D_J(K) Q P^(2k+2) | 1 | g^(b·2^k)(U) |
| 1 Y B_c U | D_E(K) P^4 | c | U |
| 1 X^n U | K P^(2n) | 1 | U |

In the third row the local answer is E(X X 111 c U). Applying the E decrement exposes f(X X 111 c U), which gives four P operations. If the second digit begins a separator, the fourth row moves its remaining X letters into the stack. In the first two rows the answer is a C word beginning with Y inside C, so the J decrement exposes B(Y...) and hence Q.

At the end of the sweep the remaining local answers are

    B(0 blank) = C(Y)                  B(1 blank) = C(Y1)
    B(0 tag)   = E(1 X^2 Y)            B(1 tag)   = E(1 X Y)
    B(1 Y tag) = E(1 X^2 tag).

The last line handles a high digit with no complete second digit before the tag. At a blank end the implicit second digit can be Z.

## 5. Returning to a new checkpoint

For any ordinary T and n ≥ 1 the answers C(T), E(1 X^n T) and A(1 X^n T) are closed under P and Q. In particular, P applied to any of the three always yields one of the latter two. An A row gives J(1^(4(n+1)+2) T) directly. An E row gives J(1^(4n+3) T) and then J(1^(4(n+1)+2) g^(2^(n−1))(T)).

Consequently **a complete sweep whose outermost remaining frame is P returns to an ordinary checkpoint with h ≥ 2 in one or two epochs**. [Sweep144.lean](Sweep144.lean) proves the reduction by induction on the moves, with theorems `sweepProbe`, `sweepRet` and `sweepRenew`. One sufficient condition for nonhalting would be indefinite recurrence of successful sweeps with this outer frame. I have no proof of that recurrence. The frame condition can also be relaxed when the final answer happens to be an E row.

## 6. Checks and limitations

Run the following commands from this directory with Lean 4.19.0 and Python 3.9 or later.

```sh
sh check144.sh
python3 test144.py
python3 accelerate144.py 17
```

[accelerate144.py](accelerate144.py) groups repeated moves and represents the stack by runs. For example, j consecutive ordinary moves apply D_J a total of 2^j−1 times to the original stack and append j copies of Q. The implementation uses binary subtraction on PP and Q tokens to perform these decrements in groups. It also combines operations while returning from the stack. These optimizations are separate from the Lean proof.

[test144.py](test144.py) checks the complete tape from blank at epoch 8 after 1,828,818 transitions, with head −22 and 92 ones. Its right word has length 147, h = 5 and V = 6. The tests compare grouped decrements with the individual stack rewrites, compare grouped returns with literal P and Q, and check 155 small synthetic successors against the raw table. Another 205 inputs in that grid are outside the sufficient conditions. Running 17 compressed shifts reaches epoch 36 with length 2,028,942. This finite computation gives no classification of line 144.
