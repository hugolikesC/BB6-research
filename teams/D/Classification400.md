# Nonhalting proof for line 400

[Assignment D](RESULT.md)

Machine `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`. Lean 4.19.0 has checked the raw-table results in [Safe400.lean](Safe400.lean) and the full proof through `D400.nonhalting` in [Potential400.lean](Potential400.lean). The axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.

## 1. Local return calculus

Use finite right words padded with zeros forever. Both half-tapes are read from the cut outward. Write a = 01, d = 0111, e = 1111, Z = aa, S_k = a^(2k+2) d, k ≥ 0. A normal word is a string of d, e and S_k letters, followed by Z^l with l ≥ 1. A pair word starts with S_k or is Z^l with l ≥ 2.

For f(W) start in A scanning the first bit of W. The exit is on the immediately adjacent left cell with the left tape preserved. Write C(U), A(U), D(U) for the possible exits with right tape U, 1U, 11U respectively. Outside a local computation use these names for the same configurations with an all-blank left half. The return time is positive and uniform in the left tape. In particular the exit is unique. If claimed times differ by j > 0, choose j ones on the left and blanks beyond them. All j steps after the earlier exit move left on those ones. This leaves a blank left half whereas the later exit would have to preserve the j ones. The halt state is absorbing, so any finite path to a nonhalt state has no halting step.

One left 1 acts by L, with L C(U) = A(U), L A(U) = C(aU), L D(U) = D(1U). Direct transitions give

    f(1U)   = C(0U)
    f(000U) = D(1U)
    f(001U) = A(aU)
    f(aU)   = G f(U)

where G C(U) = D(U), G A(U) = L f(aU), G D(U) = L^4 f(U). Identities here and below assert a computation when the calls on the right exist. Define g(W) = V by f(aW) = D(V). Define τ(W) = V by f(a0W) = D(1V). Thus g(0W) = 1τ(W) whenever τ(W) exists. In particular

    g(1U)  = 0U                 g(Z)   = eZ
    g(eU)  = dU                 g(dU)  = e g(U)
    τ(aU)  = g(aU)              τ(111U) = 111 g(U).

Applying two G operations at a time proves, by induction on k,

    f(a^(2k+2) 0W) = C(a^(2k+2) 0 τ^(2^k)(W)).

For k = 0 this follows from f(a0W) = D(1V). For the inductive step use G² C(T) = L^4 f(T), applying the previous computation twice. Taking W = 111U yields

    f(S_k U) = C(S_k g^(2^k)(U))
    g(S_k U) = S_k g^(2^k)(U).

Induction gives g^(2^k)(e^k Z) = e^(k+1) Z and

    f(Z^(k+2)) = C(S_k e^k Z)
    g(Z^(k+2)) = S_k e^k Z.

Thus g is total on normal words by induction on the number of separators, counting a long terminal as an additional separator. The displayed identities are proved in `Safe400.lean`, including the basic doubling lemma `boost`.

## 2. An exact integer value

Assign a value A to normal words. A in formulas for word values is distinct from the machine state A.

    A(Z)        = 1
    A(Z^l)      = 0                      for l ≥ 2
    A(dW)       = 2 A(W) + 1
    A(eW)       = 2 A(W)
    A(S_k W)    = floor(A(W) / 2^k).

Then **A(gW) = A(W) + 1**, including long terminals and every separator. This follows by the same depth induction used for totality. For a long end the first carry gives S_k e^k Z of value 1. Prefixing aa to any normal word which starts with a replaces its value by its floor half and gives a pair word. On every pair word P, f(P) = C(gP) and gP starts with a separator.

We will prove recurrence for ordinary checkpoints

    C(a^(2h) d W),   h ≥ 1,   b = 2^(h−1),   b−1 ≤ A(W) < 3b.       (I)

When A(W) = 0 we additionally require W to be P, eP or eeP for a pair word P. The seed verified by `blankSeed` has h = 4, W = S_1 d^4 Z, b = 8, A(W) = 15.

## 3. The first shift and the separator scan

From C(a^n d W), the initial scan reaches A(a^(n+2) 0 W). An outer A(V) calls f(aV). An outer D(V) calls L³ f(V). Write H = floor(n/2)+2 for even n and H = floor(n/2)+1 for odd n. Applying the doubling lemma gives

    C(a^n d W) → C(a^(2 floor(n/2)+4) 0 τ^(2^H)(W)).
    C(a^n 0 S_k U) → C(a^(n+2k+5) 0 τ^(2^(k+1))(U)).

For even n the three counts are 2^(H−2), 2^(H−2) and 2^(H−1). These are the raw-table statements `eraWalk` and `blockWalk`.

In the second formula each leading S_k is removed. The first τ on a long terminal converts it to S_k e^k Z. A leading separator survives each τ, with its suffix advanced by 2^k ordinary carries. So the scan ends after finitely many separators. To track this precisely suppose the current place to be scanned is T and p shifted carries are pending. Write F = A(T)+p, m for the resulting power of a at the left and B = 2^ceil(m/2). Initially

    m = 2h+4,    p = B = 8b,    9b−1 ≤ F < 11b.

If T is S_k U or Z^(k+2), after the p shifted carries it is S_k V with A(V) = 2^k F + r, 0 ≤ r < 2^k. Remove this S_k by the second formula. Now p' = 2^(k+1), m' = m+2k+5 and

    F' = 2^k (F+2)+r,       B' ≥ 2^(k+2) B.

The fresh input V has positive value. In particular F' ≥ 8, 2F' ≤ B' since F < 11B/8 and B ≥ 8. These inequalities persist with each further scan. If any separator was scanned we obtain the small case 2F ≤ B. Otherwise the original bounds apply and m is even.

Call M a positive marked word if it is any number of d,e digits followed by one extra bit s and a normal T with A(T) > 0. Set its value V by the same d,e rules, and

    V(1T) = 2A(T),     V(0T) = 2A(T)+1.

For these words g is total, preserves the class and adds 1 to V. In addition to the ordinary digit rules, use g(1T) = 0T, g(0aU) = 1g(aU) and g(0eU) = e0U. In the last case A(eU)>0 forces A(U)>0.

When T begins with an ordinary digit or is Z, the first shifted carry gives 111M and V(M) = A(T)+1, using

    τ(eU) = 111 0U,   τ(dU) = 111 1g(U),    τ(Z) = 111 1Z.

All subsequent τ steps are ordinary g steps inside 111. There is just one exception to check for positivity. When the initial A(T) is zero, (I) gives h = 1 and p = 8. If T is a pair the separator case already applies. If T = eP, after two steps the marked part is 1g(P), of value 2. For T = eeP, the first marked part is 0eP = d1P. Its next three ordinary carries give e0P, d0P and e1g(P), of value 4. Both paths extend to eight shifted carries in the positive class.

Thus a full ordinary checkpoint in (I) reaches C(a^m d M) with M positive marked, V(M) = F and

    B = 2^ceil(m/2) ≥ 8,     F ≥ 8,      8F < 11B,
    either 2F ≤ B, or m even and 9B ≤ 8(F+1).                    (II)

## 4. Index and size of a collision

For M, let j count the successful τ steps before the next f(a0...) returns C(P) with P a pair word. Such a failure of the shifted-carry rule is a realignment, called a collision here. It is a safe finite computation. Write p = A(P).

For every positive marked M of value F, there are such j,P and an integer q ≥ 0. Put r = 2^q. Then

    r ≤ j+1 < 2r,     r divides F+j+1,
    3r < 2F,          4 p r² ≤ F+j+1+3r,
    j = 0 implies F ≤ 4p+3.                                        (III)

Here is the simultaneous induction. For each M prove the claims for both M and gM. At a bit s immediately before a word T starting with a, j = 0, r = 1. If s = 0 the pair is aaT. If s = 1 the pair is g(aaT). Thus F = 2A(T)+1−s and p = floor(A(T)/2)+s, giving the stated estimates. For a bit before eU use 1eU = e1U and 0eU = d1U and proceed by induction on the initial e run. This proves the bit result for M. It gives the bit result for gM by the same rules used for totality on marked words.

For a high digit use the claims for M. For a low one use the claims for gM. In the two cases the parameters (F,j,r,p) of the subproblem change as follows.

    high    (2F,   2j+1, 2r, floor(p/2))
    low     (2F−1, 2j+2, 2r, floor(p/2))

Indeed a high digit takes one shifted step to 111 0M. Each successful τ on M now takes two g calls, on 0M and on the resulting 1-prefixed word. The final C output gains aa. A low digit first takes one τ step to e gM. These are `contactHigh` and `contactLow`. The other half of the induction uses g(eM) = dM and g(dM) = e gM.

The quantity F+j+1 doubles in both rows. The bound on 4 p r² follows by doubling its right side, using floor(p/2) ≤ p/2. For strictness in 3r < 2F, use the stronger bound 3r+2 ≤ 2F when r ≥ 2. In a low step the input is gM, of value at least 3 even if r = 1. This gives the stronger bound after the step. A high step simply doubles the strict bound.

## 5. Enough time for the collision

Put K = ceil(m/2), so B = 2^K. Combining 3r < 2F with (II) shows r < B. Hence r ≤ B/2 since both are powers of two, and j < B. We also need control on the leading ones of j. In fact

    8j ≤ 7B.                                                        (IV)

If r < B/2 then 2r ≤ B/2, which suffices. If r = B/2, (II) rules out the small case. By divisibility, F+j+1 is a multiple of B/2 strictly below 5B/2, since F < 11B/8 and j+1 < B. It is at most 2B. Now F+1 ≥ 9B/8 gives (IV).

For later use, if j > 0 then r ≥ 2, and

    3 p r² ≤ 2F.

For p = 0 this holds immediately. Otherwise 4 p r² ≤ F+j+1+3r < F+5r, and 5r ≤ (5/2) p r².

## 6. Reading the collision index

By `splitAtPower`, since j < 2^K, f(a^(2K+2) 0M) exits in D with a word obtained from P by reading the low K binary digits of j from least significant to most significant. Each 1 prefixes e. Each 0 sends a word U to aaT where f(U) = C(T). Call the latter operation L₀. Only words U = e^u P' with P' a pair occur. If u > 0 then L₀ replaces the first e by S_0. If u = 0, f(P') = C(gP'). In either case the new value is at most the ceiling of half the old value. A 1 doubles the old value. Thus after l operations the value is at most 2^l p.

For an even m the final C word applies one further L₀. For odd m it applies that L₀ and then g to the entire pair result. This follows directly from the two edge exits after the D result, as in `evenEarly` and `resetOdd`. We now bound the new checkpoint.

Suppose j > 0. Let l+1 be its bit length and t = K−l−1. The final nonzero bit prefixes e to a word U of value u ≤ 2^l p. Together with the extra L₀ there are t+1 zero operations remaining. The first makes S_0 U and the rest produce

    S_t g^(2^t−1)(U).

The odd case adds another 2^t carries on U. Thus h' = t+1, b' = 2^t and A(W') = u + b'−1 + (m mod 2)b'. Since 2^l ≤ r, section 5 gives

    3 · 2^l u ≤ 3 p r² ≤ 2F.

In the even case 2F < 3B, so u ≤ 2b'. For odd m the small case is forced and 2F ≤ B, so u ≤ b'. This proves b'−1 ≤ A(W') < 3b'. If the new value is zero then t = 0 and m is even. By (IV) the K-bit representation of j has at most three leading ones. The extra zero consumes the first of these. Thus W' is a pair or has just one or two leading e letters before a pair.

Finally suppose j = 0. Section 4 gives p ≥ 1 because F ≥ 8, so P cannot be a long end. Write P = S_k T. Then p = floor(A(T)/2^k) and 4p ≤ F+4. All K+1 operations are zero. This gives h' = k+K+2, b' = 2^k · 2B and

    A(W') = A(T) + (2B−1)2^k + (m mod 2)b'.

Since 2^k ≤ A(T) < (p+1)2^k and p ≤ B, the new value is at least b' and strictly below 3b'. This completes the induction.

## 7. Nonhalting

Every cycle has strictly positive finite raw duration. The blank seed and (I) therefore yield arbitrarily late nonhalting configurations. Since halting is absorbing, the machine never halts. [Audit400.lean](Audit400.lean) checks the convention separately. Its table of write, direction and destination triples renders to the line 400 identifier. Its tape is a function from the integers to bits. After each step, the head and tape determine a left or right view exactly matching the corresponding two-half-tape configuration. The proof covers both starting views and all instructions, including the absorbing halt. The theorem `Audit400.classification` combines the identifier equality with nonhalting at every finite time from the integer-indexed blank tape.

This argument is specific to line 400. It gives no value of BB(6) on its own.
