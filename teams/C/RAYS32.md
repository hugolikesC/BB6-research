# Line 32 and translated orbits

This note reduces a class of nonhalting certificates to a finite question about translated orbits. [PACKING.md](PACKING.md) now excludes every such orbit. The blank-tape classification remains open. Write C(m,k,b) as in [the report](RESULT.md), k=0 or 1, and put S=m+b+2k, X=2b+k. The interior maps, with Δ(r)=2+2[r=1]−r, are

    R    X' = 4X+4,             S'= S+3
    L    X' = (4X−2S+2r)/3−3, S'= S+Δ(r),     r = (S−2X) mod 3 = m mod 3.

These formulas hold for m≥3 when 3b−m≤0 or 3b−m≥4 respectively. The small exceptions are handled below.

**Theorem.** For an infinite grouped orbit on 32 the following are equivalent.

1. A safe set defined by a finite Boolean combination of polynomial sign tests and fixed congruences contains a bounded-gap subsequence.
2. The ratios X/(2S) have a finite limit set.
3. After a finite prefix the orbit is exactly a finite list of translated arithmetic rays traversed cyclically. More precisely, for some T>0 each of T phases keeps its k and adds the same phase-specific vector to (m,b) every T returns.
4. A semilinear safe set contains the whole orbit.

Here only (1)→(2) uses density of halters. The precise integer dynamics for the obstruction (2)→(3) gives a finite test of each potential limiting cycle.

## Halters in cones

For either initial k, every open interval strictly inside (0,1) contains the limiting ratio of a ray of eventually halting points in every prescribed residue class of m,b modulo any positive M. The analogous proof for 447 is in [OBSTRUCTION.md](OBSTRUCTION.md). The proof for 32 must preserve residues for division by three.

In ratio coordinates the homogeneous maps are z↦4z and z↦(4z−1)/3 on opposite sides of 1/4. Their two inverse branches map [0,1] onto the two partition intervals and both contract by at most 3/4. Choose a word whose whole closed inverse interval lies strictly inside the desired interval. Evaluate the unguarded formulas at the prescribed pair, taking actual remainders, setting k to 0 after R and 1 after L. If this prefix contains h letters L, all remainders are preserved by perturbing both input coordinates S,X by multiples of 2M·3^h. At each division one can lose at most one factor of three. At input, a shift by multiples of 2M in S,X preserves the k value and the required m,b residue class.

Append t copies of R, to arrange the pre-gate S−2X−1=0 modulo 2M. That this is always possible is proved below. Multiply the final affine expression S−2X−1 by 3^h. The coefficient of S is odd and the coefficient of X is −2·4^w, where w is the whole word length. Indeed the frozen X numerator is 4^w X−2jS for integer j. Thus the two coefficients are coprime and the numerator is already zero modulo 2M·3^h. Bézout lifts to an exact integer solution preserving all requested residues, including all remainders. Add large multiples of 2M·3^h times a positive primitive homogeneous solution in (X,S) coordinates. Its ratios along the word are the strict inverse images of 1/4. This makes all the guards and positivity conditions valid, including m≥3 at intermediate inputs. At the end m=3b+1, so the following return reaches the actual gate (2,0,b') with b'≥2. The scaled pairs are genuine halters.

**Modular step.** From fixed S,X write X_t for t applications of X↦4X+4 and D_t=S+3t−2X_t−1. For every M>0 every residue is attained by D_t modulo M arbitrarily late. Use strong induction on M.

* For M=3^s the increments D_(t+3^i)−D_t are congruent to −2·3^i modulo 3^(i+1). Indeed 4^(3^i)≡1+3^(i+1) mod 3^(i+2) by cubing from i=0, and the change in X is (3X_t+4)(4^(3^i)−1)/3. Thus starting arbitrarily late one can choose the desired digits in order by adding 0,1 or 2 multiples of 3^i.
* Otherwise M=3^s u with u>1 coprime to 3. The powers of 4 have an eventual period j<u modulo u. If a power reaches zero, period 1 suffices. Otherwise the sequence runs through at most u−1 nonzero classes. Thus X_t also eventually repeats with period j modulo u by the closed formula and invertibility of 3 there. Modulo 3^s it repeats with period 3^s by the preceding power congruence. Hence P=3^s j is an eventual period for X_t modulo M, and D advances by 3P. This increment is nonzero modulo M since u cannot divide 3j. First reach the desired class modulo gcd(3P,M) sufficiently late by induction, then add enough periods.

[Modular.lean](Modular.lean) proves the needed target congruence for all moduli in theorem right32. There the proof first lifts the power of three, then uses invertibility of three on the remaining factor and the earlier period argument. Any residue target can be absorbed into the initial S, and arbitrary signed inputs can be replaced by nonnegative representatives.

As on 447, any infinite sequence in a safe set of the form in (1), with S tending to infinity, can have only finitely many limiting ratios. Otherwise one could choose an interior limit avoiding the finitely many zeros of the leading homogeneous terms in that k slice. The signs and a recurring residue class would admit halting examples. A bounded number of forward steps sends any limit direction into finitely many directions, including both possible images at the cut. This proves (1)→(2) once escape of S is checked.

## The offset dynamics

First S tends to infinity on any infinite orbit. After at most two returns the domain parities of [INVERSE.md](INVERSE.md) hold. In fact, the only way to output k=0 with odd b is to apply the m=1,k=0 exceptional rule to an odd positive b. This gives m=0 and b≥3, and the next return enters the domain. Every k=1 output has even m. In this domain the only drop in S is −2 from C(2,1,b), b positive. The next return from C(0,1,b) compensates the loss and gives m=4 or 5, with a strictly positive gain on the very next step. Group these three steps. All other steps have nonnegative gain, and an infinite tail of zero gains would require regular L with r=2 forever. That strictly increases m for m≥3, impossible at bounded S. In all cases S increases by at most five per step. This also justifies ignoring the isolated all-zero input when taking limits.

Suppose the limit set is finite. Label each large term by its nearest limit point. Away from the cut, every step differs from the normalized homogeneous map by O(1/S), also at the small-m exceptions near 1. At the cut the only possible limiting images are 0 or 1, including the near-cut exceptional rows. A label 0 or 1, if present, must eventually repeat forever by separation and continuity there. Label 0 forever is impossible since X'=4X+4 would hold eventually. Near label 1, where b is large and 3b−m tends to infinity, the exceptional small m values either halt or reach k=1, m≥3 in boundedly many steps. Then the repeated L rules give m'≥4m/3, impossible for linear S. Thus neither endpoint nor the cut belongs to the limit set. The labels eventually follow a periodic orbit of least period h, with an unambiguous R,L word. Both letters occur.

A cycle of these maps has common odd reduced denominator q coprime to 3. Indeed each phase is fixed by an affine map of slope 4^h/3^l where l>0 counts L. Its rational denominator divides 4^h−3^l. The reduced denominator therefore never increases across either branch, since L cannot introduce a factor of three on a periodic orbit. All denominators agree. Write the phases as p_i/q. At every L input p_i≡q mod 3, and R preserves the numerator mod 3. Therefore p_i≡q mod 3 at **all** phases.

Let E_i=qX_i−2p_i S_i. At R it satisfies

    E' = 4E + 4q − 6p'

and at L it satisfies

    E' = (4E+2qr)/3 − 3q − 2p' Δ(r).

Because E≡q(X+S)≡qr mod 3, the phase and the integer E alone determine the next E. Its absolute value is bounded by 27q. Otherwise from the first larger value onward its excess over 27q would grow at least by 4/3 per step by the displayed formulas and the bound 9q on the additive terms, impossible for O(S). The resulting finite deterministic system eventually repeats, proving (2)→(3). Indeed the length gain G over a period is fixed, positive and divisible by q, since E and p agree upon return. The k label repeats by the preceding branch. Thus b increases by pG/q and m by (q−p)G/q at that phase.

The ray union and the finite prefix in (3) are semilinear and safe, proving (4). For (4)→(1) one can either use Presburger elimination or directly use (4)→(2) as in the last paragraph of the 447 proof. Condition (3) also gives (1) directly, since an arithmetic ray has a linear equation, coordinate bounds and fixed congruences.

The next two sections test small periods exhaustively and give an intermediate finite bound used in the [full exclusion](PACKING.md).

## Exhaustion of short normalized periods

[rays32.cpp](rays32.cpp) tests every mixed primitive binary word up to rotation. A pure word has only endpoint periodic directions. For a length h word form j,w by starting at 0,1 and updating (4j,w) on R or (4j+w,3w) on L. The fixed direction in lowest terms is j/(4^h−w). The least numerical cyclic rotation of the word read low bit first with L=1 ends in R. Thus p at the chosen start is a multiple of four, X is even with b even, and E is a multiple of four.

There is no need to loop over every S residue for each word. At a fixed phase S increases by between 3 and 3h per period and is unbounded. Choose an occurrence just after reaching or passing a multiple of q at this phase. Then u=S mod q satisfies 0≤u<min(q,3h) and E=qt−2p u for an integer t divisible by four. This proves the completeness of the short enumeration in System.test. The code also narrows the search interval for E by pulling [−27q,27q] back through one copy of the word. For L, 4E−3E' is one of 9q+12p', 7q+18p', 5q. All interval endpoints are rounded outward. For R there is no choice. Each retained candidate then iterates the exact deterministic offset map to interval escape or cycle detection by a doubling checkpoint. The run also compares this enumeration with direct search of every integer E in the full bound through period 5.

For h≤24 all computations fit signed 64-bit integers. In particular q≤4^24, each E at the start of an evaluated step has |E|≤27q, and the products with u are smaller than 144q. The offset remainder uses (E mod 3)(q mod 3) mod 3. The upper bound concerns the normalized direction period, allowing arbitrarily many such periods before the translated counters return to their affine phase.

## Finite bound for every translated family

**Theorem.** If there is any translated nonhalting family of the above kind, its least normalized period h satisfies h < 10^73. More structurally the common direction denominator satisfies q≤3·4^300. The bound on n will let us split the remaining proof into finite checks. The argument uses both the 2-adic constraints on directions and the integer offsets. It makes no frequency assumption.

Take the eventual minimal cycle of the pair (phase,E), of length hK. At each phase exactly K distinct offsets occur. The length gain over hK steps is positive, divisible by q and at most 3hK. Therefore

    q ≤ 3 h K.                                                   (1)

Let n be least with q≤3·4^n. Since q is odd, greater than one and prime to three, n≥1. For each phase consider the previous n letters in the normalized cycle, possibly wrapping around more than once. The ending numerator p satisfies

    3^l p = 4^n p_start − j q

where l is the number of L letters and j depends only on the word. Thus the word specifies p modulo 4^n. Also p≡q mod 3. Since 0<p<q≤3·4^n, there can be at most one such p per word. Distinct phases of the least direction cycle have distinct p. If k denotes the **minimum** number of L letters over these windows (not the tape counter), this proves

    h ≤ sum_{i=k}^n binom(n,i).                                  (2)

Let W be the largest spread max(E)−min(E) at any one phase. By the inverse affine offset formulas a spread at an R input is at most W/4. At an L input it is at most (3W+20q)/4, since the additive terms in 4E−3E' range between 5q and 25q. Hence W≤20q.

Now fix a window attaining k. Its initial E is fixed modulo 4 because the preceding branch is fixed. In detail, after R one has p'≡0 mod 4 and E'≡0 mod 4, and after L one has p'≡q mod 4 and E'≡q mod 4, as seen by substituting r=0,1,2. For each subsequent letter of the window the modulus can be multiplied by four if the remainder r on L is specified. This follows from the coefficient 4 on E in the formulas and invertibility of 3 modulo powers of four. There are at most 3^k possible residues mod 4^(n+1) at the end.

When k>0 this last count can be multiplied by 2/3. Suppose the first L occurs after d initial R letters. The entering p is divisible by 4^d, and the entering E has a single residue modulo 4^(d+1). Changing r from 0 to 2 changes the additive part of 3E' by 4q+12p'=16p, divisible by 4^(d+2). Thus these two choices have the same next residue and count only once. Later fixed remainder choices preserve this saving. This comparison concerns residues only, so it need not be possible to choose both remainders at the same integer offset.

Each ending residue supplies at most 1+20q/4^(n+1) distinct E in the phase's interval. As q>3·4^(n−1) this gives

    K ≤ c 3^k (1 + 5q/4^n) < c 3^k (19/3) q/4^n,               (3)

where c=1 for k=0 and c=2/3 otherwise. Combining (1)–(3) shows that k=0 requires 2^n<19, while k≥1 requires

    38 A(n,k) > 3·4^n,     A(n,k)=3^k sum_{i=k}^n binom(n,i).    (4)

By Pascal's identity A(n+1,k)=A(n,k)+3A(n,k−1) for k>0, taking absent upper entries to be zero, and A(n,0)=2^n. Therefore the maximum of A(n,k)/4^n is nonincreasing. The exact integer calculation in [bound.py](bound.py) gives 38 max_k A(301,k) < 3·4^301. This proves n≤300. Checking (2) for the surviving (n,k) in this same small array gives h<10^73.

Conversely a cycle of the displayed phase and offset system lifts to an actual translated family. Indeed solve qX−2pS=E by Bézout and add multiples of (2p,q) in (X,S). The parities just proved give k=X mod 2 and the required regular input parity. With b=(X−k)/2 and m=S−b−2k the residue r is as in the formulas. All cycle directions are interior to their strict branches. Thus large enough lifts realize the entire period. Its positive length gain is a multiple of q by the integral return, so each succeeding traversal starts farther along the same ray. This proves finite decidability of *existence of any such family*, not of whether this particular start enters one.

**Checked finite range.** [rays24.txt](rays24.txt) gives zero cycles through h=24, over 1,465,018 primitive mixed words up to rotation and 93,451,391 offset trials. The bounded enumeration uses signed integers only in the tested range, and the general bound uses Python arbitrary-precision integers. [The weighted sum in PACKING.md](PACKING.md) handles the entire remaining interval 25≤h<10^73.
