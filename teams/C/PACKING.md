# Excluding all translated orbits on line 32

**Theorem.** For the grouped line 32 map on C(m,k,b), with k equal to 0 or 1, no infinite orbit eventually runs along a cyclic list of translated arithmetic rays. Consequently every infinite orbit has infinitely many limiting directions. No safe set defined by a finite Boolean combination of polynomial sign tests and fixed polynomial congruences can contain even a bounded-gap subsequence of an infinite orbit. This includes semilinear safety certificates.

The second and third conclusions use the reduction and density argument in [RAYS32.md](RAYS32.md). The proof below is a computer-assisted mathematical proof. Its ingredients are a finite calculation of rational directions, a count of integer residues and a sum over cyclically permuted words. The checked Lean reduction to the grouped map is described in [RESULT.md](RESULT.md). The final numerical exclusion is outside Lean. [Packing.lean](Packing.lean) checks the abstract inequality of Section 6 for any permutation and any integer potential, the unique-numerator congruence, the L spread and output residue, and the arithmetic behind the first two collisions. The application of these lemmas to the complete window argument is given on paper.

**Scope.** This rules out a class of proposed nonhalting proofs. Both a finite halt and an infinite orbit with infinitely many limiting directions remain possible at the blank-tape start.

## 1. Necessary data from a translated family

Use S=m+b+2k, X=2b+k. Suppose a translated family exists. The conclusions of [the offset argument](RAYS32.md#the-offset-dynamics) give a periodic orbit of least period h of the normalized map. Its phases are distinct reduced fractions z=p/q in (0,1). The common denominator q is odd and prime to 3. On R one has 4p<q, on L one has 4p>q. Both letters occur. Every p is congruent to q modulo 3. The pair consisting of the phase and the integer E=qX−2pS is eventually cyclic. Choose its least cycle. Write its length as hK. At each phase there are exactly K distinct offsets. Their images under any fixed number of steps remain distinct, because motion on a cycle is bijective.

Here are the relations used throughout. A prime denotes the next phase or value. For L let r be the residue of m modulo 3 in {0,1,2}. The gain is the change in S.

    R    p' = 4p            E' = 4E + 4q − 6p'                    gain 3
    L    p' = (4p−q)/3      3E' = 4E + (2r−9)q − 6p' Δ(r)        gain Δ(r)

    Δ(0)=2, Δ(1)=3, Δ(2)=0.

The gain G over hK steps is positive. Equality of p and E after these steps gives q dividing 2pG, hence q dividing G. In particular

    q ≤ G ≤ 3hK.                                                (1)

Let n be least with q≤3·4^n. Then 3·4^(n−1)<q≤3·4^n. Every length-n window in the cyclic direction word occurs at just one of its h phases. Indeed the ending numerator p is determined modulo 4^n by the word, since 3^j p = 4^n p_start − a q with j the number of L letters and a fixed integer a. Its residue modulo 3 is q. This determines p uniquely in (0,q), hence the phase. It follows that a run of L has length at most n. Otherwise the word L^n occurs at consecutive phases, impossible in a mixed cycle.

The [preliminary period bound](RAYS32.md#finite-bound-for-every-translated-family) gives n≤300. The [short-period calculation](RAYS32.md#exhaustion-of-short-normalized-periods) excludes h≤24. In what follows it suffices to treat h>24.

## 2. Small denominators

For n≤8 one has q≤196608. The minimum numerator p in the direction cycle is an R input, since L decreases a positive interior numerator. Its preceding letter is L, since R increases the numerator. Therefore p≡q modulo 4 and 4p<q. Together with p≡q modulo 3 this gives p≡q modulo 12.

[small32.cpp](small32.cpp) tries every such p for every odd q in this range prime to 3, even allowing unreduced fractions. Starting at the minimum it tests the unique forward direction path up to return, a smaller numerator or a violation of the necessary congruence. A cycle has at most q−1 distinct positive numerators. All products are at most 4·196608. For q≤1000 the program separately tests every starting numerator without those filters, checking integrality on L as it goes.

The 134,217,728 candidates gave 9,394 cycles counting unreduced representations, including 104 in lowest terms. The longest normalized period was 16. Thus no h>24 is missed here.

## 3. Bounding the number of representatives of a residue

At a phase let W be the difference between the largest and smallest E divided by q. On R the inverse equations give W = W'/4. On L the three possibilities for (4E−3E')/q are 9+12z', 7+18z', 5. Thus the following operations carry upper bounds for z',W' back by one letter.

    R    (z',W') ↦ (z'/4, W'/4)
    L    (z',W') ↦ ((1+3z')/4, (3W'+max(4+12z',2+18z'))/4).

These expressions increase weakly in their arguments. The largest W is at most 20 by applying the inequality at a phase attaining it. Immediately before R the bounds are therefore (1/4,5). Write (z_j,U_j) for the result of applying the displayed L operation j times to (1/4,5). It increases coordinatewise, as seen at the first step and then by monotonicity. When the next R is preceded by j initial L letters, these are upper bounds at the starting phase. In particular (z_n,U_n) always works.

For a binary window w of length n starting at a phase, let V(w) be any valid upper bound for W there. We compute it from a prefix of length r, where r=n for n≤11 or r=7 for 12≤n≤51. At the end of the prefix use (z_n,U_n), improved to (z_(n−r),U_(n−r)) if the entire prefix is L. Pull these bounds back over the known letters in reverse order. The W component gives V(w).

In a denominator interval lo < q ≤ hi, a single residue class of E modulo 4^(n+1) at this phase can consequently contain at most

    d(w) = 1 + floor(hi · V(w) / 4^(n+1))                      (2)

distinct offsets. Both lo and hi are integers. The bound uses the spread, so there is no assumption on the absolute location of the interval of offsets.

## 4. Counting residues with their possible gains

At every phase E has a single residue mod 4. In fact p',E' are both 0 mod 4 after R and both q mod 4 after L. The latter assertion follows by substituting the three possible values of r in the equations of Section 1. Fix the binary word w at a starting phase. Specifying r at each L gives one residue of E at the end modulo 4^(n+1), since each subsequent step increases the known power of four by one factor of four and 3 is invertible.

Different choices of the remainders can give the same residue. The penalty of a step is 3 minus its gain, so an R has penalty 0 and the three L penalties are 1, 0, 3 for r=0,1,2. If two choices give the same residue we may keep a single class with the better penalty. Each resulting class is allowed the full multiplicity from (2) at the **ending** phase.

**First L.** Let the additive term in 3E' be A_r. Then

    A_0 − A_2 = −16p,       A_1 − A_2 = 4q − 24p.

If the first L comes after s initial R letters, p there is a multiple of 4^s. The choices 0 and 2 give the same residue modulo 4^(s+2) after this L. The coincidence persists for all subsequent fixed remainders. Keep the option with penalty 1. This leaves the two penalties 0,1.

**Second L when the word starts with L.** Suppose the prefix is L R^t L. Use p at the first letter. At the second L the numerator is 4^t(4p−q)/3. Write E_ij for the ending offset of the prefix when the remainders on the L letters are i,j. Compare these formulas at a common starting offset, working modulo powers of 4 with odd denominators. Substituting the two differences above gives

    9(E_12−E_20) = −32 · 4^t p
    9(E_10−E_22) =  32 · 4^t (q−5p).

If p is even the first difference vanishes modulo 4^(t+3). If p is odd the second vanishes modulo this same power, since q is odd. The first-letter coincidence also identifies 20 with 00, and 22 with 02. Thus among the six surviving choices after the first reduction there is at least one further collision. For p even we may discard 12 in favor of 00. For p odd we may discard 02 in favor of 10. The remaining penalties in increasing order are respectively (0,1,1,2,4) and (0,1,1,2,3). We use the more favorable list (0,1,1,2,3) as a lower bound on penalties in both cases. The extra saving requires that the word start with L.

Consequently for a window w with j letters L the following polynomial supplies an optimistic list of residues with their penalties. The coefficient of x^a is the number allowed penalty a.

    j=0                        1
    j≥2 and w starts with L    (1+2x+x²+x³) (1+x+x³)^(j−2)
    all other j≥1              (1+x) (1+x+x³)^(j−1).

Each choice for a later L is treated separately, even if it causes more collisions. Write M(w) for the sum of the coefficients. The count for any fixed binary word is valid simultaneously for its K starting offsets. They have the same initial residue mod 4, and the same direction numerators throughout.

## 5. A short calculation for n from 52 through 300

Write A(n,k) for the number of binary words of length n containing at least k letters L, counting all words if k≤0. Let k be the minimum L count among the actual windows. Then h≤A(n,k). Put m=1 if k=0 and m=2·3^(k−1) otherwise. This upper bound on M for the minimum-weight windows uses just the first L collision.

Among phases **ending** such windows choose one with the fewest initial L letters before its next R. Let j be this minimum capped at 20. The windows starting at these ending phases all start with at least j letters L. Hence their number is at most A(n−j,k−j). The remaining windows, of weight at least k+1, number at most A(n,k+1). This proves

    h ≤ H = min(A(n,k), A(n,k+1)+A(n−j,k−j)).

Use U=U_j if j<20, or U=20 if j=20. At the chosen phase, K≤m(1+qU/4^(n+1)) by the residue count. Combining with (1) and q>3·4^(n−1) requires

    4^n < 3 H m (4/3 + U/4).                                    (3)

Both programs check the reverse weak inequality for all 52≤n≤300, 0≤k≤n and 0≤j≤20. One uses binomial sums and rational numbers. The other uses Pascal addition and scaled integers.

## 6. A finite weighted sum for 9≤n≤51

Let T denote the h distinct binary windows on the cycle. Advancing by n letters permutes T. Write this permutation as σ. No transitivity assumption is needed. In particular d(σw) bounds the number of offsets per residue at the phase reached after traversing w. By Sections 3 and 4 and bijectivity on the offset cycle,

    K ≤ M(w) d(σw)     for every w in T.

Let D be the maximum d over **all** binary n-windows. Round K up to the first threshold N≥K in the finite set of M(w)d for all binary n-windows and 1≤d≤D. Such a threshold exists, and N≤M(w)d(σw) still holds for every actual window.

For a feasible pair (w,d) with M(w)d≥N define two possible scores.

* The unit score is 1.
* The gain score is the sum of the N largest values 3n−a obtained from the penalty polynomial of w with each slot repeated d times.

For d=d(σw), the gain score bounds from above the total gain of all K traversals starting at this phase. A residue permits at most d distinct ending offsets. Each class has been credited with a gain at least as favorable as the actual gain, and adding slots up to N cannot lower the total because gains are nonnegative. Summing over all h phases counts each individual step of the hK cycle n times, including cyclic wraparound. Thus the total of the actual-pair gain scores is at least nG≥nq. For unit scores the corresponding sum is h.

Given either score F and **any** integer potential P(1),…,P(D), compute

    B = sum over all binary windows w of
        max(0, P(d(w)) + max over feasible d of (F(w,d)−P(d))).

Use zero contribution if there is no feasible d. For every actual w the contribution dominates F(w,d(σw))+P(d(w))−P(d(σw)). The potential differences cancel exactly upon summing over T. Windows outside T contribute nonnegative amounts. Therefore

    unit scores     h ≤ B
    gain scores     nq ≤ B.

For each interval and threshold the checker verifies at least one of these contradictions.

    Unit bound     B≤24  or  3NB≤lo     contradicts h>24 or (1).
    Gain bound     B≤n·lo               contradicts q>lo.

Only the resulting integer inequalities matter. The search for potentials can be replaced without changing the proof. The sum is small to evaluate by grouping words according to their number of L letters, first letter and d. For a fixed length-r prefix with s letters L there are exactly binom(n−r,j−s) completions of weight j, interpreted as zero outside the valid range. No actual direction need be estimated by floating point.

## 7. Reproduction and numerical boundary

From this directory, run the following commands. The Python scripts require assertions enabled.

```sh
sh build.sh
python3 -B bound.py
.build/rays32 24 | cmp - rays24.txt
.build/small32
python3 -B pack32.py
python3 -B audit32.py
```

[pack32.py](pack32.py) constructs the interval partition and the potentials in `.build/pack32.json`. Missing entries use the zero potential with unit scores. [audit32.py](audit32.py) reads only this generated file. It checks the union of intervals for each n without gaps, derives the spread bounds using integers, reconstructs the penalty counts by multinomial coefficients and evaluates the inequalities for **every** threshold. It does not import the generator. The run checked 214 denominator intervals, 62,615 thresholds and 13,710 explicitly stored potentials. The output and scope of the tests are recorded in [CHECKS.md](CHECKS.md).

Together with the preliminary n≤300 bound, the ranges n≤8, 9≤n≤51 and 52≤n≤300 exhaust all possible denominators for h>24. This proves the theorem using the separate h≤24 test. No choice of a large untested period is left in the translated-family question. The existence of a true blank-tape gate remains open.
