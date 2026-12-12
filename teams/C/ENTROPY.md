# How many different return sequences would an infinite orbit need?

**Theorem.** Consider any infinite grouped orbit of either map in [RESULT.md](RESULT.md). Label each step by its affine rule as specified below. For every length n≥1 the number of distinct n-letter words occurring infinitely often is at least

    2^(n/4) on line 447,       2^(n/2) on line 32.

On 447 the bound still holds for the binary choice between b<a and b≥a. The set of limit points of a/(a+b) on that orbit has Hausdorff dimension at least 1/4. On 32 the word bound counts the full labels, including remainders at division. We make no corresponding dimension claim for the real ratio alone on 32.

This is a necessary condition for an infinite run. It leaves the question of halting from blank open. The proof uses integer triangle areas and the obstructions to eventual translations in [OBSTRUCTION.md](OBSTRUCTION.md) and [PACKING.md](PACKING.md). Its status is a mathematical argument conditional on the subsidiary results cited there.

## 1. The finite labels

Use two integer coordinates (S,Y). A label specifies one affine map

    S' = S + g,    Y' = αY + βS + c.

All coefficients are fixed by the label. The determinant is α. Let λ be the absolute value of its numerator in lowest terms, the same for every label on a given line. The portion of the orbit before it enters the invariant parity domain of [INVERSE.md](INVERSE.md) may be discarded, as may any finite prefix.

**447.** Put S=a+b and Y=a. Use the input parity of b and one of the five labels R for b≥a+4, L for b<a, or E_δ for b=a+δ with δ=0,1,3. The gate cannot occur in an infinite run. R has (g,Y')=(1,2Y+5), L has (4−p,2S−2Y+3+2p) for p=b mod 2. The three exceptions use respectively (−1,2Y−1), (4,2Y+5) and (0,2Y+3). This extends the maps off their exceptional lines with determinant 2. Thus λ=2.

**32.** Put S=m+b+2k and Y=X=2b+k, with k the input label bit. Write r=m mod 3 and D=3b−m=2X−S. Use the following labels, recording r on each L or B letter.

| Label | Guard in order | g | X' |
|---|---|---:|---|
| R | b≤floor(m/3) | 3 | 4X+4 |
| U | m=1, k=0 | 1 | (4X−2S+2)/3+4 |
| V | m=2, k=1 | −2 | (4X−2S+4)/3+1 |
| B | b=floor(m/3)+1 | Δ(r)+2 | (4X−2S+2r)/3+2 |
| L | all remaining cases | Δ(r) | (4X−2S+2r)/3−3 |

Here Δ(0),Δ(1),Δ(2) are 2,3,0. The m=2,k=0,b=1 exception is outside the parity domain. The m=2,k=0,b≥2 gate is excluded. On U the formula equals X+4 and on V it equals X. On B one has D=3−r and the formula equals 4. The extensions on these thin sets were chosen to give the same slope as L. Thus λ=4 even on the steps that divide by three. In both systems the integer coordinates determine the full checkpoint and 0≤Y≤2S.

## 2. Lines forced by a repeated word

Take N consecutive starting positions of blocks of length n, numbered from 0 to N−1. Let S₀ be the initial size and U=S₀+5(N+n). Every relevant point, including the endpoints, lies in [0,U]×[0,2U]. No two points coincide at different times because the orbit is deterministic and S tends to infinity. Assume

    λ^(n−1) > 4 U².                                            (1)

Any three starting points carrying the same word of length n−1, even allowing position N, are collinear. Otherwise their difference determinant has absolute value at least 1 since it is a nonzero integer. Applying the same affine maps to all three multiplies this determinant by ±λ^(n−1)/d. Here d=1 on 447 and d is a power of three on 32. The endpoint determinant is also an integer. Since d is coprime to λ, a nonzero endpoint determinant must be a multiple of λ^(n−1). The endpoint determinant has absolute value at most 4U² by the enclosing rectangle, a contradiction. Also no two of these starts have the same S. If they did, the same multiplier would take their nonzero integer difference in Y to an integer multiple of λ^(n−1) without any contribution from the translations or S, impossible.

[Area.lean](Area.lean) proves the determinant identity for the integer affine relation, cancellation of any powers of three against powers of λ, and the collinearity and equal-size conclusions for traces of a common list of affine rules. In this application the coefficients in a label are written with integer numerator and denominator as in [words.py](words.py). The bound on the enclosing rectangle and the word and dimension arguments are on paper.

Call an n-word repeated if at least two of the N starts carry it. Its occurrences lie on a unique line Y=zS+c. Along any stretch of consecutive positions occupied by repeated n-words, the affine map at one position takes its line onto the next line. Indeed the images of two occurrences of the first word and the starts of the next share the same (n−1)-word. They lie on one line by the preceding argument. Invertibility keeps the two images distinct.

## 3. A stretch of repeated words cannot contain a repeat

Suppose the same n-word occurs twice in a stretch as above, at distance h>0. The h intermediate maps take its line back to itself. Over these h steps S changes by an integer G≠0 since the two starts are distinct and have unequal S. In fact G>0. On 447, each negative step E₀ is followed by a gain of 4. On 32 the only negative step V is followed by a gain of at least 2. This pairing also works across the join of the h letters, since the first and returning labels agree, including their gains.

The slope of each line is transformed by the homogeneous part of its label. On 447 take the slope itself, and on 32 divide the slope by 2, writing the resulting normalized slope as u. The corresponding maps of slopes are

    447    2u on R and E,       2(1−u) on L
     32    4u on R,             (4u−1)/3 on every other label.

In each system the two inverse branches map [0,1] into itself and contract strictly. The inverse composition over h letters has a unique fixed point, since it is affine of absolute slope less than 1. It lies in [0,1], for example by comparing the inverse composition with the identity at the two endpoints. Every phase slope is in its prescribed closed branch interval. The derivative action here concerns **line slopes**, independently of the ratios of the particular points on the lines.

**447.** A periodic normalized slope cannot be 1/2 or 1, since either would eventually map to 0 and remain there. Thus the exceptional labels are impossible. Two distinct points of any E line would force slope 1/2. The cycle now consists only of R and L with strict inequalities at the cut. The returning point differs from the starting point by (G,uG) in (S,a), with both entries even by the input parity labels and oddness of a. At the next phase the difference prescribed by the linear part is (G,u'G), again even in both entries. This holds at every phase. Each right inequality b≥a+4 or left inequality b<a is preserved by adding these vectors, since the sign of 1−2u agrees with the branch. Both counts have nonnegative increments. Adding the phase vectors repeatedly therefore realizes the h labels forever, producing an infinite orbit on a finite union of arithmetic rays. This contradicts the line 447 obstruction.

**32.** No periodic normalized slope can meet the cut 1/4, whose possible images are the fixed endpoints 0 and 1. Slope 0 requires pure R and is impossible because the returning point would have the same X while X'=4X+4 throughout. Slope 1 requires no R. The B label is impossible at every periodic slope, since two of its points with fixed r have 2X−S=3−r, forcing normalized slope 1/4. Either U or V would require normalized slope 1 since m and k are then fixed.

For a mixed cycle we therefore have the strict interior R and L maps. Write u=p/q as in [RAYS32.md](RAYS32.md#the-offset-dynamics). All phases have the same odd denominator q, with p≡q modulo 3. The total X increment 2pG/q over h steps is an integer, so q divides G. Put d=G/q. The increment (G,2pd) at each phase gives constant k and adds (q−p)d to m and pd to b. These integer increments preserve the chosen r on L. On R the quantity m−3b can only increase, and on L the opposite difference increases, preserving the required sweep branch. At interior slopes both counts increase strictly and the increment in m on L is at least three, so none of the small exceptional inputs can interfere on a later traversal. Indeed on L one has b≥floor(m/3)+2 and this inequality is preserved by the integral increments with the same r. For the pure slope 1 case the increments keep m,k fixed and increase b by G, which also preserves every possible L, U or V guard. In every case these vectors propagate to the next vectors by the displayed affine maps, and they repeat after h steps. Thus we again obtain a genuine translated orbit, contrary to [PACKING.md](PACKING.md).

## 4. Counting the words

Let P be the number of distinct n-words among the N positions, with s of these occurring exactly once. Removal of those s positions leaves at most s+1 stretches. Section 3 bounds the length of each stretch by P−s. Consequently

    N+1 ≤ (s+1)(P−s+1) ≤ (P+2)²/4.

Choose N=floor(λ^((n−1)/2)/20). For every sufficiently large n, (1) holds because U/λ^((n−1)/2) tends to 1/4. Hence the total number P(n) of length-n words anywhere on the orbit satisfies liminf P(n)^(1/n) ≥ λ^(1/4).

For a fixed m let Q(m) count length-m words occurring infinitely often. After a finite position T every m-word belongs to this set because the alphabet is finite. Splitting a longer word into m-blocks, extending the last one as needed, gives P(n)≤T+Q(m)^ceil(n/m). Taking nth roots and then the limit proves Q(m)≥λ^(m/4). This is positive topological entropy in the sense of exponential word growth. No statistical frequency assertion is involved.

In particular, the infinite label sequence could not be computed by a finite automaton reading the index in any fixed base b≥2, most significant digit first. Such an automaton can ignore leading zeros. With B the smallest power of b at least m, every aligned block of B outputs is determined by the state obtained after reading its common prefix of digits. There are at most as many different aligned blocks as states. Any m-word lies in two consecutive aligned blocks, so the number of possibilities is at most B times the square of the state count, which grows only linearly with m.

## 5. The binary direction set on 447

Record only the choice b<a or b≥a. For fixed m and sufficiently late times, a word of length m contains at most one E. Indeed S tends to infinity. Each E gives b=0, followed by a=3 with arbitrarily large b, so any prescribed finite stretch after that consists of R steps. Given the binary word, an initial b parity and the possible location and kind of the one E, all the other parity labels are fixed. R flips parity and L and E reset it to even. Thus the number Q₂(m) of recurring binary words is at least 2^(m/4)/(2(1+3m)). The polynomial factor can be removed. For every t≥1 one has Q₂(tm)≤Q₂(m)^t by splitting into m-blocks. Taking tth roots and sending t to infinity gives Q₂(m)≥2^(m/4).

Let D be the compact set of limit points of a/S and f(z)=2 min(z,1−z). Each step differs from f in normalized coordinates by O(1/S), including the exceptional cases. Thus f(D)⊆D. Every recurring binary word is realized by a point of D for the tent map with **closed** branch intervals. To see this, take a convergent subsequence of starting ratios of its occurrences. Any fixed number of subsequent steps converges to the corresponding iterate by continuity. At the common branch endpoint either letter is allowed. For length j the closed intervals corresponding to binary words are precisely the 2^j dyadic intervals of that length scale, one per word.

Suppose the Hausdorff dimension of D were less than some s with 0<s<1/4. Cover D by finitely many open intervals of lengths δ<1/2 with the sum of δ^s arbitrarily small. This follows from the definition of Hausdorff measure by slightly enlarging a countable cover and using compactness. For each interval choose j with δ≤2^(−j)<2δ. It meets at most three closed dyadic intervals of width 2^(−j). Include all their words in a finite collection C. The cover may be chosen so that

    A = sum over w in C of 2^(−s · length(w)) < 1.

Every recurring binary word, supported from D as above, can be split into a concatenation of members of C and a final suffix shorter than the maximum length in C. Indeed choose a covering interval containing its initial point and take the corresponding prefix while enough letters remain. Continue from the appropriate iterate, which is still in D. Counting all such concatenations with weight 2^(−s · length) gives at most the finite weighted sum of possible suffixes times 1/(1−A). This forces Q₂(m)≤constant · 2^(sm), contradicting the preceding lower bound. Hence dim_H D≥1/4.

The dimension assertion concerns limits of the normalized counts of a hypothetical infinite 447 orbit. It does not describe the distribution of counts on the finite search or establish that the orbit exists.

## Finite checks

[words.py](words.py) independently evaluates the affine formulas in Section 1 and compares them with the timed rules. Run `python3 -B words.py`. On 447 the grid covers 1,297 nonterminal configurations with all seven labels and on 32 it covers 5,149 with all sixteen labels. The script also checks (1), the collinearity condition, the stretch argument and the finite word counts on two blank-tape prefixes of 16,384 starting positions. The exact counts are recorded in [CHECKS.md](CHECKS.md). Only the proof supports the conclusions for a hypothetical infinite orbit.
