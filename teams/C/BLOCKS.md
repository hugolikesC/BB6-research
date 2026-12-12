# Correctness of the two finite searches

The search programs are integer-only checks of finite prefixes of the maps in [RESULT.md](RESULT.md). Their acceleration proofs below are on paper. Lean is used for the underlying timed return rules. In either program "single" implements one entire return, including checking the halt decision on its input. No lookup is used near a possible gate. A guessed index is only used to propose an interval. The subsequent exact check of membership, with a strict margin on the dangerous side, establishes the itinerary.

## 447 • fold.cpp

Use a and S=a+b. Write W for the number of returns to group and N=2^W. The frozen map, with S unchanged, is a↦2a on the lower half and a↦2(S−a) on the upper half. Away from 0≤S−2a≤3 the true rules are

    lower    a' = 2a+5          S' = S+1
    upper    a' = 2(S−a)+3+2p  S' = S+4−p,   p=(S+1) mod 2.

In the upper rule p is the parity of b because a stays odd. Frozen itineraries are constant on the interiors of cells [jS/N,(j+1)S/N]. At depth W the frozen output is r=Na−jS on even cells and S−r on odd cells. This follows inductively by folding, or from alternating slopes ±N and continuity. The table uses the cell midpoint represented by 2j+1 in units S/(2N). Its x,y record the differences between true and frozen a,S, starting at 0, for each of the two initial parities of S. The code applies precisely the offset formulas above.

**Guard.** The check accepts only a point at least 32 units from both ends of its input cell. Let the frozen result at time i be f_i, and assume agreement on the earlier branches. Then |S_i−S|≤4i and |a_(i+1)−f_(i+1)|≤2|a_i−f_i|+8i+5. Summing after division by 2^(i+1) gives |a_i−f_i|≤13·2^i, using the geometric sums 1 and 1. For i<W, the frozen input at that stage is at distance at least 32·2^i from the midpoint S/2. Indeed the depth-i image of the cell has slope ±2^i and cannot straddle the next branch boundary. Thus

    |2a_i−S_i| ≥ 64·2^i − 26·2^i − 4i > 3

with the same sign as the frozen expression. This completes the induction. It excludes the exceptional band and in particular the gate. Rejected proposals are retried after one exact single return.

## 32 • skew.cpp

Use X=2b+k, P=2(m+b+2k). At grouped checkpoints k is 0 or 1. Decode k=X mod 2, b=floor(X/2), m=P/2−b−2k. Let D=(4X−P)/2=3b−m. For m≥3, and excluding 1≤D≤3, the two exact branches are

    R if D≤0   X' = 4X+4                P' = P+6
    L if D≥4   X' = (4X−P+2r)/3 − 3    P' = P + 2(2+2[r=1]−r)

where r=m mod 3=(P/2−2X) mod 3. These follow by using t=b, or t=floor(m/3) with at least two right cells left. The first branch here is the exhausted-right case. The frozen map on X/P has two increasing full branches, 4z and (4z−1)/3, meeting the cut at 1/4 from opposite sides.

With W grouped returns, N=4^W, a word containing h letters L is represented by an interval [jP/N,(j+w)P/N] of width w=3^h in grid units. The frozen return is (NX−jP)/w. Starting with (j,w)=(0,1), append R by sending it to (4j,w), or L to (4j+w,3w). The resulting intervals partition the grid apart from shared endpoints. Their total width is 4^W.

**One residue suffices.** For a fixed word, put u=NX−jP. The true return is

    (floor(u/w)+c, P+d)

where c,d depend only on u mod w. To see this, force the indicated branches algebraically, including at signed integer X and even P. For two inputs with congruent final numerators, all prefix numerators are congruent modulo the corresponding prefix widths. This follows backward from u' = 4u or 4u−wP at the next letter and invertibility of 4 modulo w. In fact, on an L letter with current width w the difference 4Δu−wΔP is divisible by 3w. By induction the two current true X values differ by Δu/w and their current true P values differ by ΔP. Thus the next remainders (P/2−2X) mod 3 agree, the same offsets are used, and the new differences have the required form. R is immediate. This proves the assertion including the floor, since the final fractional parts coincide. Taking artificial representatives P=0, X=0,…,w−1 covers every residue exactly once, as N is coprime to w. The C++ builder does this for each word, storing the results at j+(u mod w).

**Guard.** The test on u requires distance at least 100 from both input interval ends. Let G_i be the frozen product of slopes up to step i. Then G_i≥(4/3)^i. While the word agrees, 0≤P_i−P≤6i and the true error in X at the next step is bounded by the current slope times the preceding error plus 4+2i. Dividing by G_(i+1) and summing gives

    |X_i−f_i| ≤ G_i sum_{j≥0} (4+2j)(3/4)^(j+1) = 30 G_i.

At each i<W the frozen image f_i lies at least 100G_i away from 0, P/4 and P, by the interval property and slope G_i. Consequently X_i is at least 70G_i from 0, P_i−X_i≥70G_i, and distance from P_i/4 is at least 70G_i−3i/2 with preserved sign. Since P_i−X_i=2m_i+3k_i, the small m exceptions and the gate are excluded. Also D cannot be 1,2,3. This gives the induction step.

## Machine integers and replay

Both programs use unsigned 64-bit coordinates and an unsigned 128-bit product for the tentative interval estimate. The reciprocal may be stale. Neither its accuracy nor its freshness is needed. On 447 the index is range-checked, on 32 the guess is masked to an in-bounds grid position. The membership check uses unsigned subtraction. If the proposed remainder is negative, its wraparound lies beyond the permitted span since the product of the total number of grid units and the scale stays below 2^63. The extra width check prevents acceptance on a tiny scale. With nonnegative remainder smaller than the margin, subtracting the margin also wraps outside the accepted interval.

For the advertised runs and valid checkpoints the bounds S≤1+4i and P≤4+10i hold after i completed returns. The implemented limits n<2^(61−W) on 447 and n<2^59/N on 32 keep all tested products below 2^63. For 447 at the start of an accepted block i≤n−W. For 32 even N(4+10n) stays below 2^63. The 447 table offsets have size at most 13N for W≤16. The 32 table uses W≤7, total width at most 16384, absolute X correction at most 30N+1 and P correction at most 42. Its signed table-builder products are bounded by 4^7·3^7 plus the correction bound. Adding a signed correction to an unsigned coordinate uses reduction modulo 2^64. The mathematically correct result is nonnegative and within the established bounds, so the bit pattern is exact. The clock field printed at the end of each row has no effect on any branch.

The direct program search.cpp represents the same maps with unsigned arithmetic. Inactive branch candidates can wrap, and only the candidate selected by its exact guard is used. In particular the unsigned test b−a≤3 detects precisely the exceptional band when counts are bounded as above. The positive controls in blocks_test.cpp put a gate at each possible internal offset, starting with many repeated expanding branches. Tests also exercise every table entry, both sides of the safety margins, small states, and deterministic pseudorandom states.

## 447 • two consecutive 12-return tables

[paired.cpp](paired.cpp) takes 24 returns using two of the 12-return tables above. In this subsection N=2^12 and M=N². The candidate cell j is checked with a 128-bit integer remainder v=Ma−jS. The same proof as for fold.cpp with width 24 applies using the guard 32M. In particular the exact itinerary is known before either record is used.

Write b=floor(j/N) and let c be j mod N for even b, or N−1−(j mod N) for odd b. Here b denotes the first cell index, not a tape count. Folding reverses order on odd cells, so c is the second cell of the frozen itinerary. Put ε_i=(−1)^i and t_i=i+(i mod 2). Inside cell i the 12-step table acts by

    a' = ε_i (N a − t_i S) + x_i,    S' = S + y_i

with the record indexed also by input parity. The offsets x_i,y_i are constant on a fixed itinerary with fixed parity. Thus the final answer is the frozen 24-step output (v if j is even, S−v otherwise) plus

    ε_c (N x_b − t_c y_b) + x_c.

The total scale gain is y_b+y_c. The code uses ε_c = ε_j ε_b and puts the first correction inside the final reflection.

For the second record its scale parity is available from b before the first record is read. The binary digits of b give successive orientation bits of the frozen folds, from most significant to least. Initially the orientation bit is zero. At each split, the left half in the original coordinate takes the lower branch if the orientation is zero and the upper branch otherwise. The upper branch reverses orientation, so the new orientation is precisely the next binary digit. Thus the upper-branch flags are b XOR (b shifted right by one). An upper branch sets the new right tape count even and hence S odd. Each lower branch flips S parity. If b≠0, count the zero bits trailing the last upper flag and toggle odd parity that many times. If b=0 use the original parity advanced by 12. A high sentinel bit keeps the trailing-zero operation defined for zero.

The CLI requires n≤10^17 and initial S≤4i+1. The 64-bit estimates are bounded by a, so jS and Ma fit unsigned 128-bit arithmetic. Negative remainders wrap to values above the allowed span. Small scales always take the direct rule. The intermediate signed corrections are handled modulo 2^64. The output is an actual nonnegative pair below the established scale limit. The program falls back to single returns for a final incomplete block.

Run `.build/paired --test` to compare all 16,777,216 cell midpoints at both parities, 25 placements of a gate and 700,000 further boundary and randomized cases against search.cpp. These tests passed. The direct program and the two block programs have distinct arithmetic for the same recurrence.
