# Counting all one-return inputs to the halt gate on line 14

[Raw reduction](LINE14.md) · [Prefix generator](code14.py) · [Checks](code14.log) · [Team F](RESULT.md)

The significance of this result is a restriction on a **possible future halt**, not a classification. It also gives the exact number of inputs which go to the gate in one return, by a measure of the length of that return. Throughout, b = 2^(d−1) and the gate is x = b in the arithmetic system in [LINE14.md](LINE14.md).

## Main result

Put a₋₁ = 0, a₀ = 1, a₁ = 11, a₂ = 80, and for k ≥ 3 put

    aₖ = 9aₖ₋₁ − 19aₖ₋₂ + 8aₖ₋₃.

For each k ≥ 0 there are exactly **aₖ−aₖ₋₁ distinct nonnegative integers x** which, for every sufficiently large d, give a next checkpoint at the gate with width gain g = 4k+3. Every immediate precursor has such a gain. Each precursor has bit length between 7k+7 and 10k+8 inclusive. The enumeration below actually gives the integers, independently of d. For fixed d ≥ 12 just retain those of bit length ≤ d. They never equal any of b/2, b, 3b/2 for such d.

Consequently the number of admissible inputs at width d which return directly to the gate is bounded below by a_floor((d−8)/10) and above by a_floor((d−7)/7). The upper bound is exponentially sparse relative to the 2^d possible words. This says nothing probabilistic about the particular blank trajectory.

The [million-return computation](long14.stat), together with a separate estimate below, implies that if the machine does halt, the last return to the gate has to use **at least 52,389,627 input bits** in one of the prefix rules below. Its final score would be at least 1,466,909,515 and its total time would exceed 2^244,484,924. These bounds depend on the correctness of that finite computation and are far below what would prove a new record.

## Reading the low end

In the unweighted return rule write z for the deficit of the remaining left value relative to the current b. Each elementary action takes (d,z) to (d+j, 2^j z + w). The initial positive x case can be consolidated. Strip h zeros and one 1 from the low end of x, put z = 2^(h+2)−2, and enter D_h on the unread part. For h = 0 this gives 2. For h > 0 it includes the A action. The special case x = 0 returns b+1, so it cannot reach the gate.

The following low-first prefix rules are also implemented by `arcs` in [code14.py](code14.py), including j and w from [the arithmetic map](map14.py). A transition to A_i is combined with its immediate transition to D_i. E on an odd argument is represented algebraically as gain 1, fee 1 and a call to D₀ after stripping the 1. Use e = (h+1) mod 3. Every i below ranges over nonnegative integers unless specified.

| Current call | Read | Next call |
|---|---|---|
| Start | 0^i 1 | D_i |
| D, e = 1 | 1^(i+1) 0 | C_i |
| D, e = 1 | 01 | E |
| D, e = 1 | 0^i 1, i ≥ 2 | B_i |
| D, e = 0 | 0 | D₀ |
| D, e = 0 | 1 0^i 1 | B_i |
| D, e = 2 | 0 | F |
| D, e = 2 | 1 0^i 1 | D_i |
| E or F | 0^i 1 for E, 1^i 0 for F | D_i |
| B, e = 0 | 0^i 1 | B_i |
| B, e = 1 | 0^i 1, i ≥ 1 | C_i |
| B, e = 1 | 1 | finish |
| B, e = 2 | empty | E |
| C, e = 0 | 1^i 0 | C_i |
| C, e = 1 | empty | finish |
| C, e = 2 | empty | D₀ after adding 1 to the unread argument |

All other ways to finish the arithmetic call on a finite integer have a terminal right value R ≤ 4. Those cannot reach the gate. After the first D action on a positive input the deficit is at least 6 and never decreases. On the two finishing rows in the table, the terminal right value is 2y+4, where y is the remaining argument. Indeed B finishes on an odd integer 2y+1 and adds 3.

Because the choices at each node use disjoint prefixes, the resulting family of complete prefixes is prefix-free. The sole addition to the unread argument also preserves this property. On a specified child prefix of length j the addition permutes the low residues modulo 2^j. Moreover, every accepted D₀ prefix has a 1, so if that prefix has value r the inverse takes it to r−1 without changing any higher bit. This proves that a complete prefix of m bits and value r admits every input x = r+2^m y with y ≥ 0 and leaves precisely y unread.

Let g be the total width gain, and W the final deficit obtained by the updates on z. At the next checkpoint,

    x' = 2^(d+g−1) + 2y + 4 − W.                         (1)

This holds whenever the call is admissible by the domain theorem. In particular each even W gives the single gate precursor

    A = r + 2^(m−1) (W−4).                                (2)

No odd W can do so. Distinct prefixes give distinct integers because a whole prefix is necessary. In the generator the variable named w at the outer node equals W−4.

### Length and gain

After reading l bits with cumulative gain j, the quantity 4l−3j has the following values at the indicated call.

| Call | Value |
|---|---:|
| D_h | 4(h+1) |
| B_h | 4(h+1)+1 |
| C_h | 4(h+1)+2 |
| E | 3 |
| F | 6 |

This follows by substitution on each row of the table. At a finish it equals 3, including the last bit read by B. Thus 4m−3g = 3. Every prefix requires at least the first 1 and two more bits to complete a D call. Hence m = 3k+3 and g = 4k+3 for some k ≥ 0.

The normalized deficit W/2^g is at least 3. For h positive the starting deficit is at least 6. For h = 0 the starting deficit is 2 and each D₀ action charges at least one unit in normalized coordinates. For an upper bound evaluate the very same prefix on its least representative r. Here h ≤ m−3. The bound on U(D_h) in [the carry proof](LINE14.md#termination-and-bounds) gives

    W/2^g ≤ 2^(h+2) + floor(r/2^(h+1)) < 2^m.

Equation (2), g ≥ 3 and r < 2^m now give 2^(g+m) < A < 2^(g+2m−1). This proves the bit-length bounds. Its low 1 lies at h ≤ m−3. Thus once its bit length is ≤ d, its valuation is too low for any of the three excluded multiples of 2^(d−2). This also verifies admissibility in the reverse construction.

## Exact count

Use ordinary generating functions for prefix lengths, with variable z. In this section subscripts on D, B and C mean h **modulo 3**. Write S for the start function. The prefix rules give E = F = S. For E the i = 0 and i = 1 cases lead to D₀ and D₁ respectively. For F the exchanged bit values leave the same lengths. Let b₀ denote the generating function B₀, unrelated to the value b above, and put u = z³.

The equations give C₀ = 1, C₁ = D₀, B₁ = S and

    C₂ = sum_{i≥0} z^(i+1) C_i = B₀,
    B₂ = sum_{i≥0} z^(i+1) B_i = D₀.

For the first equality with B₀ the i = 0 term represents its one-bit finish. For the equality with D₀ the three alternatives there sum to z C₂ + z² S + B₂ − z B₀ − z² B₁. Also D₁ = 2zS, D₂ = 2zD₀. Substituting the period-three sums gives

    (1−3u) S = (z+2z^4) D₀
    (1−2u) D₀ = z b₀ + z² S
    (1−2u) b₀ = z + z² D₀.

Solving yields S = u(1+2u)/(1−9u+19u²−8u³), proving the recurrence for aₖ. The count of length 3k+3 prefixes with odd W is aₖ₋₁. Indeed B always finishes with even fee and C finishes with odd fee precisely when its index is a positive multiple of 3. These latter prefixes correspond bijectively to **all** prefixes three bits shorter. Increase the last run index i by three when entering the terminal C_i, treating a B₀ one-bit finish as the case i = 0 of the same zero-run operation. In the reverse direction, decrease that index by three. Each transition earlier in the path has the same length and branch. Any C-to-D addition permutes the corresponding residue as before. This proves the claimed even count, and telescoping proves the width bounds on the number of precursors.

For example the first case is x ≡ 3 modulo 8. Its next value is b' + (x−91)/4, giving the precursor 91. At k = 1 there are ten, namely 12,765, 15,559, 18,959, 19,641, 27,614, 29,906, 35,825, 59,452, 59,860 and 125,016. To check by direct construction run `python3 code14.py`. This compares 150 independently computed coefficients, checks the formulas including gate hits for all codes through length 15, and counts those of length 18.

## Restricting a late halt

On all ordinary returns the next x is at least b'/4, with just one potential exception. To see this in the domain proof, the only extra case below b'/2 besides h = d−3 is x = b+1. There the deficit is at most b/2+3/2 in original units, leaving more than b/4 for d ≥ 12. For h = d−3 the input x must be j b/4 for j = 1,3,5,7. The available left value before D_h is exactly 2. Put p = floor(4(h+1)/3). The output after gain g is

    x' = 3·2^(g−1) + c.

The following entries are (g−p,c), obtained from D_h at the four arguments 0,1,2,3 respectively. The first step extracts the displayed leading term and the remaining calls have fixed small inputs.

| e | 1 | 3 | 5 | 7 |
|---|---|---|---|---|
| 1 | (0,3) | (2,−2) | (3,−6) | (6,−166) |
| 2 | (3,−22) | (2,0) | (7,−550) | (3,−4) |
| 0 | (1,0) | (1,1) | (3,−14) | (2,0) |

For g ≥ 32, none of these exceptional outputs is an immediate precursor. It has bit length g+1. A candidate prefix would have length m ≤ 3(g+1)/7 < g−1. All bits up to that point agree with the low bits of c alone, including for negative c where these are the residues modulo powers of two. Apply the prefix rules to those bits. For c = 3, −4 and −550 the only complete prefixes give respectively the candidate integers 91, 59,452 and 4,211,162, all too small. For c = 0 there is no initial one, and c = 1 reaches D₀ on all zeros. For c = −2, −166, −22 and −14 the rules reach D₀ on all ones. For c = −6 they reach F on all ones. No such infinite constant tail supplies a complete prefix. This excludes the small exceptional outputs.

The millionth return has d = 174,632,084 and x of full bit length d, strictly above 2^(d−1). All subsequent widths are at least this large, hence every later exceptional output in the last paragraph would have g ≥ 32. If there is a halt, its immediate precursor therefore has bit length at least d−2 at its own width d, and 10k+8 ≥ d−2. So k ≥ 17,463,208, m ≥ 52,389,627 and g ≥ 69,852,835. This puts the gate width at or above 244,484,919, proving the conditional time and score bounds from the terminal formulas. The orbit has yet to be proved to reach or avoid all the precursor integers.
