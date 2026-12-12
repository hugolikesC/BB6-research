# Arbitrarily late halts in every interval and residue class of checkpoints

[Team F](RESULT.md) · [Raw line 14 reduction](LINE14.md) · [Affine prefix rules](CODES14.md) · [Constructive examples](density14.py)

**Theorem.** For the line 14 table, fix any positive moduli M and Q, any residues d₀ modulo M and x₀ modulo Q, any nonempty open interval I in (0,2), and any natural number N. There are arbitrarily large widths d with

    d ≡ d₀ mod M,     x ≡ x₀ mod Q,     x/2^(d−1) ∈ I

such that the checkpoint L(D(d,0),T(x)) makes at least N successful returns and then reaches the exact halting gate. All these trajectories satisfy the domain conditions of the reduction. This result concerns artificially filled tapes. It supplies no such trajectory from blank.

**Consequence.** No semilinear set of pairs **(d,x)** can prove nonhalting by containing the blank seed, avoiding the gate and remaining closed under the return on the admissible domain. Here a semilinear set means a finite union of translates of finitely generated additive submonoids of the nonnegative integer lattice. The coordinates matter. This statement by itself does not exclude semilinear sets in different coordinates such as (2^d,x).

## 1. Arbitrary finite initial constraints

Use the complete prefixes of [CODES14.md](CODES14.md). A code with parameters (m,r,g,w) acts by

    x = r + 2^m y,      d' = d+g,      x' = 2^(d'−1) + 2y − w.

Here w is the final deficit **minus four**, and t = m−1. Inverse application to an output X at width d+g gives

    x = r + 2^t (X − 2^(d+g−1) + w).                      (1)

The sole congruence needed is X ≡ w modulo 2. Positivity and size will follow from the leading digits. All codes have 0 < r < 2^m.

Write Q = 2^L q with q odd. First choose a finite list of codes forcing the first input's low L bits. Any finite low-bit specification is compatible with some complete prefix. One can follow the prefix table until the required bits are consumed, completing a run with its next opposite bit if necessary, then take a finite path to a finish. Every name has such a path. The addition in C merely permutes the remaining prescribed low residues. Equivalently, the disjoint complete prefixes have total binary weight one by the generating function at z = 1/2.

If the L prescribed bits equal a and L > 1, select a compatible code. The next low max(1,L−m+1) bits must agree with 2 floor(a/2^m) − w, assuming the high power in (1) is sufficiently large. This constraint is also sufficient to force those initial L bits by (1). Repeating terminates since m ≥ 3. With a single parity to meet, an odd input can use m = 3, r = 3, w = 22 and an even input can use m = 6, r = 18, w = 934. Both have even output. Append as many copies of the second code as desired. We have achieved a nonempty list of n ≥ N codes, each one's output parity consistent with the next input, ending with even output.

For each listed code i set sᵢ = gᵢ+tᵢ. The normalized inverse formula for ρ = x/2^(d−1) is

    ρ = 2^sᵢ (ρ'−1) + (rᵢ + 2^tᵢ wᵢ) / 2^(d−1).

Choose a dyadic rational α strictly inside I. Starting at α, apply the maps u ↦ 1 + 2^(−sᵢ)u in list order. Every intermediate value lies strictly in (0,2). The last value is a dyadic target

    B = 1 + sum_i 2^(−Eᵢ),     0 < E₀ < E₁ < ... < E_(l−1).

The sum is nonempty. It suffices to construct **even** immediate precursors whose normalized values converge to B, with any required width congruence. Then pulling back by the fixed list gives normalized values converging to the prescribed intermediate values. In particular the initial one lies in I. Because each low prefix has a 1, at large widths none of b/2, b, 3b/2 can be a listed input. All inverse solutions then have the correct positive sizes and are admissible, so their forward paths really follow the chosen codes.

## 2. Constructing the high bits of the immediate precursor

Take h = 3a for a large integer a. The first part of a new code reads 0^h 1 into D_h. Take its odd branch to C_(i₀) by reading i₀+1 ones then a zero. Continue from C_(iⱼ) to C_(i_(j+1)) by reading i_(j+1) ones then a zero. All the indices in the list must be congruent to 2 modulo 3. After the list, allow a bounded number of additional C-to-C moves with indices 2 or 5, then read a single zero to C₀ and finish. The extra moves will be used below.

Let Gⱼ be the total gain just after entering C_(iⱼ). Use

    G₀ = 4a+2,                i₀ = G₀+h+1−E₀,
    G_(j+1) = Gⱼ + 4(iⱼ+1)/3,
    i_(j+1) = G_(j+1)+h+1−E_(j+1).

To get all indices congruent to 2 modulo 3, choose a one ternary digit at a time. Increasing a by 3^j preserves the earlier congruences and increases iⱼ by 7^(j+1). This follows from i₀ = 7a+3−E₀ and the multiplier 7/3 in each later index. Thus exactly one choice works for each new ternary digit. The resulting arithmetic progression of a modulo 3^l has arbitrarily large members, with every index positive.

Let m and g be the final code length and gain. The complete deficit W from the prefix proof starts at 2^(h+2)−2. The D move of gain G₀ adds 2^(G₀−1)+2^(i₀+1) after scaling. A C move of gain p to C_i adds 2^(p−1)+2^(i+1)−1. The last C₀ finish has gain 1 and adds 2. So W is even. With r the low prefix, the input reaching the gate is

    A = r + 2^(m−1)(W−4),     d* = h+2+g+m.

It is even, because r starts with h zeros. Divide A by 2^(d*−1). Each selected large term 2^(iⱼ+1) contributes exactly 2^(iⱼ+1−Gⱼ−h−2) = 2^(−Eⱼ). The initial term contributes 1−2^(−h−1). All other contributions tend to zero as a grows. Indeed each scaled half-power contributes at most 2^(−h−3), and the bounded extra indices, final constants and r contribute at most a fixed multiple of 2^(−h). Thus A/2^(d*−1) tends to B. Since 1 < B < 2, d* is the actual bit length for large a. The precursor satisfies the domain test by [its valuation](CODES14.md#length-and-gain).

## 3. Width congruences

The original input width will be d* minus the fixed sum of the list's gains. Since m = 3k+3 and g = 4k+3, d* ≡ h+1 modulo 7. If 7 divides M, first choose the free progression parameter of a modulo 7 to enforce the required residue of d modulo 7. The step 3^l is invertible modulo 7. Each appended C₂ index increases m by 3 and g by 4, hence d* by 7. We can therefore enforce the rest of the width constraint, using any sufficiently large bounded number of such indices in the required class modulo M/gcd(7,M). The bound may depend on the chosen moduli, and need never depend on a.

## 4. The remaining odd modulus of x

Consider three successive C₂-to-C₂ moves in the appended portion. Replace them by C₂-to-C₅ followed by C₅-to-C₂. The two alternatives have the same length 9, gain 12 and exit. Their low input values are 219 and 223. On an incoming deficit z the respective outputs are

    4096z + 4095,    4096z + 18311.

These follow from the charged C moves in Section 2. If there are j ordinary C₂ loop lengths after the slot, the remaining length is 3j+1 and the remaining gain is 4j+5, counting the transition to C₀ and the finish. Set l₀ = m−10−3j, the low-bit offset of the slot. The replacement increases A by

    4·2^l₀ (1 + 3554·2^(14+7j)).

This uses 18311−4095 = 14216, with the change in W shifted by another m−1 places in A. Other disjoint replacements do not change this increment because both alternatives have identical length and gain. By (1) the increment of the **initial** x is multiplied by 2 raised to the sum of the earlier tᵢ, an odd-modulus unit.

The parentheses for j = 0 and j = 1 are relatively prime. A common divisor divides 2^7−1 = 127, which is prime. Modulo 127, 3554 ≡ −2 and 2^14 ≡ 1, so the first parenthesis is −1. This proves that the two increments generate all of the additive residues modulo q, even for a composite q.

If q > 1 let P ≥ 4 be a multiple of the multiplicative order of 2 modulo q. Slots with j = 2Pi have the first increment modulo q and slots with j = 1 + P(2i+1) have the second. They are all disjoint. Reserve q−1 of each, by taking a sufficiently long appended portion in Section 3. Taking between 0 and q−1 substitutions of either kind gives any desired initial x modulo q. None of the changes invalidates the width congruence, parity conditions, or low-bit specification. There are only finitely many possible tails for fixed moduli, so the convergence in Section 2 is uniform in this choice. This completes the construction.

## 5. Obstruction for semilinear sets

Suppose there were a semilinear set giving the stated certificate. Its closure on the admissible domain would contain the whole orbit and avoid the gate. For every positive x other than the gate, the width increases. The next x is positive by the strict deficit bound. Thus d tends to infinity. Also x/d tends to infinity. Indeed every ordinary output exceeds b'/4 except possibly when h = d−3. In that case g ≥ floor(4(d−2)/3) and x' ≥ 2^g from the explicit exceptional-output formula in [CODES14.md](CODES14.md#restricting-a-late-halt), since g ≥ 13 and |c| ≤ 550.

Some one linear component therefore contains a subsequence with unbounded d and x/d tending to infinity. It needs a generator (u,v) with u > 0 for the width. It also needs a vertical generator (0,w) with w > 0, since otherwise x is bounded by a constant times d+1. Let its base be (a,c). Apply the theorem with

    d ≡ a mod uw,      x ≡ c mod w,      1 < x/2^(d−1) < 5/4.

For a sufficiently large such artificial input, j = (d−a)/u is a nonnegative multiple of w and k = (x−c−jv)/w is a nonnegative integer. Hence (d,x) = (a,c)+j(u,v)+k(0,w) belongs to the component. Its forward trajectory stays admissible and hits the gate, contradicting closure and avoidance. The proof needs no equidistribution of the actual orbit.

## Checks

`python3 density14.py` constructs explicit large examples, checks congruences and replays **every** return in each using both evaluators. The [test log](density14.log) includes composite moduli and a case with odd modulus 127. The general proof is independent of these samples. The executable function `plan` computes the unexpanded indices. The optional explicit expansion in `witness` has a size limit, since the output width grows very quickly with the number of constraints.
