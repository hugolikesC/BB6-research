# Sparse gate parameters for the two Cubic Mess maps

## Statement and scope

Use the checkpoint maps and costs in [RESULT.md](RESULT.md), with a grouped return on 32. Work in these forward invariant domains, which contain the blank-tape starts.

* On 447 take odd a≥1, b≥0, and a≡3 mod 4 whenever b>0. Every positive-b output has this form by the return rules. A possible gate has **(a,b)=(4n+3,4n+5)** for n≥0.
* On 32 take k in {0,1}, with b even when k=0 and m even when k=1. This follows from the grouped rules, including the short cases. A possible gate has **(m,k,b)=(2,0,2n)** for n≥1.

**Theorem.** For 447 let B=2 and for 32 let B=4. In either case the set of positive n admitting a gate of the indicated form with a history of at least floor(log_B n) grouped returns from *any* state in the indicated domain has upper Banach density zero. That is, the maximum fraction of members in any interval of N consecutive integers tends to zero as N grows. There is an explicit finite congruence filter for each depth d. In particular every sufficiently late blank-tape halt would have to satisfy all the filters for B^d≤n.

Here a history ends at the gate, excluding its final timed transition segment. The size a+b starts at 1 and increases by at most 4 per return on 447. On 32 the size m+b+2k starts at 2 and increases by at most 5 (the repeated inner step preserves it). Thus a blank-tape gate would have a history at least (8n+7)/4 or 2n/5 respectively, enough for the stated filters, or this follows by direct comparison for B^d≤n. No distribution assumption on the individual trajectory is used. **This theorem does not decide either start.** Sparse gate parameters can still include the one that matters. The theorem concerns a large class of allowed histories, not the trivially at-most-one halt from a fixed start.

## 1. Backward rules and boundary control

Use integer formulas for the inverse tests, dropping positivity and size guards after checking that they give a necessary condition. Congruences are retained. Keep different inverse histories separately, even with identical endpoints.

### Line 447

At a current pair (a,b) with a≡3 mod 4 the allowable predecessor formulas in the test are

* R if a≡3 mod 8, with u=(a−5)/2 and predecessor (u,b+u+4).
* L if b is even. Put v=(a−3)/2. If v+b≡0 mod 4 use (v+b−1,v). Otherwise use (v+b+1,v−1).

For positive b the exceptional forward rules cannot contribute. An L predecessor with even right count must have that count v and left count v+b−1. An odd one must have right count v−1 and left count v+b+1. Precisely one left count is 3 mod 4. An R predecessor must have u≡3 mod 4. These tests are necessary once the preceding right count is positive. For a real step into a target whose minimum coordinate is H≥8, both preceding coordinates are at least (H−5)/2, by the formulas before the mod-4 restriction. Starting from H=4n+3 this bound iterates to (4n+8)/2^j−5 at depth j. For n≥3·2^d it suffices through d. A slightly sharper threshold n≥2^d also works. At a node from which a further step is needed (j≤d−1) the same bound is then strictly above 3, hence a≥7 by the domain. For a≥7, b≥4 both preceding coordinates are positive and the bound still holds, including a=7. Thus n≥2^d suffices.

### Line 32

Order triples as (m,k,b). If k=0 use R only. Put

    v = floor((b−2)/4),   j = (b/2−1) mod 2,   u = m−1+3v.

Test (u,j,v) against the domain parities. For k=1 use L. For each r=0,1,2 put

    D = m−2−2[r=1],   j = (D/2) mod 2,   q = floor(D/4),
    u = 3q+r,          v = b+q+2.

Test (u,j,v) against the same parities. These are inversions of the two regular branches. For a k=0 output with m>0, b>2, all other forward cases are excluded. For a k=1 output with m>0 the regular L formula includes the short turnarounds with positive m output. Indeed if the pre-sweep counters are (u,j,v) the sweep count is q=floor(u/3) on L, and the new first counter is 4q+2j+2+2[r=1]. All exceptions with k=1 output have m=0.

The first inverse step from the gate gives both counts at least (2n−4)/4. Thereafter when the current minimum is H>2 both preceding counts are at least (H−6)/4. Accordingly at depth j≥1 both are at least (2n+2)/4^j−2. For n≥4^d this is above 2 for all 1≤j<d. Thus no exceptional case was missed, with no lower bound needed on the final predecessors.

## 2. Revealing one digit at a time

Fix a depth-d residue of n, writing n=c+B^d z. Each surviving path ends at a pair of affine functions of the free integer z and, on 32, a fixed k. In both cases the next inverse choices are determined by just the next digit of z. All counts below are *across* the B lifts, with multiplicity. Choices at different nodes can be completely correlated.

**447.** At every node the slope of a is 4 times an odd number, and the slope of b is a multiple of 4. This holds initially. After substituting z=e+2w, halving a gives a slope 4 times odd in w, and adding the substituted b changes it by a multiple of 8. This proves the induction for all branches. Call the types E and O according as b is even or odd. R is enabled for exactly one digit, reversing the type. An E parent also has L for both digits, one ending in each type because v changes by 2 mod 4 and b is fixed mod 4. An O parent has no L. Thus the offspring counts for E and O respectively are (1,2) and (1,0). Assign weights 2 and 1. The total child weight is twice the parent's weight.

**32.** If k=0 the b slope is twice an odd integer. If k=1 the m slope is twice an odd integer. Initially the first condition holds. Substitute z=e+4w. On R the new v slope is twice odd and so is the u slope, since 3 times this slope is added to a multiple of 4. On L the same is true of the q slope and both new counter slopes. At a k=0 node b runs over the four even residues mod 8. The parity of m remains fixed across these lifts in the trees considered here, since its slope starts at zero and remains even. Each j occurs twice, once for each v parity. Exactly one lift passes for each j. At a k=1 node and fixed r, m runs over the four even residues mod 8, with b parity fixed. Each j occurs twice with opposite q parities, and exactly one passes. The offspring counts by k are therefore (1,1) and (3,3). Assign weights 1 and 3. The total child weight is four times the parent's weight.

In both cases let W be the sum of weights in a residue, initially 1. The average W over the child residues equals W at their parent. No stochastic theorem is needed. It remains to rule out survival with bounded positive W.

## 3. Forcing arbitrarily high mass in bounded depth

**Claim.** Given any positive integer K, from any nonempty residue there is a refinement within H(K) further digits, independently of that residue, with W≥K.

In fact H(K)=4^(K+1) suffices on both lines. Select one path at the given residue. Negative coordinates below are modular representatives. Arithmetic with odd denominators means taking inverses modulo powers of 2. A fixed parameter with odd denominator thus prescribes any desired finite number of remaining digits. No negative tape size is used in the machine proof.

The argument will vary the **total number D of inverse steps** taken at the chosen parameter. A single recurrent inverse path allows exits at many different times. For each possible remaining length after exit, the average over D can be computed exactly by Section 2. We count all continuations with their weights, including different histories ending at the same node. Averages add without any assumption of independence.

**447.** From the selected node fix the remaining digits to make a=−5. This is possible since a≡3 mod 4 and the slope is 4 times odd. Write b* for the resulting b. Inverse R can now be followed forever, keeping a=−5 and decreasing b by 1. Put J=ceil(4(K−1)/3). Choose D uniformly from the 2^(J+2) consecutive integers beginning at J+1. For each L from 0 to J take i=D−1−L copies of R. With C=b*−i there are the following ways to leave the recurrent path.

* If C≡0 mod 4, take the low predecessor (C−5,−4), of weight 2.
* If C≡2 mod 4, take the low predecessor (C−3,−5), of weight 1.
* If C is odd, count no exit at this time.

For each fixed L, C runs uniformly modulo 2^(L+2). Conditioned on either specified residue mod 4, the first coordinate of the exit pair varies by multiples of 4 with a uniform free parameter mod 2^L. Its second coordinate is constant. These are exactly the slope conditions of Section 2, including zero slope for the second coordinate. Hence the average weight after the remaining L steps equals the exit weight. The unconditional contribution for this L is (2+1)/4. Histories at different L differ in the time of their first low step. Including the all-R path of weight at least 1, the average total at depth D is at least 1+3(J+1)/4≥K. We may take H_447(K)=J+2^(J+2).

**32.** If k=0 first choose a digit giving a k=1 predecessor, possible by the counts. From k=1 fix the remaining digits to make m=−12, possible since the m slope is twice odd. Write b* for the resulting b. Inverse L with r=0, j=1, q=−4 keeps m=−12, k=1 and decreases b by 2. After i such steps leave this path in one of two ways.

* For b* even, choose r=1, j=0, q=−4. The new state is (−11,0,b*−2i−2). Set ℓ=1.
* For b* odd, choose r=2, j=1, q=−4 reaching (−10,1,b*−2i−2). Then r=0, j=0, q=−3 reaches (−9,0,b*−2i−3). Set ℓ=2.

In each case the exit has k=0 and even last count v=b*−2i−ℓ−1. Choose D uniformly from the 4^K consecutive integers beginning at ℓ+K. For each L from 0 to K choose i=D−ℓ−L. Then v varies uniformly over even residues modulo 2·4^L, with constant first coordinate. By the slope conditions in Section 2, the average weight of all continuations after L more inverse steps is 1. These exits have different first departure times. Their contributions alone give average at least K+1. Including at most one initial digit to get k=1, the maximum required length is at most 4^K+K+2.

In each case at least one of these lengths realizes weight at least K. All choices at that length depend on just that many digits of the original parameter. For 447, J≤2K−1 and J+2^(J+2)≤4^(K+1). For 32, 4^K+K+2≤4^(K+1). This proves the common bound.

## 4. A finite counting argument

Give each depth-d residue mass B^(−d). The fraction whose path of successive residue refinements ever reaches W≥K by depth d is at most 1/K. To see this, freeze the weight at the first such occurrence. The frozen average is still 1 by the one-digit identities, and each of the indicated residues contributes at least K.

Of the remaining residues with positive W, at least a fraction B^(−H(K)) of the extensions over the next H(K) digits will have reached the threshold, by the claim. Zero is absorbing. The total surviving fraction at depth d is consequently at most

    1/K + (1 − B^(−H(K)))^floor(d/H(K)).

Take d arbitrarily large, then K arbitrarily large. The fraction tends to zero. For fixed d, apart from n<B^d, all candidates in the theorem lie in the surviving residue classes mod B^d. The fraction in an arbitrary interval of length N is at most their periodic density plus 2B^d/N. Let N tend to infinity and then d tend to infinity. This proves the theorem.

For instance, choose K=floor(log_4(log_B d)/2) for sufficiently large d. Then H=4^(K+1)≤4√(log_B d), so the second term is at most exp(−floor(d/H) B^(−H)), eventually smaller than 1/K. This gives a surviving fraction O(1/log log d). The asymptotic rate is weak. The accompanying finite computation is much sharper at moderate depths. The claim and the counting argument apply to the enlarged inverse trees with all Euclidean guards discarded. They do not require calling a negative modular representative a reachable tape or assuming that different branches see independent digits.
