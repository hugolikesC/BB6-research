# Why polynomial inequalities and congruences do not suffice on 447

This is an adaptation of the coordinator's [cone and residue strategy](../../deciders/ternary/obstruction.md) to a **different** map. The new issue here is that there are infinitely many rational periodic directions. The parity of the length gain rules them out. This argument also handles tests by polynomial signs of arbitrary fixed degree.

## Theorem

Use the odd left count a and the right count b of [line 447](RESULT.md). Call a pair **safe** if iteration from it never takes the halt branch. No safe set given by a finite Boolean combination of real polynomial sign tests and fixed integer polynomial congruences can contain the whole of any infinite orbit, or even a subsequence with bounded gaps on it. This includes semilinear safety certificates (a direct proof for that case is given below). The same conclusion holds for an overestimate of safe raw configurations whose restriction to these checkpoints has that form. The result does not exclude richer induction schemes.

## 1. Halters in every open cone and integer residue class

Fix any odd a, any b, any positive modulus M, and any nonempty open interval of ratios strictly between 0 and 1. There are arbitrarily large positive pairs in the same residue class, with a/(a+b) in this interval, that actually halt. More precisely, a whole tail of an integer ray has this property.

Write S=a+b. Enlarge M to 2M to preserve all parities. Outside the narrow exceptional band 0 ≤ b−a ≤ 3 the two rules are

* R when b≥a+4, sending (a,S) to (2a+5,S+1).
* L when b<a, sending (a,S) to (2S−2a+3+2p,S+4−p) where p=b mod 2.

Each homogeneous branch acts on z=a/S by the tent map f(z)=2 min(z,1−z). The inverse branches z/2 and 1−z/2 partition the unit interval into halves. Their depth-h iterated images form the dyadic partition. Choose a prefix word with its entire closed inverse interval strictly inside the specified open interval. Evaluate these formulas without guards at the prescribed residue pair, using its actual parities at each step. The parity sequence is the same for every lift.

At the end of this prefix append t unguarded R steps. From any pair (a,S) at the prefix exit the final b−a−2 is

    D(t) = S + t + 8 − 2^(t+1) (a+5).

It reaches every prescribed residue modulo every positive integer M arbitrarily late. Indeed use strong induction, the case M=1 being immediate. The powers of 2 eventually have a period 0<L<M modulo M. For M even they eventually lie among at most M/2 even classes, for M odd and M>1 among at most M−1 nonzero classes. On the eventual cycle D(t+L)−D(t) is L modulo M. First attain the target modulo gcd(L,M) by induction, sufficiently late. Then add enough periods to attain it modulo M. This also works when a or S at the unguarded prefix exit is negative.

Choose t giving zero modulo the enlarged modulus. With the resulting word fixed, the final difference in the original variables (a,S) has integer coefficients. The coefficient of a is ±2^(h+t+1). That of S is odd, since S is translated and the subtracted final a is doubled. Thus the coefficients are coprime. By Bézout, a solution modulo M lifts to an exact integral solution by changing both coordinates by multiples of M. Add arbitrarily large multiples of M times the positive primitive homogeneous solution vector in (a,b). This vector exists by taking the homogeneous inverse of the final direction 1/2. All intermediate directions are strictly inside the corresponding branches because both inverse branches take (0,1) to the strict interiors. Hence for all sufficiently large multiples the actual affine trajectory has positive integer counts, the required parities and strict guards throughout. It ends with b=a+2 and halts. This proves the claim including the word of length zero if used.

## 2. No finite set of limiting directions

A nonhalting orbit has S tending to infinity, with S increasing by at most four per step. A regular step increases S by at least one. The three exceptional nonhalting cases b−a=0,1,3 have changes −1,4,0 respectively, all followed by b=0 and an increase of four. Group each exception with its successor.

Suppose the ratios z have only finitely many limit points D. By compactness their distances to D tend to zero. Every step, including exceptional ones, satisfies z' = f(z) + O(1/S) directly from the formulas. Thus f(D) is contained in D. Label each sufficiently late term by the closest point in D. By positive separation and continuity of f, the next label is eventually **exactly** f of the preceding label. (For a singleton this is immediate.) The labels eventually run around a cycle of least period r.

A cycle meeting 0, 1 or 1/2 is just the fixed point 0. A tail approaching 0 would eventually take R forever, doubling a+5 while S increases linearly, impossible. Thus on the cycle all branches are strict and the actual orbit eventually uses them. There is at least one L per period, since repeated doubling has no positive periodic point. L resets b to an even integer in both parities. R flips its parity. Consequently after one such reset all additive constants repeat with period r, and the length gain G over a period is even since a is odd and the parity of b repeats. In particular 0<G≤4r.

Write the periodic labels as z_i and the actual deviations as e_i=a_i−z_i S_i. The branch formulas give e_(i+1)=±2 e_i+c_i with r-periodic constants c_i. Thus e_(i+r)−e_i doubles in absolute value every step. It is at most linear in i because S is. Therefore it is identically zero on this tail. In particular z_i G is an integer, so the cycle is rational.

If q is the reduced denominator of one periodic label, applying an entire period gives z=±2^r z+integer, so q is odd. Each next numerator is even and reduced over this same denominator because each update is doubling or twice the complement. All r distinct cycle members therefore have distinct even numerators strictly between 0 and q. Hence q≥2r+1. But q divides G, and G is even. This forces G≥2q≥4r+2, contradicting G≤4r.

For a bounded-gap subsequence with only finitely many limit points, taking finitely many forward images under f covers all possible limit points of the full orbit, by the same asymptotic formula. This too is impossible.

## 3. Applying the two facts

Drop identically zero sign tests. The highest homogeneous part of a nonzero polynomial in a,b restricts to a nonzero polynomial on (z,1−z) by homogeneity, hence has only finitely many zeros there. Away from these directions and the endpoints, in a small closed interval about any given other direction, every sign is fixed for sufficiently large S. All congruences are fixed by the residue class modulo the product of the moduli. If a safe set as in the theorem had a sequence tending to any other direction at unbounded S, choose one recurring class. Part 1 gives halters there with those same signs and congruences, a contradiction. So the limiting directions must be finite, impossible by Part 2.

For a direct semilinear proof, each linear component with two independent nonnegative periods u,v contains all sufficiently large points in an interior closed subcone of positive width in the base point's class modulo |det(u,v)|. Indeed the difference from the base has integral coefficients by the adjugate formula and positive coefficients by the cone choice. If needed use an odd-a point of the component as the new base. Part 1 rules these components out. The remaining components each have at most one direction at infinity, contradicting Part 2.

## Formal sublemma

[Modular.lean](Modular.lean) proves the residue-completeness step in Lean 4.19.0 using Std, even for a general base in place of 2. In the formal version the induction first reaches the desired congruence modulo L itself, which also suffices. For signed coordinates at a prefix exit take nonnegative representatives modulo M before applying the theorem. [Packing.lean](Packing.lean) additionally proves the cardinality contradiction in Part 2 from a list of distinct even numerators, a common odd denominator and the gain constraints. The geometric and semialgebraic parts above are written proofs.
