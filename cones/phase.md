# Why simultaneous polynomial phase tests cannot certify two BB(6) orbits

## The result

For the two tables on lines 446 and 468, use the [common reduction](../deciders/ternary/obstruction.md). In positive integer coordinates the two strict branches are
\[
 A(x,y)=(x-y,3y)\quad(x>y),\qquad
 B(x,y)=(3x+1,y-x)\quad(y>x+1).
\]
The remaining inputs halt. Call a pair *safe* if this map runs forever. A set is safe if all its points are safe. These definitions apply to every starting pair, including the two specific seeds \((1,9)\) and \((4,2)\).

**Theorem.** Fix a finite Boolean formula using any combination of

1. real polynomial sign tests in \(x,y\), including equalities,
2. congruences of integer polynomials, with arbitrary fixed positive moduli,
3. tests that \(\{P(x,y)\}\) belongs to a fixed interval of the circle, with any endpoint convention, for any real polynomial \(P\). Here braces denote fractional part.

If the formula defines a safe set, its visits along *every* infinite orbit have unbounded gaps, including the possibility of only finitely many visits. More precisely, there are arbitrarily late arbitrarily long blocks avoiding it. In particular no formula of this sort can certify nonhalting by an inductive invariant containing the initial pair, or by a safe set sampled with bounded gaps in these arithmetic steps.

The coefficients need not be computable. A finite union of such sets, for example one for each value of a finite auxiliary variable, is covered. Irrational rotations such as \(\{\sqrt2 x y + \pi y^2\}\) are allowed. Comparisons of two fractional parts are included. Split each at \(1/2\) into half-open halves. Within the same half, \(u<v\) iff \(\{u-v\}>1/2\). The proof below also handles arbitrary finite Boolean combinations of fixed linear inequalities on a tuple of fractional parts with **rational** normal vectors, by splitting off equality hyperplanes as detailed below. Shrinking neighborhoods with radii depending on \(x,y\), arbitrary unbounded auxiliary variables, or unrestricted variable-depth constructions are outside the claim.

The proof gives an obstruction to a class of methods. It neither assumes nor proves that either blank-tape orbit is infinite.

## 1. Infinitely many limit directions

Let \(v_i=(x_i,y_i)\), \(r_i=x_i/(x_i+y_i)\). Along an infinite trajectory the integer sum strictly increases without bound. The two letters both occur infinitely often. On an endless run of A the positive first coordinate would decrease forever. On an endless run of B the second would.

First suppose the letters are eventually periodic of period \(d\). On this tail the integer differences
\(w_i=v_{i+d}-v_i\) have positive coordinate sum and obey the homogeneous branch matrices
\[
 A_0(u,v)=(u-v,3v),\qquad B_0(u,v)=(3u,v-u).
\]
If one component of a difference is negative, it remains negative and the other stays positive under either letter. On the subsequence spaced by \(d\) the corresponding positive integer coordinate of \(v_i\) would then decrease forever. A zero component also eventually becomes negative since both letters recur. So both components of every \(w_i\) on the tail are strictly positive. In particular they are unequal, and their order determines the letter.

The inverse direction maps of \(A_0,B_0\) are respectively \((1+2r)/(2+r)\) and \(r/(3-r)\). Both have Lipschitz constant at most \(3/4\) on \([0,1]\). Thus two positive directions following the same infinite word coincide, since after pulling back any \(k\) letters their distance is at most \((3/4)^k\). In particular \(w_i,w_{i+d}\) have the same direction.

This would give a periodic cycle of positive rational directions. Write each as a primitive pair \((u,v)\). Each homogeneous step increases its sum, by a factor less than 2. The gcd after the step is 1 or 3 by the determinant. If \(u-v\) is nonzero modulo 3, its residue persists, the gcd is 1 and the primitive sum increases forever. If \(3\mid u-v\) the gcd is 3 and the primitive sum falls strictly. Both alternatives exclude a cycle, even allowing a switch from the second to the first. The original letter sequence is therefore not eventually periodic.

Now suppose the compact set \(K\) of accumulation points of \(r_i\) is finite. The distance from \(r_i\) to \(K\) tends to zero by compactness. Label each late term by its nearest element of \(K\), unique for all sufficiently large indices. Keep only label transitions occurring infinitely often, by discarding a finite prefix. An edge out of a label has to be the homogeneous image for a letter compatible with its side of \(1/2\). This follows by taking a subsequence, dividing the affine step by \(x_i+y_i\) and observing that its new normalized denominator has a positive limit. Apart from \(1/2\) there is a unique possible letter and successor. The two successors of \(1/2\) are 0 and 1, each of which can only follow itself thereafter. Hence this late label path eventually cycles away from \(1/2\) with deterministic letters, a contradiction.

Even a subsequence with bounded gaps must have infinitely many limit directions. Otherwise pass to the next boundedly many homogeneous images of its finite limit set, retaining both possibilities at ties. Every limit direction of the original sequence would belong to that finite union. This proves the claim.

## 2. Halting rays approximate prescribed phases

We use the following input from the [density lemma](../deciders/ternary/obstruction.md). Given a positive modulus \(M\), an integer point \(s\), and any nonempty open interval \(I\subset(0,1)\), there is an arithmetic ray
\[
 z_n=z_0+n v,\qquad n\ge0,
\]
of halting positive integer points congruent to \(s\pmod M\), with \(v\) strictly positive and its direction strictly inside \(I\). Indeed the proof constructs this progression by solving one primitive affine equation and going far enough along its positive kernel. The limiting direction, and not just the points, lies in the prescribed interval.

**Phase lemma.** Given any finite list \(P=(P_1,\ldots,P_l)\) of real polynomials and any accuracy \(\delta>0\), there are arbitrarily large halting points \(z\equiv s\pmod M\) with direction in \(I\) and
\[
 \max_i\|P_i(z)-P_i(s)\|_{\mathbb R/\mathbb Z}<\delta .
\]
Here \(s\) is any fixed integer point. It need not lie in the interval. The ray used can depend on the requested accuracy.

*Proof.* We may take \(l\ge1\), \(0<\delta<1/2\). Write \(e(t)=\exp(2\pi i t)\). For a positive integer \(N\), expand the finite trigonometric polynomial
\[
 F_N(t)=\prod_{j=1}^l \cos^{2N}(\pi t_j)
       =\sum_{h\in[-N,N]^l\cap\mathbb Z^l} c_h e(h\cdot t).
\]
The coefficients are nonnegative and \(c_0\ge(2N+1)^{-l}\), since the central binomial coefficient is the largest in its row. Choose \(N\) so large that \(\cos^{2N}(\pi\delta)<(2N+1)^{-l}\). Such an \(N\) exists by exponential decay.

For each of the finitely many frequencies \(h\), let \(Q=h\cdot P\). If all positive-degree coefficients of \(Q\) are rational, enlarge \(M\) by their denominators so that \(Q(z)-Q(s)\) is integral on the prescribed class. Do this simultaneously. For each remaining frequency let \(a\ge1\) be the highest degree having any irrational coefficient and \(Q_a\) the homogeneous part of that degree. There are only finitely many rational directions of positive integer vectors \(v\) for which \(Q_a(v)\) is rational. Indeed expand its finitely many coefficients in a rational basis containing 1 of their span together with 1. Some basis component other than 1 gives a nonzero rational homogeneous polynomial, which must vanish at every exceptional vector. Its restriction to \((r,1-r)\) is a nonzero univariate polynomial. Homogeneity rules out identical vanishing on the line. This proves finiteness.

Shrink \(I\) to a nonempty open subinterval avoiding these finitely many directions, then choose a ray for the enlarged modulus. On this ray the coefficient of \(n^a\) in \(Q(z_0+nv)\) is irrational, since terms from higher degrees have rational coefficients and contribute only rational numbers to it. The mean of \(e(Q(z_n)-Q(s))\) tends to zero by the elementary differencing argument below. Rational frequencies instead contribute 1. Thus the limiting average of \(F_N(P(z_n)-P(s))\) is at least \(c_0\). If only finitely many terms were within the prescribed accuracy this average would be at most \(\cos^{2N}(\pi\delta)<c_0\), a contradiction. This finite-frequency step matters since a single rational ray can have extra integer relations among the phases. \(\square\)

Here is the differencing argument for completeness. For a univariate polynomial with irrational leading coefficient of positive degree, degree one follows by summing a geometric progression. In larger degrees put \(a_n=e(Q(n))\). For fixed \(H\) the mean over \(0\le n<L\) changes by at most \(2H/L\) when \(a_n\) is replaced by the average of \(a_{n+h}\) for \(0\le h<H\). Cauchy–Schwarz bounds the squared modulus of this new mean by the mean squared modulus of the inner average. The diagonal terms contribute \(1/H\). Each off-diagonal term tends to zero by induction since \(Q(n+h)-Q(n+k)\) has irrational leading coefficient of degree one less. Let \(L\) and then \(H\) tend to infinity. If there are higher rational terms, split \(n\) into residue classes modulo a common denominator of those coefficients. On each class the higher rational part is constant modulo one, while the leading irrational coefficient remains irrational after substitution.

## 3. The obstruction

For an ordinary sign test on a nonzero polynomial, exclude the finitely many directions where its highest homogeneous part vanishes. In a sufficiently small closed interval about any other direction the sign is fixed for all large radii, uniformly, by dominance of that part. Zero polynomials and constants need no exclusions.

For any phase endpoint \(c\), the equality \(P(x,y)-c\in\mathbb Z\) at integer points forces every nonconstant irrational basis component to vanish, in the sense of the rational-basis argument above applied to all coefficients including the constant. If a nonzero such component exists, all sufficiently large solutions must approach one of the finitely many leading-form zeros of that nonzero component. A nonzero constant component makes the equality impossible. If no such component exists, the endpoint test is periodic in the two integer coordinates with a fixed modulus, namely a common denominator. Include these periods and all original congruences in a single modulus.

For the stated extension to linear comparisons on the fractional tuple, first include the endpoints 0 of each coordinate. After clearing denominators, a boundary \(a\cdot\{P\}=c\) with integral row \(a\) requires \(a\cdot P-c\in\mathbb Z\). Treat that condition as one more phase endpoint above. If it is forced by the residue class, a sufficiently close approximation of the tuple away from the discontinuities at zero keeps the same integer value of \(a\cdot\{P\}-c\). Coordinates exactly at zero at the chosen point are forced to stay zero. This handles equality as well as strict comparisons.

Suppose there are unbounded points of the proposed safe set whose directions tend to a point inside \((0,1)\) outside the finite excluded set. Take a small interval there and then one sufficiently large such point \(s\) in it. Every polynomial sign has stabilized, and each phase comparison is either strictly off its boundary at \(s\) or its exact boundary condition is forced by congruence. Hence there is a positive accuracy, possibly depending on this particular \(s\), for which the phase lemma supplies arbitrarily large halting points with the same truth values for all tests. No uniform lower bound on the distance to an endpoint is required. The formula would contain a halting point. This contradiction leaves only finitely many possible limit directions, including the axes. Section 1 finishes the proof. \(\square\)

## Consequences and limits

A safe set meeting all or boundedly spaced iterates is impossible in this class, even without any inductiveness requirement. A finite partition into such certificates fails for the same reason. This explains why adjoining fixed irrational rotations to polynomial and residue invariants still cannot resolve these two tables. It does not cover arbitrary languages in binary notation. A simulation that appears to have a nonperiodic itinerary is insufficient to prove safety.
