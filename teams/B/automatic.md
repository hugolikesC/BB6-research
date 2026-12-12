# An obstruction to synchronized ternary invariants

The two assignments use the same strictly guarded map
\[
 A(m,n)=(m-n,3n)\quad(m>n),\qquad
 B(m,n)=(3m+1,n-m)\quad(n>m+1).
\]
The remaining positive inputs hit a diagonal. Call a set **inductive and safe** if all its members are positive, off both diagonals, and their images belong to the set. Such a set cannot contain a point that eventually hits.

**Theorem.** An inductive and safe set recognized by a finite automaton on paired base-3 digits is empty.

The digits of the counters are synchronized by place value. One may pad by any number of leading pairs of zeroes. We read the most significant digits first. Exact-length conventions and reading in the opposite order make no difference since leading-zero closure, reversal and determinization preserve regularity. The theorem also covers grouping a fixed number of trits into one digit. A finite control tag can be included by taking a finite union of images of the tagged sets provided that union satisfies the hypotheses.

This is a mathematical obstruction to a method of proof. It does not decide either seed. It requires closure under the guarded map. The earlier [window theorem](patterns.md) about visits to sets with polynomial descriptions is different in that respect.

## Structure of the proof

Consider a deterministic finite automaton for such a set $C$, including arbitrary zero padding. Call a state live if it is reachable and has an accepting continuation.

* If a live strongly connected component is complete (every digit keeps every state there), then $C$ contains a halter. This uses [the line argument](automatic-lines.md). It needs no inductivity assumption.
* In the absence of such a component, some finite digit block is missing from **all factors** of accepted words. The argument below uses inductivity to show that no live state can then have two distinct loops of the same length.
* With no such loops, every accepted number is a sum of a bounded number of powers of 3 times fixed rational coefficients. [The sparse case](automatic-sparse.md) excludes any nonempty inductive safe set of this form recognized by the automaton.

To obtain the missing block, start with the whole live state set. There is a word taking any chosen live state out of the live graph, as otherwise all its reachable states are live and a bottom component is complete. Apply such a word, discard the dead images, and repeat on the remaining images. The cardinality strictly decreases. The concatenation is forbidden as a factor.

We give all ingredients of the other two arguments in the linked notes. We use the elementary topology of the 3-adic integers $\mathbb Z_3$, viewed as compatible residues modulo $3^j$ for every $j$. Passing to convergent subsequences amounts to fixing one more digit at a time. A rational in $\mathbb Z_3$ has reduced denominator prime to 3. A 3-adic unit has nonzero residue modulo 3.

## 1. Two loops and a family of real directions

Write $L_A,L_B$ for the homogeneous parts and $L_w$ for their product in execution order. Recall from [the determinant argument](patterns.md) that a product containing both letters has no rational eigenvector. This also holds for left eigenvectors since rational eigenvalues would be necessary. The one-dimensional homogeneous inverse maps for $m/(m+n)$ each contract by at most $3/4$. A homogeneous path choosing exactly the same first $k$ letters has initial directions in a closed interval of length at most $(3/4)^k$.

Suppose a live state has two different loops of the same length $l$. Denote their digit-pair values by $a,a+\delta\in\mathbb Z^2$, with $\delta\ne0$, and put $b=3^l$. Fix any access word of value $P$ and any accepting continuation of length $s$ and value $Q$. A run of $M$ loops with independent choices $\epsilon_j\in\{0,1\}$ gives exactly
\[
 z_M=3^{lM}v(\tau_M)+w,\qquad
 v(\tau)=3^s\left(P+\frac{a}{b-1}+\delta\tau\right),\qquad
 w=Q-3^s\frac{a}{b-1},\qquad
 \tau_M=\sum_{j=1}^M\epsilon_j b^{-j}.
\]
Let $\tau$ range over the infinite series. We first show that $v(\tau)$ must be confined to one line through the origin. Otherwise its directions vary strictly monotonically on a Cantor set, with the derivative of $v_1/(v_1+v_2)$ bounded away from zero. We may work on a smaller fixed prefix of the choices to keep the vectors positive and their sizes bounded away from zero.

### A direction with many changes of branch

Under the fair independent choice of loop digits, a real interval of length $b^{-j}$ has mass at most $3\cdot2^{-j}$, by looking at the first $j$ digits. Thus a direction interval of length $\eta$ has mass $O(\eta^{\log_b 2})$, with a fixed constant. The directions that ever hit a homogeneous tie form a countable set. The number of length-$k$ branch strings with at most $\varepsilon k$ switches is at most
\[
 2\sum_{j\le\varepsilon k}\binom{k}{j}
 \le 2(1+\sqrt{\varepsilon})^k\varepsilon^{-\varepsilon k/2}.
\]
This follows by weighting each summand by $(\sqrt{\varepsilon})^j$. Choose $\varepsilon>0$ small enough that the product of this bound and $O((3/4)^{k\log_b2})$ tends to zero. In particular some infinite homogeneous itinerary of these directions has at least $\varepsilon k$ switches along arbitrarily long prefixes.

Choose indices $k_i\to\infty$ in this itinerary at which the centered two-sided limit of the letters contains infinitely many switches in **each** direction. Here is an elementary selection. In a prefix of length $K$ containing at least $\varepsilon K$ switches, choose the center from the middle third of the list of switches. For the $j$-th next switch, the sum of the distances over eligible centers is at most $jK$ since each gap is counted at most $j$ times. The same holds backwards. Hence fewer than $2K/(Cj^2)$ centers have a distance exceeding $Cj^3$ in either direction. A sufficiently large fixed $C$ leaves a center satisfying all these bounds for $1\le j\le\lfloor\varepsilon K/4\rfloor$. Extract a subsequence fixing each finite centered word.

### Why the products cannot keep short ternary digit descriptions

Let $V_k=L_{w[0,k)}\delta$. After a fixed initial part, $V_k=3^e v_k$ with a **constant** $e\ge0$ and $v_k\in\mathbb Z^2$ whose difference is a 3-adic unit. Indeed for a primitive-at-3 pair with difference divisible by 3 either letter gives both entries divisible by 3, and otherwise the difference stays a unit forever. The maximum norm of $L_A/3$ and $L_B/3$ is at most 1 and the maximum norm of either mixed two-letter product after division by 9 is at most $2/3$. If a common 3 could always be removed, the integer vector would tend to zero, impossible by invertibility. Extra powers in the original vector may first be removed.

Take a further subsequence with $v_{k_i}\to v_*$ in $\mathbb Z_3^2$. Its two entries are linearly independent over $\mathbb Q$. Otherwise $v_*$ would be a 3-adic unit times a rational direction represented by an integer pair with unit difference. Every finite string immediately preceding the center has an integral 3-adic homogeneous inverse from $v_*$. This follows by taking limits of the corresponding finite inverse formulas. Applying it to the integer representative gives ordinary integers as the only possible denominators are powers of 3. But $L_A^{-1},L_B^{-1}$ have 1-norm at most 1, and both mixed two-letter inverses have 1-norm at most $2/3$. The infinitely many switches in the past would send a nonzero integral pair to zero in the real norm. This is impossible.

Let $M_j$ be the product of the first $j$ letters to the right of the center in the limit sequence. Take arbitrarily many indices $j$ separated by segments each containing both letters. For any nonzero integer row $f$, at most one of $f M_j v_*$ on this list can be rational. Indeed two linearly independent rows with rational values would make both coordinates rational, and dependent rows would give a rational left eigenvector of the intervening mixed product. Consequently for **any finite list** of nonzero frequencies $f$ we can choose a single $j$ for which $f V_{k_i+j}$ tends 3-adically to an irrational for every row on the list. Multiplication by the fixed $3^e$ does not affect this conclusion.

## 2. Forcing every digit block

For each fixed $k$ take a sufficiently long prefix of loops on the chosen homogeneous direction so that all further choices remain strictly inside its first $k$ branch intervals. For sufficiently many remaining loops the actual integer orbits then follow the same first $k$ branches. Indeed the finitely many strict linear inequalities persist after scaling, and the affine constants divided by the scale go to zero. By inductivity all the resulting outputs are in $C$.

With $M$ free loops after this fixed prefix, reduce the outputs modulo $3^{lM+s}$ and divide by $3^{lM+s}$. The fixed high prefix contributes an integer pair. As $M$ increases the resulting points on the two-dimensional torus have as limit points every value
\[
 L_{w[0,k)}\frac{a}{b-1}+V_k \sum_{j\ge1}\epsilon_j b^{-j}\pmod1.
\]
A forbidden digit block would exclude an open rectangle from all these points, by taking the block as the leading digits of the fractional parts. The padding convention applies if an entire coordinate or both coordinates have fewer digits.

For an integer row $f$, the absolute value of the corresponding Fourier coefficient of the fair-choice distribution on these limit points is
\[
 \prod_{j\ge1}\left|\cos(\pi f V_k/b^j)\right|.
\]
If integers $N_i$ converge 3-adically to an irrational, then this product with $fV_k=N_i$ tends to zero. In the base-$b$ expansion of the limit there are infinitely many positions whose top two digits so far are neither $00$ nor $(b-1)(b-1)$, since otherwise the digits eventually stabilize at one of the two extremes. At each such position $j$, once those digits agree, the fractional part of $N_i/b^j$ is in $[b^{-2},1-b^{-2}]$. Arbitrarily many factors can therefore be bounded away from 1 by a common constant.

For clarity, only finitely many Fourier coefficients are needed to force a point in any prescribed open rectangle of the torus. For a center $c$ in the rectangle use the nonnegative trigonometric polynomial
\[
 \prod_{h=1}^2\left(\frac{1+\cos(2\pi(x_h-c_h))}{2}\right)^r.
\]
Its constant coefficient is $(4^{-r}\binom{2r}{r})^2\ge(2r+1)^{-2}$, whereas off the rectangle the polynomial is at most $\rho^r$ for some $\rho<1$. Choose a large fixed $r$. By the preceding section we can make all its nonconstant Fourier contributions arbitrarily small at once. The expectation then exceeds the maximum off the rectangle. This contradicts the forbidden block and proves the asserted collinearity for **every** choice of loops and access word.

## 3. Even a variable family on a single ray is impossible

Take all nonzero real values of infinite digit paths from the initial state that stay live, interpreted as fractional digits, and allow multiplication by any fixed integral power of 3. Call this collection $K$. Every nonzero limit of accepted values divided by growing powers of 3 belongs to $K$, by passing to a subsequence with fixed leading digits and a fixed relative length. One can first delete leading zeroes, which does not change acceptance.

There are only countably many directions in $K$, and only finitely many directions can support uncountably many different values. To see this, at each live state with two loops of equal length fix one such pair and hence fix $\delta$. If an infinite path visits the state infinitely often, the preceding collinearity applied to its successive access words shows that the limit is parallel to $\delta$. Indeed alternative infinite loop continuations at those visits approach the same point. In the remaining case the path is eventually periodic. A strongly connected component with two different outgoing edges from a state back into the component supplies two loops there, which can be repeated up to a common length. From any other state of the component the two choices can be prefixed and followed by fixed connecting paths to give equal-length loops there too. Without such branching, an infinite path remaining in the component follows a simple cycle.

Now take the family of §1 on one ray, restricting the leading amplitude to a compact interval away from zero while retaining uncountably many choices. If the ray is positive and never reaches a homogeneous tie, then its successive homogeneous directions are all distinct. A repeated direction would give a rational eigenvector of a mixed product or a positive direction fixed by a pure power. Both are impossible, as the original direction is rational and the only nonnegative eigenvectors of pure powers are on axes. At every fixed step, all the limiting amplitudes on the image ray lie in $K$ by closure of $C$ under the guarded map. This gives uncountably many values on each of infinitely many directions, a contradiction.

If the ray reaches a tie, at that step the sign and the guard are decided by the fixed lower term alone. A stopping guard contradicts safety. Either continuing branch gives a family along an axis, so it suffices to treat the axes. Write $N=lM$. A family along the horizontal axis has the form $(3^N a_M+c,q)$ where $q$ is a fixed positive integer and $a_M$ has uncountably many possible limits $a$ in a compact positive interval. For a sufficiently negative fixed integer $h$, the next $N+h$ steps are all $A$ for large $N$. Dividing by $3^N$ gives limits
\[
 (a-3^h q/2,\,3^h q).
\]
Along the vertical axis use $(p,3^N a_M+c)$ and $N+h$ letters $B$ to get
\[
 ((p+1/2)3^h,\,a-(p+1/2)3^h/2).
\]
Here the correction linear in $N$ vanishes upon division. Both formulas follow by summing geometric progressions, and taking $3^h$ small compared with the positive lower bound on $a$ ensures all guards hold. These are uncountably many different directions in $K$, again impossible.

This disposes of the two-loop case. The [sparse proof](automatic-sparse.md) now completes the theorem using the [complete-component lemma](automatic-lines.md).
