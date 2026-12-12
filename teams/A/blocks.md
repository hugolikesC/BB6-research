# Audit of the block argument and a version allowing edits

The review covers the [545-line block argument](../../dynamics/blocks.md), SHA-256 prefix bca053fe55eae4e4. The symbols form a sequence $a_i$ in a fixed finite integer alphabet. The hypothesis is that
$$
       qx_{i+1}=px_i+a_i,\qquad p>q\ge2,\quad \gcd(p,q)=1
$$
holds for an unbounded integer sequence. Write $\rho=q/p$, $\alpha=\log_p q$. In the $3/2$ floor orbit, $a_i$ is minus the parity bit.

**Verdict.** I found no failure in the stated uniform copy bound, finite-window consequence, two algebraic refinements or substitution argument. The number of operations must be fixed. The prefix can grow without bound, as can every distance and copy length. For a new proof about the rank of overlapping windows see [the elementary Hankel argument](hankel.md).

## 1. Audit by line number

| Lines | Test and conclusion |
|---|---|
| 39–74 | With the normalization used here, $\alpha=\log_p q$ measures the required **literal** fraction. For $3/2$ it exceeds $1/2$, so both terms in the minimum with $C=4(A+1)$ eventually exceed $Ak$. Starting at 1 would fail for the floor orbit, for which unboundedness is explicitly required. |
| 76–106 | If there are $R>0$ repeated starts, their covered union has at least $R+k-1$ positions. A minimal subcover has disjoint odd and even sublists, even when the first or last interval is selected near an endpoint. When a copy is trimmed at the left, both source and destination move by the same amount. A source overlapping the destination then remains legal under sequential decoding. These facts give the required fixed number of operations. The automatic bound uses ordinary most-significant-digit output automata and an initial state treating leading zeros consistently with output at 0. |
| 110–165 | A zero real limit would imply $|x_N|\le \max_i|a_i|/(p-q)$ for every $N$, by bounding the tail starting at $N$. Coprimality gives (6) at **every** prime dividing $q$. The bounded expression argument recurses on the tree size, never the exponent of a power. For length less than distance only the partial suffix is needed. A partial substring of a power contained in one child must be handled inside that child. The proof allows both cases. Cutting at the endpoints in literal positions charges each disjoint interval once. |
| 169–215 | Interleave the countably many extractions on nested infinite subsequences, then take one strictly increasing diagonal subsequence. The eventual zero or nonzero test for polynomials is essential. It gives a domain of sequence classes, so denominators have meaningful tail evaluations. The quotient by eventual constants has no torsion. A nonzero integral combination of basis exponents diverges with one sign, even if it is $o(N)$. This gives a unique leading term at infinity and at all primes dividing $q$. A comparison of exponents normalized by $N$ alone would be insufficient. |
| 217–246 | Select the basis from the original list, including 1. Thus the sum of the lengths still charged is at most the total number of literals. Clearing the fixed rational-function denominators is legitimate on a tail. If the first exponent on the right came later than the first on the left, the real limit would vanish after division by the denominator. This proves the needed direction in (11). It gives the upper bound in (12) without assuming that the literal weights were originally independent. |
| 250–287 | [Bilu, Theorem 2.3, p. 4](https://arxiv.org/pdf/0907.2098#page=4) gives Schlickewei's finite-place version over the rationals with algebraic coefficients, sup norm, integral variables and finitely many proper rational subspaces. The integer statement applies after the common scaling. The finite supports and lattice dimension are fixed **before** the box size. Any proposed rational relation on the coordinates is a rational-function identity on infinitely many terms and hence on a tail by the extraction, contrary to basis independence. |
| 289–333 | First eliminate columns of unchanged rows, then order the replaced rows by the exponent order. Only the pivot contributes on each diagonal. All other surviving entries occur strictly to the right. Thus nearly one row per box point can be replaced independently. The monomials have product of norms 1 on the chosen places. Each weight has denominator dividing $p^{l_i}$. Leaving out even one prime divisor of a composite denominator could invalidate the product computation. The common factor $(pq)^{c_0N}$ clears the coordinates and changes the product by exactly 1. A height bound $\exp(c_1N)$ and the strict exponential saving give a single fixed positive exponent in Bilu's theorem. |
| 337–379 | The annulus argument counts phrases intersecting a cut only after allowing for a split there. All cuts together add at most $O(\ln N)$ new phrases. For the morphism argument the index shift $d$ must be fixed while $n$ tends to infinity. The bound on the ratio of lengths is independent of that $d$, so iteration and then letting $d$ increase works even with erasures. This step alone leaves polynomial growth possible. |
| 381–411 | For fixed row count and finite alphabet the set of distinct columns has finitely many possibilities. Fixing it fixes the linear relations including the constant row, regardless of multiplicities. The weight of that row is $(1-\rho^k)/(p-q)$. The rational functions of $\rho^k$ must be interpreted as fixed formulas along the subsequence. |
| 413–454 | For irrational algebraic $K$ the coefficient of the first denominator monomial cannot vanish against a rational coefficient. For rational $K\ne0$, the limit of $Y_N-K$ at a prime dividing $q$ is $-K$, preventing every term from coming later. Taking one box interior for both shift lists loses only a fixed-width boundary. Algebraic coefficients at infinity are permitted without changing the integer vectors. The additional factor $\rho^{N\lvert\Omega'\rvert}$ yields exactly the stated saving. |
| 456–503 | In the unbounded-gap case choose a subsequence whose gaps tend to infinity. The first two coordinates cannot satisfy a fixed nonzero rational relation then. After solving for the integer coordinate, division by $\lambda^b$ gives $A=\xi$, and $\lambda^a\ge1$ forces $B=-\xi$. In the bounded-gap case use a fixed positive gap and two coordinates. The numerator $p^a(p^{b-a}-q^{b-a})$ is a unit at all primes dividing $q$. A fixed nonzero rational multiplier cannot remove the denominator $q^b$ for unbounded $b$. This proves the pair assertion discussed in [Stephan, §5.4](https://arxiv.org/pdf/2609.19007#page=20). |
| 507–533 | The ceiling and floor words at starts differing by one are complements for $3/2$. This does not identify the orbit starting from 8 with the orbit from 2. Asymptotic superlinear factor complexity gives no sign guarantee on the balance. |

The joint work rests on the [original copy proof](../../dynamics/blocks.md) and its stated methodological precedent, [Lyapunov Weaver, §§5–8](https://rstation.ai/problems/collatz/papers/173). The binary complement and fixed Hamming-error cases also follow from [Team E's signed copy argument](../E/proof.md). The next two sections spell out a relabelling extension and the additional issue for insertions and deletions.

## 2. Charging relabelled copies

Let $\mathcal A\subset\mathbb Z$ be a fixed finite alphabet with at least two letters. Let $\mathcal F$ be a finite family of maps $\mathcal A\to\mathcal A$ containing the identity and closed under composition. Define $d$ to be the dimension of the span of their value vectors modulo the line of constants over $\mathbb Q$. Thus $1\le d\le|\mathcal A|-1$.

Allow a copy to apply one $f\in\mathcal F$ symbol by symbol, including to symbols it has already produced if the source overlaps the target. For every fixed upper bound on the number of copies, a description of the first $N$ symbols with $D$ literal positions satisfies
$$
              dD\ge(\alpha-o(1))N.                                \tag{1}
$$
If the nonzero real limit $K=\lim \rho^N x_N$ is algebraic, replace $\alpha$ by 1.

To verify this, take the suffix $S$ of length equal to the backward distance just before the copy. The new word is a prefix of
$$
              f(S)\,f^2(S)\, f^3(S)\cdots .
$$
The powers of the map are ultimately periodic with preperiod and period bounded by $|\mathcal F|$. This gives a bounded expression with concatenation, powers of words, substrings and relabellings. The partial last cycle is obtained by a bounded number of full pieces and at most one proper prefix of a piece. Relabellings commute with taking substrings and with both word operations. Push them to the leaves, composing as necessary. As in lines 137–151 of the reviewed proof, subdivide the **original** literal intervals at all endpoints.

Choose $f_1,\ldots,f_d$ from the family giving a basis modulo constants. For a literal interval $u$ of length $l$, the weight
$$
 B(f(u))=\sum_{i<l} f(u_i)\rho^i/p
$$
is a fixed rational linear combination of $B(f_j(u))$ and $(1-\rho^l)/(p-q)$. Each selected weight is bounded at infinity and has denominator dividing $p^l$. Thus at most $dl$ is charged to this interval. The proof in lines 167–333, or its algebraic modification in lines 413–454, applies to this list with total charge at most $dD$. All formulas can still be fixed on a subsequence. This proves (1).

For the two-letter alphabet $d=1$ even if all four self-maps are allowed. At $3/2$, taking $a=-e$ gives the identity $B(-1-u)=-B(u)-(1-\rho^l)/(p-q)$.

## 3. Hamming and edit distance

Fix $C>1$ and a nonnegative integer $H$. Take $N=\lceil Ck\rceil$. For positions $i<j$ in the prefix where a length-$k$ factor fits, compare the factor at $j$ to the image under any one $f\in\mathcal F$ of the factor at $i$.

* For Hamming distance put $r=0$.
* For unit-cost Levenshtein distance put $r=\lfloor H/2\rfloor$. Each insertion, deletion or substitution costs one.

There is a list of at least
$$
 \frac{1}{1+r}\min\left\{N-k+1,\left(\frac{\alpha}{d}-o(1)\right)N\right\}          \tag{2}
$$
starts with **every** such forward comparison between them at distance greater than $H$. Again an algebraic $K$ permits replacing $\alpha$ by 1. For binary identity and complement the condition is symmetric in the two factors. For either metric the maximum size of such a separated family in the full infinite word, divided by $k$, tends to infinity. Indeed one can choose $C$ arbitrarily large before taking the limit in $k$.

**Proof.** Mark $j$ if a comparison has distance at most $H$ with $i<j-r$. A Hamming alignment has at most $H$ exceptional positions. An edit alignment between words of equal length has equally many deletions and insertions, at most $r$ of each. At a matched pair of offsets $u,v$ from the two starts one has $|u-v|\le r$. Therefore $j+v>i+u$. Each uninterrupted run of matches is a legal relabelled backward copy with constant strictly positive distance. There are at most $H+1$ such runs. At most $H$ target positions have to be supplied literally.

Cover the union $U$ of marked windows by at most $2N/k$ of those windows, trimming overlap as in lines 76–98 of the reviewed proof. Trimming keeps every retained match strictly backward. The description uses at most $(H+1)2N/k$ relabelled copies and at most $N-|U|+H(2N/k)$ literals. If there are $R>0$ marks then $|U|\ge R+k-1$. By (1) the number of unmarked starts is at least $(\alpha/d-o(1))N$ in this case. With no marks it is $N-k+1$. Finally take the leftmost unmarked start, skip the following $r$ positions and repeat. This loses at most a factor $r+1$ and establishes (2). $\square$

The gap test is necessary for this proof. Adjacent length-six factors of **0010011** have edit distance two by deleting the leading zero and appending a one. If free matches must read an earlier position, their minimum cost rises to three even with the option of complementing the source. In fact any two adjacent equal-length windows have ordinary edit distance at most two. The separation requirement on starts accounts for this obstruction.

For binary words and algebraic $K$, a single mark would save at least $k-H$ literals in a bounded number of operations, contradicting the stronger form of (1) for all sufficiently large $k$. This last conclusion is conditional on algebraicity. No such assumption is used in (2) with $\alpha=\log_p q$.

## 4. Reproduction

~~~sh
python3 -B teams/A/test_edits.py
python3 -B dynamics/check_blocks.py
~~~

The first [checker](test_edits.py) reconstructs selected overlapping copies, computes minimum edit costs independently with a strict earlier-position option, and checks small examples of relabelled powers. The second [checker](../../dynamics/check_blocks.py) belongs to the reviewed argument. Finite cases test the parsing and arithmetic, leaving the limiting theorem dependent on the stated Diophantine input.
