# A common arithmetic obstruction for two six-state machines

The symbols 446 and 468 refer to **one-based line numbers** in [mxdys's 515-file](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt) of 29 November 2026. The tables are

| Line | Table |
|---|---|
| 446 | `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` |
| 468 | `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` |

Here `---` executes one final transition to the halt state. Its write and direction are immaterial to this analysis.

## Main result

Starting at either $(m,n)=(1,9)$ or $(4,2)$ consider the following system on positive integer pairs. Halt if $n-m\in\{0,1\}$. Otherwise use

$$
 A(m,n)=(m-n,3n) \quad (m>n),\qquad
 B(m,n)=(3m+1,n-m)\quad (n>m+1).
$$

The first machine has the halting behavior of the first start and the second has that of the second start. We call this guarded system $T$. A **safe** pair is one from which the guarded trajectory continues forever.

**Theorem.** For **every** positive start, no semilinear set of safe pairs can contain the entire trajectory. In fact it cannot even contain every member of an infinite subsequence with bounded gaps along a nonhalting trajectory. Consequently no semilinear inductive invariant certifies safety of either start. The same obstruction holds for the two concrete machines at the checkpoints specified below.

This does **not** decide the two blank-tape orbits. It rules out a method of proof, even if one only asks for an overapproximation consisting of safe instances at relatively frequent checkpoints and does not require the set itself to be inductive.

### 1. Halting points in every compatible cone

Call the two affine maps *unguarded* when used merely as formulas on all integer pairs. Words are written in the order of execution in the proofs below. For a pair of positive reals define its direction by $r=m/(m+n)$. An open cone here means all positive multiples of directions in a nonempty open interval inside $(0,1)$.

**Density lemma.** Let $s$ be any integer pair. Given any positive modulus $M$ and any open cone, there is a complete ray of halting pairs $z_0+jM(t,p)$ for $j=0,1,2,\ldots$ in that cone congruent to $s$ coordinatewise modulo $M$. The direction $(t,p)$ is primitive and positive. All points of that ray follow the same strict nonhalting branches until their first hit on $m=n$.

*Proof.* First construct an arbitrary word prefix $P$ such that the inverse of the **homogeneous** part of $P$ sends all positive output directions into a closed subinterval of the chosen cone. Indeed the inverse branch maps on $[0,1]$ are

$$
 \alpha(r)=\frac{1+2r}{2+r}, \qquad
 \beta(r)=\frac{r}{3-r}.
$$

Their images cover $[0,1]$ and their derivatives have absolute values at most $3/4$. Choosing any interior direction, at each depth we can select a cylinder containing it of length at most $(3/4)^d$. At a sufficiently large depth its entire closure lies in the cone. The inverse of a word in execution order acts on the terminal direction from the last letter back to the first, so subsequent letters preserve this containment.

We claim that, on integer pairs and **ignoring the guards**, any pair can be carried to any prescribed difference modulo $M$ by arbitrarily large positive powers of $B$ alone. Write $m_i$ for the first coordinate and $D_i$ for the first coordinate minus the second. Then
$$m_{i+1}=3m_i+1,\qquad D_{i+1}=D_i+m_{i+1}.$$
Consequently we can prove the claim by strong induction on $M$. It is immediate at modulus 1. For $M>1$, the first coordinate eventually enters a cycle modulo $M$ of length $L\le M$. Take one turn after entry. The increment $J$ of $D$ obeys $2J+L=3(m_{i+L}-m_i)$ by summing the two recurrences. If $L<M$, it follows that $J$ is nonzero modulo $M$. If $L=M$, the cycle visits every residue exactly once. This is impossible for odd $M>1$ because $(M-1)/2$ is a fixed residue. For even $M$ the increment is $0+1+\cdots+(M-1)\equiv M/2\pmod M$, again nonzero.

Let $g=J\bmod M$ with $0<g<M$. Every complete turn in the cycle, from any phase, increases $D$ by $g$ modulo $M$. By induction $D_i$ reaches the target $b$ modulo $g$ arbitrarily late. Choose such a time inside the cyclic regime, say $D_i=b+g w$. Adding enough whole periods, namely any nonnegative number congruent to $-w$ modulo $M$, gives $D\equiv b\pmod M$. This proves the claim. Use it at the unguarded image of $s$ by $P$ to obtain a word $W$ consisting of the prefix $P$ followed by a string of $B$'s whose output difference at $s$ is zero modulo $M$.

Write its integer affine output difference at $(x,y)$ as $p x-t y+c$. Starting at the empty word with $p=t=1$, prepending $A$ sends $(p,t)$ to $(p,p+3t)$ and prepending $B$ to $(3p+t,t)$. Thus $p,t>0$ and both remain 1 modulo 3. They are coprime, since the common divisor of the two entries could only acquire a factor of 3 at each update. By Bézout's identity $p x-t y+c=0$ has integer solutions congruent to $s$ modulo $M$. From any one such solution add $jM(t,p)$ for positive integers $j$.

The linear part of $W$ sends $(t,p)$ to a strictly positive diagonal vector. Indeed the inverse matrices of the linear parts of $A,B$ send $(x,y)$ to $(x+y/3,y/3)$ and $(x/3,y+x/3)$ respectively. Both preserve strict positivity, so the positive preimage of $(1,1)$ is proportional to $(t,p)$ by the preceding difference equation. At each intermediate stage the direction vector is also strictly positive. At an $A$ letter its input first coordinate exceeds its second by the positive output first coordinate. At a $B$ letter its input second exceeds the first by the positive output second coordinate. Consequently for all sufficiently large $j$ the corresponding **affine** inputs have strictly positive coordinates and satisfy the guards $x>y$ or $y>x+1$ as appropriate, at every one of the finitely many letters. The terminal point has equal positive coordinates, and the initial direction tends to a point strictly inside the cone by the choice of $P$. This proves the lemma. $\square$

**Vertical corollary.** For any fixed $m\ge1$, every arithmetic progression $n_0+M\mathbb N$, $M>0$, contains arbitrarily large $n$ for which $(m,n)$ halts. Indeed take $m_0=m$ and choose
$$n=m_k+\sum_{i=0}^{k-1}m_i.$$
The modular claim gives arbitrarily large $k$ putting this expression in the desired residue class, since it equals $m+\sum_{i=1}^k m_i$. After $i<k$ steps the second coordinate is $m_k+\sum_{j=i}^{k-1}m_j>m_i+1$ as $m_k\ge4$, and after $k$ steps it equals $m_k$. This particular construction is formalized in `Vertical.lean`.

The modular argument applies to arbitrary residue classes. It strengthens an initial proof for the two particular seeds. During independent review a prime-power correction argument removed that restriction, and the shorter period proof above then gave a direct formalization.

### 2. An infinite trajectory cannot stay on finitely many rational rays

Suppose an orbit continues indefinitely. The coordinate sum increases by $n$ on $A$ or $m+1$ on $B$, so it tends to infinity. A ray here is a fixed integer offset plus nonnegative multiples of a nonnegative integer vector, not necessarily through the origin.

Suppose finitely many rays cover the orbit after a finite prefix. Assign each orbit point to one such ray and record the transitions between the rays, including the branch. Discard edges used only finitely often by removing a longer prefix. On every remaining edge the linear part of the recorded branch sends the source direction to the target direction. To verify this, subtract two distinct large points realizing that edge in increasing order of the source coordinate sum. The image direction is nonnegative by the guards in the large-pair limit and nonzero by invertibility, so the target multiple is positive.

Write a direction as a primitive pair $(u,v)$. On positive unequal directions the homogeneous image has coordinate sum strictly larger than $u+v$ but at most $2(u+v)$. The gcd of its entries is either 1 or 3, since the initial gcd is 1 and the linear determinant is 3. If $u-v\not\equiv0\pmod3$, the difference keeps its residue, no gcd is removed, and the primitive sum strictly increases. This continues at subsequent positive directions. If $u-v\equiv0\pmod3$, both image entries are multiples of 3, so the primitive sum strictly decreases. No finite directed cycle can stay on positive unequal directions. An equal positive direction leads to an axis and the only possible successor of an axis is the same axis. Therefore an infinite path in this finite graph eventually stays on one axis direction. In the first-axis case $n$ is bounded by the finitely many offsets but must triple forever under $A$. In the other case $m$ is bounded but updates to $3m+1$ forever. Both contradict positivity. This also excludes a finite-ray cover of any bounded-gap subsequence, since taking boundedly many affine images fills the gaps. Such images with a negative direction coordinate contain only finitely many nonnegative points. For an image with nonnegative direction and a possibly negative intercept, take its first nonnegative point as the new origin or discard the image if there is no such point.

### 3. Combining the lemmas

A semilinear set is a finite union of components $b+\sum_i\mathbb N v_i$ with nonnegative integer data. Components whose periods span at most one dimension are contained in single integer rays or singletons. If any remaining component contains a reachable point $s$, choose two independent periods $u,v$. The component contains $s+\mathbb Nu+\mathbb Nv$. Let $M=|\det(u,v)|$. Every integer vector divisible coordinatewise by $M$ is in $\mathbb Zu+\mathbb Zv$ by the adjugate formula. Choose a cone whose closure in the direction interval lies strictly between the two directions of $u,v$. For all sufficiently large points in this cone congruent to $s$ modulo $M$, subtracting $s$ still leaves a point strictly between the rays from the origin. The coefficients in the two-period basis are therefore positive integers. By the density lemma some of these points halt. Such a component cannot be safe.

Hence only finitely many rays and points can contribute to any putative semilinear safety proof. Section 2 contradicts even bounded-gap coverage if the trajectory is infinite. A halting trajectory of course cannot be covered by safe pairs either. $\square$

### 4. A second proof, formalized for inductive certificates

The core Lean result uses the vertical corollary directly. It even covers finite unions of translates of **arbitrary** additive submonoids of $\mathbb N^2$. Assume a nonempty union of that kind is positive, avoids both forbidden diagonals, and is closed under the guarded branches. Those local hypotheses imply safety by induction on any putative finite trace to a forbidden diagonal.

Consider any two periods $(a,b),(c,d)$ of a single component. Suppose $e=ad-bc>0$ after swapping them if necessary. The entire corresponding two-parameter grid from its base is safe. The following moves preserve the existence of such a safe grid.

* If $a>b$ and $c\le d$, shift the base sufficiently far along $(a,b)$ so that its first coordinate exceeds its second. The nonnegative combination $(d-c)(a,b)+(a-b)(c,d)=(e,e)$ gives a full diagonal progression through that base. Applying $A$ puts it on a positive vertical arithmetic progression. This contradicts the vertical corollary.
* If $a>b$ and $c>d$, shift the base so the grid lies on the $A$ side, then apply $A$ to all its points.
* If $a\le b$, the determinant sign implies $c<d$. Shift the base sufficiently far along $(c,d)$ for the entire grid to lie on the $B$ side, then apply $B$ to all its points.

In the latter two moves use the linear part for the periods. The determinant triples, and each period's coordinate sum is multiplied by at most $3/2$. Thus $4(a+b)(c+d)/e$, always at least 4, drops by a factor at most $3/4$ on every such move. An infinite sequence is impossible. This proves $ad=bc$ for every pair of periods, including components with infinitely many generators.

Therefore the whole set lies in a finite union of affine lines and points. Unless the set is finite it contains a full nonconstant arithmetic ray. Invariance and strict growth of the coordinate sum preclude finiteness. Following a sufficiently late tail of such a ray under each branch gives a new ray in the set, with its direction given by the homogeneous branch. For diagonal directions the branch is determined by the base difference. Every resulting ray must be parallel to one of the finitely many lines, since nonparallel lines intersect in at most one point. The primitive-direction argument in Section 2 precludes infinitely many such moves without arriving at an axis. The vertical case contradicts Section 1, while in the horizontal case each move triples the fixed positive second coordinate. A finite union of lines can contain full horizontal rays at only finitely many distinct heights. This is a contradiction.

The Lean development proves the same conclusion without using real directions. Its final statement is `Ternary.no_local_certificate`. It does not assume the unbounded search succeeds or use an axiom excluding nonhalting.

## Machine reductions

The two source checkpoint systems were identified in Google DeepMind's [fixed-arity reductions](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction). The low-level families and checkpoint shapes below are based on those systems. The common two-counter coordinates, the obstruction and our replay proofs are the work of this investigation. No priority claim beyond this source comparison is intended.

For both machines $0^\infty$ is implicit on both sides and $Q{>}$ scans the symbol immediately to its right. Positions are relative to the scanning head. All exponents and parameters in the tables below are nonnegative integers, with a bit $p\in\{0,1\}$. In each table the costs include the last transition if the machine stops. Every listed move is proved as an exact raw transition equality by `Sweeps.lean` and uses only the semantics and the two tables in `Machine.lean`.

### 5. Line 446

Define
$$E_p(a,b,c)=1^{2a+2+p}\,\mathrm E{>}\,1^{2b+2}\,0\,1^{2c+2}.$$
The machine reaches $E_0(4,0,1)$ in 127 steps.

| Before | After | Steps |
|---|---|---|
| $E_p(a,0,0)$ | Halt | $7$ |
| $E_0(a,0,1)$ | $E_1(2,2,a+1)$ | $115+22a$ |
| $E_1(a,0,1)$ | $E_0(1,0,a+3)$ | $52+10a$ |
| $E_p(a,0,d+2)$ | $E_p(1+p,a+3,d)$ | $61+6p+10a+12d$ |
| $E_p(a,b+1,0)$ | $E_{1-p}(a+1+p,0,b)$ | $15+12b$ |
| $E_p(a,b+1,c+1)$ | $E_p(a+3,b,c)$ | $30+12b+12c$ |

At every checkpoint $E_p(a,0,c)$ use coordinates
$$\phi_0(a,c)=(c,a+5),\qquad \phi_1(a,c)=(a+5,c+1).$$
For convenient terminal handling use the extended arithmetic system $T^*$ on nonnegative integer pairs. Stop at $m=0$ or $n\le1$, otherwise apply $A$ for $m\ge n$ and $B$ for $m<n$. For $m\ge1,n\ge2$, before encountering a forbidden diagonal the ordinary map always preserves those lower bounds. The two diagonals lead to a terminal sentinel in one extra $T^*$ update. Hence $T^*$ halts exactly when $T$ does for all ordinary starts of interest.

At $c=0$ both systems stop. At $c=1,p=1$, the third row gives one $A$ update. At $c=1,p=0$, the second row followed by the last two as applicable yields $E_0(7,0,0)$ if $a=0$ and $E_1(8,0,a-1)$ otherwise. The arithmetic trace is $(1,a+5)\to(4,a+4)$ followed by $A$ if $a=0$ or $B$ otherwise. For $c=d+2$, apply the fourth row, then the last row exactly $\min(d,a+3)$ times. If $d\ge a+3$ the result is $E_p(1+p+3(a+3),0,d-a-3)$. Otherwise the fifth row yields $E_{1-p}(2+2p+3d,0,a+2-d)$. Substitution into $\phi$ gives one $T^*$ update in both cases. All costs are finite and positive. This proves the correspondence from start $(1,9)$.

### 6. Line 468

Define
$$K(k,m,f)=1^{2k}\,0\,1^{2m}\,0\,\mathrm D{>}\,1^{f+1}.$$
Write $D_p(a,b)=K(a+1,b+1,2+3p)$. The machine reaches $D_0(2,0)$ in 76 steps.

| Before | After | Steps |
|---|---|---|
| $K(k+1,m+2,f)$ | $K(k,m+1,f+6)$ | $18+12k+12m$ |
| $K(k+1,1,f)$ | $K(0,k+1,f+3)$ | $3$ |
| $K(0,1,f)$ | Halt | $6$ |
| $K(0,2,2j+4)$ | $K(j+4,1,2)$ | $49+10j$ |
| $K(0,2,2j+5)$ | $K(j+3,3,5)$ | $134+22j$ |
| $K(0,v+3,2j+4)$ | $K(v+1,j+4,5)$ | $64+10j+12v$ |
| $K(0,v+3,2j+5)$ | $K(v+1,j+5,2)$ | $68+10j+12v$ |

Use the coordinates
$$\psi_0(a,b)=(a+2,b+2),\qquad \psi_1(a,b)=(b+2,a+3).$$
Beginning at $D_p(a,b)$, contract both counters using the first row exactly $\min(a+1,b)$ times. When $a\ge b$ follow that by the second row. One now has
$$
\begin{cases}
K(0,a-b+1,5+3p+6b), & a\ge b,\\
K(0,b-a,8+3p+6a), & a<b.
\end{cases}
$$
The remaining rows are exhaustive, since the right exponent parameter is always at least 5. Substitution gives

| Condition | Next checkpoint |
|---|---|
| $a\ge b+2$ | $D_p(a-b-2,3b+p+4)$ |
| $a=b+1,p=0$ | $D_1(3b+2,2)$ |
| $a=b+1,p=1$ | $D_0(3b+5,0)$ |
| $a\le b\le a+1$ | Halt |
| $b=a+2,p=0$ | $D_0(3a+5,0)$ |
| $b=a+2,p=1$ | $D_1(3a+5,2)$ |
| $b\ge a+3$ | $D_{1-p}(b-a-3,3a+2p+5)$ |

In the two stopping cases the pair is on a forbidden diagonal. The pairs at the second and sixth rows have $m=n+1$. Their transition is $A$ followed by $B$, namely $(m,n)\to(1,3n)\to(4,3n-1)$. Every other continuing row gives exactly one $T^*$ update under $\psi$. This proves the correspondence from $(4,2)$.

### 7. How the raw rules are proved and what is excluded

The generator searches words in literal bits, symbolic blocks of ones, and fixed control states. Its only unbounded sweep rule transfers a block $(11)^v$ from one side to the other while preserving fixed visible prefixes. Each such transfer has a separate proof by induction on $v$. The base case has zero steps. For the successor case a kernel computation on two additional ones, with arbitrary uninspected tails, proves the exact constant-cost transfer of one block. Compose with the induction hypothesis. All other parts of every raw rule are finite step equalities proved by reduction, sliding a run of ones past literal ones and padding an all-blank tail by zero where necessary. The halted state absorbs subsequent transitions, so a trace ending in a running state never halted midway. For the two halting rows, direct expansion encounters the terminal instruction at the final step. The six and seven step costs can also be read by following the tables from the displayed local patterns.

A nonhalting blank orbit samples $T$ with gaps of one or two arithmetic updates. Suppose a proposed inductive set of safe raw configurations contains the blank and has a semilinear set of parameter values at each indicated checkpoint and each flag. Taking its intersection with those checkpoints, then the affine images $\phi_p$ or $\psi_p$, gives a semilinear set of safe positive pairs covering such a bounded-gap subsequence. Sentinel pairs cannot occur because their concrete checkpoints halt. Sections 1–3 rule this out.

In particular, this excludes a single regular or context-free language of head-relative, finite tape words as a raw forward invariant, including a finite union of these languages. Use the standard representation with the state marker immediately before the scanned bit, trimming external blank zeros. At the indicated checkpoints this gives a fixed concatenation of runs of ones and literal separators. A finite-state annotation distinguishes the runs, including the two runs separated by the state marker on line 446. Intersecting with the regular checkpoint shape, separating the runs by annotation and counting letters gives a semilinear set by the usual closure properties of context-free languages and [Parikh's theorem](https://doi.org/10.1145/321356.321364). The offsets and division by two on the allowed parities may equivalently be implemented by counting one marked symbol per pair during annotation. This corollary concerns a language of complete safe configurations closed under raw steps. It does not exclude richer representations, unbounded gaps between samples, or proofs using auxiliary information outside that language.

The machine-to-arithmetic equivalences and the local semilinear-certificate obstruction are fully formalized. The geometric density, bounded-gap and language extensions above are mathematical proofs, separate from the Lean claims.
