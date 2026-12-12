# Ternary constraints on terminal values

An index counts strict moves from either seed. At a hypothetical first hit write the state as $(t,t+d)$ with $t>0$, $d\in\{0,1\}$, and the index as $k$. Use $A$ and $B$ in forward execution order. Backward paths below read letters from last to first. All statements about rational residues use a denominator prime to 3.

## 1. Exactly one lift per backward letter

The integer inverse predecessors, for a pair $(x,y)$, are
$$
 A^{-1}=(x+y/3,y/3)\quad(3\mid y),\qquad
 B^{-1}=((x-1)/3,y+(x-1)/3)\quad(3\mid x-1).
$$
For the machine checkpoints also require that the preimage has first coordinate at least 1 and second coordinate at least 2. This implies the strict guard since the output has first coordinate at least 1 on $A$ and second at least 2 on $B$. Ignoring these lower bounds enlarges the tree and is valid for **exclusions**. For example $(3,3)$ has integer predecessor $(4,1)$, outside the machine domain. Both branches may be available at one vertex.

Fix $d$. After a prescribed reverse word of length $j$, the integer condition on the terminal parameter has the form
$$
 t=r+3^j z,\quad 0\le r<3^j,\qquad
 (\text{preimage})=(x+u z, y+v z),\qquad u,v\equiv1\pmod3.        \tag{1}
$$
At depth zero use $r=0,x=0,y=d,u=v=1$. For $A^{-1}$ the new digit is $c=-y\bmod 3$ and for $B^{-1}$ it is $c=1-x\bmod 3$, each in $\{0,1,2\}$. In either case replace $r$ by $r+c3^j$. Substitute $z=c+3z'$ in the old formula, then apply the indicated inverse. The new $(u,v)$ is $(3u+v,v)$ or $(u,u+3v)$ respectively. This proves existence and uniqueness and supplies the algorithm. Overlap between different words is allowed.

In particular if some $j$ predecessors exist, there are at most $2^j$ possible residues of $t$ modulo $3^j$ per diagonal. This gives an exclusion at every scale and every location of a complete residue interval. For $t<3^j$ the residue is already the exact value. The Lean proof in [Orbit.lean](Orbit.lean) checks the needed uniqueness on legal paths. It checks from both raw tables that $k\ge180$ and $t^4<3^k$. Thus $j=\lceil k/4\rceil$ suffices and the other $k-j$ reverse digits must **all be zero**. If $r$ is known at depth $j$, subsequent inverse steps must work on the actual small integer pair $(x,y)$ in (1), without further lifts by 1 or 2.

Write $D_d(t)$ for the maximum unguarded integer inverse depth from $(t,t+d)$. For $t>0$ it is finite. All predecessors have $x\ge0,y\ge1$, and the integer sum decreases strictly. For these seeds a halt would require
$$
                         3^{D_d(t)} > t^4.                         \tag{2}
$$
This is a seed-independent numerical test of a terminal value. Replacing the exponent 4 by 3 would not give a sufficient universal exclusion. For instance $D_1(229)=17$ and $3^{17}>229^3$. Also $D_0(2187)=27$ with $2187=3^7$, an obstruction to any proposed upper bound of the form $D_d(t)\le c\log_3 t$ for **all** $t\ge2$ with $c<27/7$. The unguarded depth may count boundary points.

## 2. A decision algorithm for every rational ternary pattern

Let a rational target have fixed integer numerators $(X,Y)$ and positive denominator $D$ coprime to 3. Do not reduce the denominator between steps. The reverse maps on the numerator pair are
$$
 (X+Y/3,Y/3)\quad(3\mid Y),\qquad
 ((X-D)/3,Y+(X-D)/3)\quad(3\mid X-D).                              \tag{3}
$$
A terminal pair congruent to this target through $j$ trits admits exactly the same **unguarded** first $j$ reverse words. Each step loses at most one trit of precision, and the tests at each step depend just on the next trit. This argument works for two rational coordinates separately, with no ordering restriction.

**Rational pattern theorem.** It is decidable whether a rational target has unguarded preimages of arbitrary depth. If it does, some backward path reaches $Y=0$, $2X=-D$, or a repeated rational vertex. Otherwise the algorithm returns the exact finite maximum depth. Consequently the length of agreement of a hypothetical terminal pair with any prescribed eventually periodic ternary pattern can be bounded, or a certificate of unbounded local compatibility supplied.

**Proof.** The two exceptional lines allow $A^{-1}$ forever or $B^{-1}$ forever respectively. A cycle can likewise be repeated. Test for these first. We prove that the rest of the graph reached before stopping is finite.

Put $S=|X|+|Y|$. A single $A^{-1}$ never increases $S$. A $B^{-1}$ increases it by at most $(2D-|X|)/3$, hence can grow it only for $|X|<2D$. From that point on in the same run $|X|<2D$ persists, and the nonzero integer $2X+D$ divides by 3 at each step. Thus any pure run increases $S$ by at most
$$
                 C=D(1+\lceil\log_3(5D)\rceil).
$$
For a mixed adjacent pair the linear map has maximum absolute column sum at most $2/3$ and the translation has 1-norm at most $2D/3$. This follows by multiplying the two inverse matrices. For two successive *whole* runs bound the part before the mixed boundary pair by an additive $C$, apply that contraction, then bound the rest by $C$. At the end the size is at most $2S/3+3C$. Pairing off successive runs bounds their endpoint sizes by $\max(S_0,9C)$, and the sizes within them by $\max(S_0,9C)+2C$. The same holds for any final incomplete pair of runs. These are finitely many integer vertices, so searching with cycle detection suffices. An eventually periodic string of trits read least significant first represents a rational with denominator dividing $3^p-1$ for eventual period $p$ by a geometric sum. Conversely the residue transfer just proved tests every finite agreement length. $\square$

**Why the cycle test matters.** Starting at $(-119/104,-15/104)$ the unguarded forward word $AABBAAABA$ returns to the initial point while avoiding both exceptional lines. This is on the adjacent diagonal. The example concerns rational inverse compatibility, not a positive orbit. It refutes the assertion that every infinite backward **path** must reach a fixed or translating axis.

### Computation for purely periodic low trits

For a period $p$ and block $r\in[0,3^p)$ interpreted as a base-3 integer (leading zeroes retained), the repeated block has rational value $-r/(3^p-1)$. Put $D=3^p-1$. With $j=p$ in (1), the rational parameter $z$ equals $-r/D$ itself. For each of the $2^p$ reverse words start the remaining graph search on the pair of numerators $(Dx-ur,Dy-vr)$. A rational target with no word at depth $p$ is already excluded. An infinite path necessarily has a length-$p$ prefix and still has infinite length afterwards, so omitting cycle checks within the first $p$ levels loses no infinite candidate.

[periodic.cpp](periodic.cpp) implements this test for both $d$. The column `cutoff` in [periodic.tsv](periodic.tsv) is a sufficient number of agreeing low trits to force membership in `allowed_r`, provided the history also has at least that length. It is one more than the maximum of $p-1$ and the depths at finite leaves before reaching a detected axis or cycle. It need not be minimal. The entries are indexed by the residue $r$ itself, not a reversal of its decimal digits.

Across periods 1 through 23, **33,554,428** initial inverse words gave **100,735,940** tail calls. There were 232 surviving block entries counting duplicate patterns at different periods and diagonals. All the entries admit an axis continuation. The largest sufficient cutoff is 67 trits. In particular, if the low 67 trits of a hit have period 23, then among the $3^{23}=94,143,178,827$ possible blocks one must have

| Diagonal | $t\bmod 3^{23}$ |
|---|---|
| $d=0$ | $0$, $31,381,059,609$, or $47,071,589,413$ |
| $d=1$ | $47,071,589,413$, $62,762,119,217$, or $94,143,178,826$ |

This is a conditional restriction. It gives no reason to assume that the trits are periodic. The scan uses exact arithmetic, checks oversized tail values and aborts rather than truncating on a depth guard. At a stem, each of $x,y,u,v$ is at most the previous maximum times 4 plus 1, well within signed 64 bits through depth 23. The initial products with $D$ use 128 bits. The tail guard $10^{15}$ on absolute coordinates keeps the intermediate additions and comparisons in range. [check.py](check.py) tests every listed survivor directly and brute-forces the excluded patterns through period 8 without the inverse-word shortcut.

## 3. Nonperiodic low trits also have restrictions

Here a trit at position 0 is the units digit. For $a\ge1$, suppose positions $a$ through $j-1$ of $t$ are all the same trit $e$, with $j\le k$, but some lower trit differs. Then
$$
                        j\le(a+2)(6a+15).                            \tag{4}
$$
The trit can be 0, 1 or 2. In particular a long checked zero extension after a small **positive** residue cannot be arbitrary.

**Proof.** Put $r=t\bmod3^a$, $X=2r-e3^a$, $Y=X+2d$. The actual doubled terminal pair agrees with $(X,Y)$ modulo $3^j$. We are testing (3) with denominator 2. Either $X\ge0,Y\ge1$, or $X\le-2,Y\le-1$. The three potentially exceptional values are $X=0$ on the equal diagonal, $X=-1$ on either, and $X=-2$ on the adjacent diagonal. They require the lower digits to be all 0, 1 or 2 respectively, contrary to hypothesis.

In the first region write $u=X,v=Y$. In the second write $u=-X,v=-Y$. Either way an inverse $A$ gives $(u+v/3,v/3)$, and an inverse $B$ gives $((u\mp2)/3,v+(u\mp2)/3)$ with minus in the first region, plus in the second. Both regions persist by integrality. In the second region the least admissible $u$ on $B$ is 4. In both regions $S=u+v$ is nonincreasing. Each run has length at most $L=\log_3(S_0+1)$ since either $v$ or the positive integer $u+1$ or $u-1$ divides by 3 at each step. For two consecutive different letters in the first region $S'\le 2S/3$. In the second $S'-4\le(2/3)(S-4)$ by direct substitution, and no step is possible there when $S\le4$. Pair the first two runs, then the next two and so on, applying the contraction at their common boundary and monotonicity elsewhere. In the second region the final pair may end at $S'\le4$ (for example from $(u,v)=(4,1)$ by $B^{-1},A^{-1}$). All earlier pairs end at $S'\ge5$. Hence in either region the number of run pairs is at most $1+\log_{3/2}(S_0+1)$ and the total number of runs at most $3+6L$. Since $S_0\le4\cdot 3^a+2$, one has $L\le a+2$. This proves (4). $\square$

### Trailing zeros in the second coordinate

The previous bound deliberately excludes an all-equal low block. A separate restriction treats the case $t+d=3^r q$ with $r>0$, $3\nmid q$. If $b$ is the number of ternary digits of $q$, a hit from either seed must satisfy
$$
 q\ge2,\qquad q\equiv 1+d\pmod3,\qquad
 r\le1+4(b+2)+6(b+2)^2.                                         \tag{5}
$$
In particular $t$ cannot be a power of 3 on the equal diagonal, nor one less on the adjacent diagonal.

**Proof.** Every one of the first $r$ inverse letters is forced to be $A$, since while the second coordinate is a multiple of 3 the first has residue $-d$, not 1. Here $k>2r$ by $t^4<3^k$ and $t\ge3^r-1$ (already $(3^r-1)^2>3^r$ for $r\ge1$). The resulting pair is
$$
 \left(\frac{3^{r+1}-1}{2}q-d,\ q\right).
$$
The machine domain gives $q\ge2$ and the next forced $B^{-1}$ requires $q\equiv1+d\pmod3$. The doubled pair agrees through at least $r$ further trits with $(X,Y)=(-q-2d,2q)$. Thus this small rational model must support at least $r$ inverse steps.

Its first $B^{-1}$ gives $X=-(q+2d+2)/3$, $Y=(5q-2d-2)/3$. For $d=1$ and $q=2,5$ the resulting pairs $(-2,2),(-3,7)$ admit no further integer inverse. Otherwise $q\ge4+4d$, so $X\le-2$ and $Y\ge-3X$. In this region further admissible $B^{-1}$ letters preserve the inequalities: $Y'+3X'=Y+4(X-2)/3\ge(-5X-8)/3\ge0$, and integrality gives $X'\le-2$. Each divides $X+1$ by 3. Thus the initial string of $B^{-1}$ has length at most $\log_3(q+2d-1)$. Throughout it $|X|+Y$ never increases. If an $A^{-1}$ follows it enters $X\ge0,Y>0$ without increasing the norm. Apply the run bound above with $S_0\le3q+2d$ and $L\le b+2$ to the remaining steps, allowing one step for that $A^{-1}$. This proves (5). $\square$

This last argument also applies to any actual suffix with the stated depth and positive-domain assumptions. In an unguarded tree inverse paths reaching $q=1$ must not be used to infer (5).

## 4. Finite search for a counterexample to a sufficient inequality

A proof of $3^{D_d(t)}\le t^4$ for all $t\ge2$ and $d\in\{0,1\}$ would rule out both halts by (2). This is an **open sufficient condition**. It is stronger than needed because it considers integer predecessors of arbitrary starts, even those outside the live machine checkpoints. A counterexample might have no connection to either assigned start.

The exact search [depth.cpp](depth.cpp) gave the following **finite theorem** for every $2\le t<3^{28}=22,876,792,454,961$ on both diagonals.
$$
                       3^{D_d(t)} < t^4 .
$$
[depth.tsv](depth.tsv) records the checks. For a $j$-trit integer $3^{j-1}\le t<3^j$ and $j\ge2$, a potential failure requires $D_d(t)\ge4(j-1)\ge j$. Traverse all $2^j$ inverse words with (1). Only a word whose residue $r$ has exactly $j$ digits can qualify, and its only possible terminal value in the range is $r$. Plug $z=0$ into (1), then recurse on **all** integer inverse predecessors to exhaustion without guard checks. Count the first $j$ letters too. Every path of length at least $j$ is reached in this manner. A value may have multiple such words, so take the maximum. For $j=1$ only $t=2$ matters, and a zero-depth path cannot witness failure.

The maximum column is over paths of depth at least $j$ on the indicated digit interval, with 0 denoting an empty set. The last column lists every pair $t:D_d(t)$ with depth at least $\max(j,4(j-1))$. Across both diagonals the only entries are $2:1$ and $229:17$, both for $d=1$. Direct integer powers handle them. The largest depth anywhere in the range is 76, attained for example at $t=3,671,431,510,494$, $d=0$ and $t=15,085,345,676,624$, $d=1$. The entire upper bound does not rely on a statistical model of inverse words.

To check the numeric ranges, $u,v\le4^j$ by induction and the nonnegative $x,y$ at a stem never exceed $2(3^j-1)+1$ in sum. The latter follows by applying genuine integer inverses to $r,r+d$. The sum cannot increase even at $r=0$. At the $B$ digit expression $x+uc-1$, the subtrahend acts on a nonnegative value congruent to 1 modulo 3, so it cannot underflow. Thus even the exposed input limit $j\le30$ uses unsigned 64-bit values safely. The recursive depth guard throws rather than accepting a truncated tree. [check.py](check.py) recomputes every maximum witness, all near cases, and all 39,362 terminal pairs with $2\le t<3^9$ independently of the word lift.

This finite interval is far smaller than the lower bound for a future hit from the actual seeds. Its purpose is to challenge a proposed **uniform arithmetic inequality** using every integer terminal in range. The unrestricted claim remains unproved.

## 5. A stronger exponent and a seed-specific margin

The preceding criterion has slack. In fact a halt from either seed requires
$$
 t^{83} < 3^{20k}\le 3^{20D_d(t)}.                                \tag{6}
$$
For a proof independent of the long numerical runs, the two 64-step checkpoints are $(22441323,2952480)$ and $(1274217,4917369)$. Direct integer arithmetic gives $H_{64}^{83}<76^{83}3^{20\cdot64}$ for both, and $43^{83}<33^{83}3^{20}$. Iterating the height bound after this checkpoint proves (6), using the earlier lower bound $k\ge180$. In particular for any $j$ with $83j\ge20k$, the last $j$ letters and the diagonal already determine $t$.

The separate finite computation gives the much stronger **additive margin**
$$
                t^{83}3^{c}\ <\ 3^{20k}\ \le\ 3^{20D_d(t)},        \tag{7}
$$
with $c=265321478$ for line 446 and $c=265282629$ for line 468. To check this without constructing huge powers, let $K=67108864$ and let $B$ be the larger bit length of the two counters at index $K$. Then $H_K<76\cdot2^{B+1}$ and $2^{84}<3^{53}$. Thus
$$
 t^{83}<2^{83(B+1)}3^{20(k-K)}
  < 3^{53\lceil83(B+1)/84\rceil+20(k-K)}.
$$
The exponent savings $20K-53\lceil83(B+1)/84\rceil$ give exactly the constants stated. Equivalently any later hit must have
$$
 D_d(t) > 4.15\log_3 t + 13,264,131.
$$
The integer comparison does not require rounding a logarithm. This last consequence uses the replayed finite prefix, whereas the exponent $83/20$ alone needs only small kernel-reducible checkpoints.

## 6. A kernel-checked quadratic depth bound

Write $S=x+y$ for a pair in the unguarded inverse search, with $x\ge0$ and $y\ge1$. If $2S<3^L$, then any inverse path has length **strictly less** than
$$
                            B(L)=3L(L+1)/2.
$$
Here is the argument of [Digits.lean](Digits.lean). A pure $L$-step block would require $3^L\mid y$ on $A$ or $3^L\mid(2x+1)$ on $B$. Both positive quantities are below $3^L$. A mixed block has an adjacent switch and lowers $S$ to at most $2S/3$ since the single moves do not increase $S$ and the mixed two-step inverse has maximum column sum $2/3$ with nonpositive translation. The formal proof packages these three alternatives in **Anc.block**. Thus after three full blocks of length $L$, the new $2S$ is below $(2/3)^3 3^L<3^{L-1}$. Induct using $B(L)=3L+B(L-1)$. At $L=0$ the premise is impossible.

At the terminal $(t,t+d)$ with $0<t<3^a$ and $d\le1$, taking $L=a+2$ gives
$$
                         2D_d(t)<3(a+2)(a+3).                        \tag{8}
$$
The lower-residue lemma **Anc.down** formalizes that subtracting nonnegative multiples of $3^j$ from either coordinate, while keeping both coordinates nonnegative, preserves existence of $j$ unguarded predecessors. Indeed the same inverse letters can be used and the subtracted multiples transform by the nonnegative scaled inverse matrices as the precision drops. At $s=t\bmod3^j>0$ any $j\le D_d(t)$ therefore satisfies $j\le D_d(s)$. Applying (8) to $s<3^a$ gives the internal zero-trit restriction. The inequality still leaves a quadratic versus linear gap to the sufficient hypothesis of **TeamB.sufficient**.

The [separate run argument](runs.md) improves the leading constant in (8) to $3/(8\log_3 2)$ asymptotically. It is a written proof.

The same Lean file checks the first two claims in (5) by a short forward invariant. Every live pair on either path has either $m\equiv1\bmod3$ or
$$
       n=3^{i+1}q,\qquad 3\nmid q,\quad q\ge2,\quad m+q\equiv1\bmod3.
$$
Branch $B$ puts the pair in the first class. Branch $A$ either preserves that class or introduces or extends a string of trailing zeroes in the second coordinate. At a terminal with $3\mid t+d$, the first class is impossible and uniqueness of the power-of-3 decomposition gives (5)'s cofactor and congruence. The longer estimate on $r$ in (5) is a written proof. For the complementary case of long initial strings of ones see [the signed-model proof](ones.md).
