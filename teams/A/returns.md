# How often can a trajectory return to an affine line?

Use the positive-pair map of [the 446 and 468 obstruction](../../deciders/ternary/obstruction.md). Letter A sends $(x,y)$ to $(x-y,3y)$ if $x>y$. Letter B sends it to $(3x+1,y-x)$ if $y>x+1$. The two remaining diagonals stop. Time counts arithmetic steps.

**Theorem.** For a fixed finite union $S$ of real affine lines, the number of visits to $S$ in any $N\ge1$ consecutive points of a positive trajectory is

$$
 O_S\left(\sqrt{\frac{N}{\ln(2+N)}}\right).
$$

The bound is uniform in the start and in the location of the block, including on finite trajectories up to their stops. On a line of positive rational direction whose homogeneous trajectory never reaches equality, the bound is $O_S(N^{1/3})$. There is no safety hypothesis on the lines.

The theorem applies to every **safe semilinear set**, including the more general translates of additive submonoids in [the earlier square-root bound](rays.md). The strict halting rays there imply that such a set lies on finitely many lines. It applies also to the two safe checkpoint families there, since the sampling step is at most two in arithmetic time. No bound in elapsed tape transitions is asserted.

The difficult case is a return to a fixed value of the smaller counter. The key is a comparison of six such visits. If they make too few switches, the leading terms force a particular pattern of intervening short words. At the lower powers of 3 that pattern has a nonzero drift. The use of primitive inverse images and separate leading and lower terms was suggested by [Team B's argument for sparse automata](../B/automatic-sparse.md#4-transfer-to-the-next-tie). The proof here works on individual orbit segments and needs no automaton or closure.

## 1. Directions away from a tie

Write $S_t=x_t+y_t$ in this section. The sum increases, and the first letter of every switch multiplies it by at least $6/5$. Indeed before AB we have $x<4y$ and before BA we have $y\le4x$. A run of length $l$ triples a tracked positive coordinate at least $l$ times. It follows that
$$
 t\le(1+\log_{6/5} S_t)\log_3 S_t .
 \tag{1}
$$
These observations hold also for the homogeneous system on integer vectors, with B replaced by $(x,y)\mapsto(3x,y-x)$, B allowed for $y>x$, and a stop at equality.

A line with at most one positive lattice point needs no argument. Two such points give a rational direction. A strictly negative slope gives finitely many points in the positive quadrant. On a line of positive slope write the positive lattice points as $p+jv$, $j\ge0$, with $p,v$ positive integral and $v$ primitive. The [return determinant argument](rays.md#a-quantitative-return-bound) for this single line uses no safety and gives, for any return after $l$ steps,
$$
 j\le C_{p,v}3^l .
 \tag{2}
$$

Suppose the homogeneous trajectory from $v$ never reaches equality. From $p+jv$ for large $j$ the first $h=\lfloor(\log_3 j)/2\rfloor$ letters agree with the homogeneous ones. In fact at step $i\le h$ the actual vector equals $jv_i$ plus an error of sup norm at most $(\|p\|_\infty+1)3^i$, by the single-step matrix norm. The two positive coordinates and the nonzero absolute difference of the integral $v_i$ are all at least 1. Hence the dominating term gives the correct strict branch, including the extra one in the guard for B. No return occurs sooner than $h$ by (2).

By (1) the homogeneous sum at $h$ is at least $\exp(c\sqrt h)$ for some $c>0$ and large $h$. Consequently between successive visits the logarithm $s$ of the actual sum increases by at least $c'\sqrt s$ for large $s$. Its square root therefore increases by at least a positive constant, by expanding $(\sqrt s+c'/3)^2$. The finitely many smaller points occur at most once each. After $j$ visits in a block the log sum is thus $\gg_{p,v}j^2$ for large $j$, and (2) bounds the next time gap below by a constant times $j^2$. Summing gives the cube-root bound.

If the homogeneous direction instead reaches equality after a fixed number of steps, every sufficiently large point on the line follows that prefix. At the resulting tie of **leading** coordinates the actual difference is constant. Either the trajectory stops, or one further step fixes one actual coordinate at a positive constant. This reduces the problem to horizontal and vertical lines at a fixed time offset. A bounded number of initial points on the line and at most one terminal visit can be ignored.

## 2. A separation of run lengths

Use the centered positive integers
$$
 X=2x+1,\qquad Y=2y .
$$
The two letters now act as $(X-Y,3Y)$ and $(3X,Y-X+1)$. For an A run take $(H,P)=(X,Y)$ at its start. For a B run use $(H,P)=(Y,X)$. Thus $P$ is the coordinate about to grow. With $r$ letters and $b=0$ for A or $b=1$ for B, the output in the **same order** is
$$
 (H-3^rP/2+P/2+br,\ 3^rP).
 \tag{3}
$$

Consider six distinct starts of runs of one fixed letter with one fixed value $P=F$. Take the segment from the first of these starts through the end of the sixth selected run, including all intervening runs. Every run here is maximal and finite, since a positive starting coordinate cannot keep tripling while the other keeps decreasing. Write $R$ for the total number of runs in the segment, $M=X+Y$ at its beginning, and $s=\log_3 M$.

The sum increases. Each run increases it by a factor less than 4. For A this follows from positivity in (3). For B we also have $r\le Y/2$ at the start because each B reduces $y$ by at least 1. Substitution in (3) gives the claimed bound. Thus each run length is at most $s+2R$. At the end of each selected run the other letter is next, or the system has stopped. The new sum is then at most $2\cdot3^r F+1$, including both stops. In particular
$$
 3^r F\ge M/3\qquad\text{on every selected run}.
 \tag{4}
$$

**Six-visit lemma.** Put
$$
 B_0=10+R+\lceil\log_3(s+1)\rceil+\lceil\log_3(3F)\rceil .
$$
Then $11^R B_0>s/10$. In particular $R\gg_F\ln s$ for large $s$.

Suppose to the contrary that $11^R B_0\le s/10$. Sort all the run lengths increasingly. Starting with $W=0$, include the next length among the short runs and add it to $W$ while it is less than $10(B_0+W)$. Stop at the first length that fails this test. At each addition $B_0+W$ grows by a factor less than 11. At the end
$$
 B_0+W\le s/10,\qquad d=10(B_0+W).
$$
All other runs are long, of length at least $d$, and $W$ is the **sum** of all short lengths. All six selected runs are long by (4). We now restore the original order.

## 3. Transfer across a long run

Index just the long runs in chronological order. Between long runs $j$ and $j+1$ lies a possibly empty word $T_j$ of length $w_j$ consisting of short runs. Write $r_j$ for the long length. Define $H_j,P_j$ at its start as in (3). At every long start
$$
 P_j\le M4^R3^{-d},\qquad
 E=M4^R3^{-d}+W+s+2R+1.
$$

Use coordinates ordered for run $j$, calling its letter A for the homogeneous calculation. If it was B this just interchanges the two axes and the homogeneous letters. For the linear part $L$ of $T_j$, let
$$
 (a_j,t_j)^t=3^{w_j}L^{-1}e_{\rm next},\qquad K_j=2a_j+t_j ,
$$
where $e_{\rm next}$ is the unit vector along the dominant coordinate $H_{j+1}$ in this order. Prepending one homogeneous letter acts on this vector by
$$
 D_A(a,t)=(3a+t,t),\qquad D_B(a,t)=(a,a+3t).
$$
In particular $a_j+t_j\le3^{w_j}$. If the short word is empty then $(a_j,t_j)=(0,1)$ since the next long run has opposite type. Otherwise its last letter is opposite to the next run, so that prepending the last letter first gives $(1,1)$.

Each unscaled inverse linear letter has column sums at most 1 and nonnegative entries. Undoing the affine translation costs at most 1 in the sum norm per letter, also when the coordinates have been exchanged. Hence at the output of (3) the vector differs from $3^{-w_j}H_{j+1}(a_j,t_j)$ in sum norm by at most $P_{j+1}+w_j$. The second coordinate and the first plus half the second give
$$
 \left|H_{j+1}-3^{r_j+w_j}P_j/t_j\right|\le3^{w_j}E,\qquad
 \left|H_j-\frac{K_j}{2\cdot3^{w_j}}H_{j+1}\right|\le2E .
 \tag{5}
$$
The multiplying factor in the second estimate is at most 1.

Let $i<i'$ be two successive **selected** long indices, with another long run after $i'$. Put $l=i'-i$ and $w=\sum_{j=i+1}^{i'}w_j$. Compare the first estimate at $i$ and $i'$ by iterating the second for $i+1$ through $i'$. The error before clearing denominators is at most $(2\cdot3^W+2R)E$. Multiplying by $2^l3^w t_i t_{i'}\le2^R3^{2W}$ gives
$$
 \left| F\left(2^l 3^{r_i+w_i+w} t_{i'}
   -3^{r_{i'}+w_{i'}}t_i\prod_{j=i+1}^{i'}K_j\right)\right|
 \le 3^{3R+3W}E < M/3 .
 \tag{6}
$$
For the first inequality use $(2+2R)2^R\le3^{3R}$. For the second, $W+s+2R+1\le3^{B_0}$, $4^R\le3^{2R}$, and
$$
 3^{3R+3W}E/M\le3^{5R+3W-d}+3^{3R+3W+B_0-s}<1/3
$$
by the choices of $d,B_0$ and the assumed separation. The left side of (6) is a multiple of $F3^{\min(r_i,r_{i'})}\ge M/3$. Thus it is **zero**.

## 4. The only possible intermediate pattern

Let $G_j$ be $K_j$ with its factors of 3 removed. We record the restrictions imposed by the short word.

* For $w_j=0$ or $1$ we have $G_j=t_j=1$.
* For $w_j\ge2$ the short word begins with B in the chosen order. Before prepending that first letter, the vector $(a,t)$ is obtained from $(1,1)$ by $w_j-2$ updates $D_A,D_B$. It is positive, primitive, and both entries are $1\bmod3$. This follows inductively since the matrices have determinant 3. Now $a_j=a$, $t_j=a+3t$, $K_j=3(a+t)$, so $G_j=a+t$. In particular $3\nmid t_j$ and $\gcd(G_j,t_j)\mid2$. The latter follows by subtracting $a+t$ from $a+3t$.
* Also $4\nmid G_j$. Indeed throughout the updates either both entries are congruent and odd modulo 4, or one is zero modulo 4 and the other is odd. Each of the two updates preserves this alternative. Since the sum increases strictly after $(1,1)$, the case $G_j=2$ occurs exactly for $w_j=2$, and then $t_j=4$.

Removing the powers of 3 from the equality in (6) gives
$$
 2^l t_{i'}= t_i\prod_{j=i+1}^{i'}G_j .
 \tag{7}
$$
The odd part of $G_{i'}$ divides $t_{i'}$ and is coprime to it. Thus $G_{i'}$ is 1 or 2, and $t_{i'}$ is 1 or 4 respectively. If $t_i=1$, neither outcome is possible. For $t_{i'}=1$ the last factor on the right is 1, giving at most $l-1$ factors of 2 in total. For $t_{i'}=4$ the left requires $l+2$, while the right supplies at most $l$.

Label the six selected runs in order from 1 to 6. Equation (7) is available from 1 to 2, 2 to 3, 3 to 4, and 4 to 5, since run 6 supplies the required later long run. The values of $t$ at selected runs 2, 3 and 4 must all be 4. From 2 to 3 and from 3 to 4 the product in (7) must be exactly $2^l$. Each factor contributes at most one power of 2, so each is 2. This includes the outgoing word of selected run 2 by $t=4$ there and the preceding equation. Consequently all short words between long runs from selected run 2 through selected run 4 have length 2.

In actual letters, after a long A run the short word must therefore be BA, followed by a long B run. After a long B it must be AB, followed by a long A. There is at least one complete pair of long runs between successive selected starts of the same type in this part of the segment.

## 5. Lower terms contradict the pattern

Work modulo $3^d$. Division by 2 and 4 is well defined. At a long A start write $U=X+Y/2$. A long A run sends the pair to $(U,0)$ by (3). The two single letters BA then give $(4U-1,3-3U)$. At a long B start write $V=Y+X/2$. A long B run of length $b$ sends the pair to $(0,V+b)$. The two single letters AB then give $(-3(V+b),4(V+b)+1)$. All these statements are congruences.

Thus from one long A start to the next, the intermediate B length $b$ gives
$$
 V=5/2-U,\qquad U'=1/2-(V+b)=U-b-2 .
$$
From one long B start to the next the corresponding update is $V'=V+b+2$. Moreover at any selected A start reached by this pattern, the fixed $Y=F$ implies $U=(3-F)/4$. At a selected B start reached by it, the fixed $X=F$ implies $V=(9-F)/4$.

Both selected starts 3 and 4 have been reached by this pattern. Their fixed values therefore force
$$
 \sum (b+2)\equiv0\pmod{3^d}
$$
over the complete pairs between them. The sum is positive and at most $R(s+2R+2)<3^d$ by the bounds in §2. This contradiction proves the six-visit lemma. Finally, $R\le(\ln s)/(2\ln 11)$ would give $11^R B_0=O_F(\sqrt s\ln s)\le s/10$ for large $s$, proving its logarithmic consequence. $\square$

## 6. Counting the visits

Fix the letter and the value $F$. Within the block write $i_1<i_2<\cdots$ for the selected starts, and $z_j=\log_3 S_{i_j}$ for the logarithm of the original, uncentered sum. Between consecutive starts there are at least two switches. Therefore $z_j\gg j$ for large $j$ uniformly in the block. Between $i_j$ and $i_{j+5}$ there are $R-1$ switches in the notation of §2. All their first letters occur before $i_{j+5}$. The lemma gives
$$
 z_{j+5}-z_j\ge(R-1)\log_3(6/5)\gg_F\ln j .
$$
Summing along each residue class of $j$ modulo 5 gives $z_j\gg_F j\ln j$ for large $j$. By (4), $i_{j+1}-i_j\ge z_j-\log_3(3F)$. If there are $h$ starts, summation gives $N\gg_F h^2\ln h$ for large $h$. This implies the asserted estimate, splitting at $h=N^{1/4}$ if necessary.

A visit to $y=f$ has next letter A except at finitely many possible points with $x\le f$, each seen at most once. If it is $q$ steps into its A run, then $3^q\mid 2f$, and the run started with $P=2f/3^q$. There are only finitely many such shifts. Similarly a visit to $x=f$ has next letter B except at finitely many points with $y\le f+1$, and its run started with $P=(2f+1)/3^q$. The run might start before the block, which only extends the count by a bounded length. This proves the estimate for both axes and completes the proof for all the lines of §1. $\square$

## 7. Finite checks and limitations

Run [test_returns.py](test_returns.py) with Python 3 and assertions enabled.

~~~sh
python3 -B teams/A/test_returns.py
~~~

The tests check short-word inverse matrices and normal arithmetic, enumerate the divisibility alternatives in (7), and compare traces of the two long-run transfers against independent iteration. They check transfer errors on finite trajectories and the separation inequalities on synthetic length lists. The largest number of same-type starts at the same small coordinate found in the trajectory sample was three. The sample did not exercise a full six-visit instance. The integer tests for (7) look up distinct products in a finite set and report both the number of candidates this covers and the number of actual lookups. The proof of (6) and the asymptotic count require the argument above. The logarithmic improvement excludes some increasingly sparse samplings. It gives neither a finite bound on all visits nor a classification of the two starts.
