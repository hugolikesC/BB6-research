# A long initial string of ternary ones

A trit at position zero is the units digit. Write
\[
                         2t+1=3^r q,\qquad 3\nmid q,\quad r>0,
\]
and let $l$ and $b_q$ be the numbers of ternary digits of $r$ and $q$ respectively. Thus $t$ begins with $r$ ones from the low end. We analyze the case
\[
                         q\equiv1\pmod3,\qquad 36b_q^2\le r.          \tag{1}
\]
The trit just above the ones is then 0. The estimate applies under the stated cofactor restriction.

**Theorem.** If (1) holds and $r\ge12{,}000{,}000$, the maximum integer inverse depth from the equal diagonal satisfies
\[
                            D_0(t)\le 3r+3.
\]
On the adjacent diagonal, any path longer than $3r+3$ has to begin, in reverse order, with exactly one $B$ followed by $A$.

In particular no hit from either assigned seed on the equal diagonal has (1). For the stated large $r$ this follows already from the short [kernel height bound](Depth.lean), since $t\ge3^{r-1}$ and $83(r-1)>20(3r+3)$. For smaller $r$ the separate [long prefix](RESULT.md#exact-forward-computations) suffices since $b_q\le577$ and $t<3^{12{,}000{,}577}$. In particular a later equal-diagonal hit with $q\equiv1\bmod3$ must have $r<36b_q^2$. A separate argument in §5 excludes every equal-diagonal repeated-one value $t=(3^r-1)/2$ without needing the long run. The adjacent-diagonal exception is genuine in the argument below.

## 1. Low models and a finite bound off the axes

Use $X=4m+2,\ Y=4n$. In this file the letters denote the inverse moves given by
\[
 A:(X+Y/3,Y/3)\quad(3\mid Y),\qquad
 B:(X/3,Y+X/3-2)\quad(3\mid X).
\]
Integer inverse paths from a positive terminal value keep $X\ge2,Y\ge4$, even when a predecessor has $m=0$ or $n=1$. We also apply the same rules to signed pairs called low models. If the actual pair is
\[
                      Z+3^N(a,b),
\]
then the first $N$ integrality tests are identical on the two pairs. At each step decrease $N$ by 1 and multiply the high vector by $P_A(a,b)=(3a+b,b)$ or $P_B(a,b)=(a,a+3b)$. These updates preserve two entries congruent to 1 modulo 3.

Define $f(L)=3L^2+9L+4$. Starting with $0<|X|+|Y|\le3^L$, any path **stopped on first contact with an axis** has at most $f(L)$ moves, counting a possible move onto the axis. Here $L$ is a nonnegative integer.

Indeed write $S=|X|+|Y|$. Each $A$ does not increase $S$. Each $B$ increases it by at most $2-|X|/3$, so a whole $B$ run increases it by at most 1. An increase requires $|X|=3$, after which another $B$ is impossible. Two different adjacent letters send $S$ to at most $2S/3+2$ by substitution. Two consecutive whole runs therefore send $S$ to at most $2S/3+3$, using that the only $B$ run can add at most 1 outside the mixed boundary. A single run from an off-axis pair has length at most $\log_3 S$ since one nonzero coordinate divides by 3 at each step.

After $j$ pairs of runs the size is at most $(2/3)^j3^L+9$. For $0\le j<3L$ each run of the next pair, or a final unpaired run, has length at most $L-\lfloor j/3\rfloor+1$. Indeed $(2/3)^3<1/3$ and $3^u+10<3^{u+2}$ for integers $u\ge1$. After $3L$ pairs the size is at most 10. Among the finitely many off-axis pairs of that size, no path avoiding previous axis contact can take five moves. This last check simply tries both formulas to depth five on every signed pair, as in [ones_check.py](ones_check.py). Summing $6\sum_{u=1}^L(u+1)+4$ proves the bound.

We use a second observation at a special axis. If the actual pair is
\[
                  (1,0)+3^N(a,b),\qquad a\equiv b\equiv1\pmod3,  \tag{2}
\]
it cannot go beyond $N$ more moves. Only $A$ is possible while the exponent is positive, since the low model stays at $(1,0)$. After all $N$ letters the pair modulo 3 is $(2,1)$ if $N=0$, or $(1-b/2,b)=(2,1)\bmod3$ if $N>0$. Neither move is possible. Equivalently use preservation of the high-vector residues.

## 2. The first long run

Suppose a reverse path longer than $3r+3$ exists. The terminal coordinates are $(2\cdot3^r q,2\cdot3^r q+4d-2)$. The first letter must be $B$, and there must be a first $A$ after $j$ such letters with $1\le j\le r$. Exclude the exceptional case $d=1,j=1$ from now on. Put
\[
   h=j+1-2d,\qquad s=r-j,\qquad R=3^s q .
\]
Here $1\le h\le r+1$. Summing the geometric progression of $B$ moves gives the actual pair
\[
                       (2R,\ 3^{r+1}q-R-2h).                      \tag{3}
\]

If $s>0$, the low model $(0,-2h)$ agrees for $s$ moves. The first $A$ makes both components strictly negative, and admissible inverse letters preserve this region. Since $h\le3^l$, the off-axis bound after that move gives
\[
                           s\le1+f(l+1).                          \tag{4}
\]
This also holds at $s=0$. For the excluded case $h=0$ the same step leaves the low model at the origin, which is why that case has been set aside.

For the remaining estimates put
\[
          L_* = b_q+4(l+3)+f(l+4)+4.
\]
All our bounds on the signed model lengths fit in
\[
                       f(L_*)+2(l+3)<r.                           \tag{5}
\]
To verify this, let $C(l)=4(l+3)+f(l+4)+6$. We have $C(l)\le(2/5)\sqrt r$. Square and check at $l=15,r=12{,}000{,}000$ and $l=16,r=3^{15}$, where $C(l)$ is 1,336 and 1,466 respectively. For $l\ge16$, the ratio of successive values of $C(l)^2$ is at most $(17/16)^4<3$ since its coefficients are positive and its degree is four. Now $L_*+2\le(1/6+2/5)\sqrt r=(17/30)\sqrt r$. Thus $f(L_*)<3(L_*+2)^2\le(289/300)r$, and $2(l+3)\le C(l)\le(2/5)\sqrt r$ fits in the remaining slack.

## 3. The first signed model

Use (3) with precision $r+1$, low model $(2R,-R-2h)$ and high vector $(0,q)$. The size of the low model is $3R+2h<3^{L_*}$ by (1) and (4). Its first letter is $A$, so after this letter the high vector has both entries congruent to 1 modulo 3. The model must meet an axis within $f(L_*)$ moves, or the path is too short by (5). Both integral inverse formulas preserve the six residue classes modulo 4 in the set below, which contains the initial pair.
\[
                  (2,1),(2,3),(1,0),(3,0),(3,1),(1,3).
\]
Thus $X=0$ is impossible, and an axis reached must have odd first coordinate.

The only possible first axis is $(u,0)$ with $u>0$. From $X>0,Y<0$, becoming strictly negative in both coordinates would preclude axis contact forever. Becoming strictly positive in both allows first contact only at $(1,0)$ by a $B$ from $(3,1)$. As long as the pair is mixed with $X>0,Y<0$, contact requires $B$ and leaves $X>0$. The possibility $u=1$ has already been excluded by (2) and the assumed path length.

Thus $u\ge3$ and the path remains in $X>0,Y<0$ until this contact. Necessarily
\[
                         R\le4h+9.                                \tag{6}
\]
Indeed after the first $A$ the signed pair is $((5R-2h)/3,-(R+2h)/3)$. If $R>4h+9$, this pair has $X/3>|Y|+2$. Further $A$ letters preserve the strict inequality and the first $B$ would enter the strictly positive quadrant, a contradiction.

By (6) the initial size is at most $14h+27<3^{l+3}$. Along the path to $u\ge3$ the positive coordinate never increases, and each $B$ divides it by 3. The absolute value of the negative coordinate never increases either, since every such $B$ leaves a first coordinate at least 3 and adds at least 1 to $Y$. Each $A$ divides $|Y|$ by 3. Thus the number $e$ of moves to this first axis obeys
\[
                 2\le e\le2(l+3),\qquad 3\le u<3^{l+3}.
\]
The first of these moves is $A$ and the last is $B$.

## 4. The last possible long run

At first axis contact the actual point has the form
\[
             (u,0)+3^N(a,b),\qquad N=r+1-e,
\]
with $a,b>0$ congruent to 1 modulo 3 and $a,b\le4^e q$. Also $4\mid b$ since the actual second coordinate is divisible by 4. The final high-vector update was $P_B$ applied to $(a_0,b_0)$ with both entries congruent to 1 modulo 3. In particular
\[
           c=\frac{2a+b}{6}=\frac{a_0+b_0}{2}\in\mathbb Z,\qquad c\equiv1\pmod3.
\]

There can now be at most $N$ consecutive $A$ letters since the second coordinate has valuation $N$. Let their number be $i$, so the next move must be $B$. Put $s'=N-i$. We have
\[
                            s'\le1+f(l+4).                         \tag{7}
\]
For $s'=0$ this is immediate. Otherwise, at the low level, $B$ from $(u,0)$ gives $(u/3,u/3-2)$. If $u=3$ the result $(1,-1)$ has no continuation. For $u>3$ with $3\mid u$, oddness gives $u\ge9$, and the result is strictly positive of size below $3^{l+4}$. It can only reach axis $(1,0)$, in which case (2) prevents any continuation past the original precision, contrary to our assumed length. If it does not reach that axis in the remaining precision, the off-axis bound yields (7).

Now evaluate the $i$ consecutive $A$ letters exactly and split the actual pair differently. Just **before** the next $B$ it is
\[
             (u-Y/2,Y)+3^{N+1}(c,0),\qquad Y=3^{s'} b.
\]
The signed model has size at most $u+3Y/2<3^{L_*}$ by (1), (7) and $e\le2(l+3)$. Its first entry is odd and nonzero. If positive, the pair is in the strictly positive quadrant. If negative, write $u-Y/2=-3v$ with $v\ge1$ by the required $B$ step. After $B$ the low pair is
\[
                         (-v,\,2u+5v-2).
\]
While $X<0,Y\ge5|X|$, a $B$ preserves these inequalities since $|X|\ge3$ on that branch, and an $A$ enters the strictly positive quadrant. Thus only the axis $(1,0)$ can ever be reached. The new high vector after the forced $B$ is $(c,c)$ with both entries congruent to 1 modulo 3. By (5), $f(L_*)<N+1$. The off-axis bound and (2) now prohibit any path beyond this new precision $N+1$.

In total there are at most
\[
                  j+e+i+N+1\le j+e+2N+1\le3r+3
\]
letters, the desired contradiction. The proof uses integrality on the actual path, with no favourable assumptions about unique inverse branches. It makes no claim for $q\equiv2\bmod3$ or for the exceptional initial $BA$ on the adjacent diagonal.

## 5. The exact repeated-one family for every exponent

For every $r\ge1$, put $t=(3^r-1)/2$. There is a stronger unconditional bound
\[
                         D_0(t)\le3r-2.
\]
On $d=1$ the same bound holds for histories **other than** those beginning $BA$. This statement uses the finite checks below in addition to the argument above, independently of either long seed run.

In §§2–4, for $q=1$ and $r>8290$, reaching the nontrivial axis requires $s\ge3$. Otherwise $R=3^s\le9$ and $h\ge r-3$, so the first $A$ in §3 already makes $X<0$. Consequently the final bound in §4 is at most $3r+3-s-e\le3r-2$. If there is no nontrivial axis, the path has at most $j+r+1\le2r+1\le3r-2$ moves. The proofs use only enough depth to survive this first precision. Thus one can start the contradiction with a path longer than $3r-2$.

To extend (5) down to $r>8290$, use the following cutoff calculation for $q=1$. Let $H$ be an upper endpoint for $r$, and now take $l$ to be the number of ternary digits of $H$. Write $F(X,Y)$ for the maximum number of inverse moves up to first axis or exhaustion. The [cutoff program](ones_cutoff.cpp) uses the following maxima in place of the preliminary bounds on $s,s'$.
\[
 \begin{split}
 s_{\max}&=\max_{3\mid h,\ 3\le h\le H+1} (1+F(-2h/3,-2h/3)),\\
 s'_{\max}&=\max_{u\equiv3\bmod6,\ 3\le u\le14(H+1)+27}
                   (1+F(u/3,u/3-2)).
 \end{split}
\]
The first is valid by the initial $A$ in §2. The second is valid by the first $B$ in §4, since contact with axis $(1,0)$ there cannot lead beyond the required precision, and $u\le14h+27$ by (6) and monotonicity up to that contact. The $s=0$ or $s'=0$ cases are covered automatically. In the first high vector after $e$ moves one can use $a+b\le3^e$ since the column sums of each $P$ are at most 3. Thus (5) holds with
\[
 E=2(l+3),\qquad L=\max(l+4,\ s_{\max}+3,\ E+s'_{\max}+3)
\]
in place of $2(l+3),L_*$ whenever $r>f(L)+E$. These $L$ cover the sizes $3R+2h$ and $u+3Y/2$ in the two signed models. The three successive cutoffs from [ones_cutoff.tsv](ones_cutoff.tsv) are

| $H$ | $s_{\max}$ | $s'_{\max}$ | $f(L)+E$ |
|---:|---:|---:|---:|
| 12,000,000 | 40 | 39 | 18,994 |
| 18,994 | 21 | 31 | 10,642 |
| 10,642 | 21 | 24 | 8,290 |

The program checks every value in both maxima. The signed models start below $2\cdot10^8$ in norm, and each move can increase the norm by at most 1 before axis contact. A guard at 512 moves throws instead of accepting any truncated result.

Finally [ones_check.py](ones_check.py) directly computes every indicated depth for $1\le r\le8290$. The initial path $B^r$ is always available. Enumerate a first $A$ after $j$ letters $B$, skipping $j=1$ only for $d=1$. The only $s=r-j>0$ needing tests have $3\mid h$ and $s\le1+F(-2h/3,-2h/3)$ by §2. A path eliminated this way cannot improve the lower bound $r$ because it fails before $s$ more moves. Include $s=0$ too and require the $A$ congruence from (3). From every surviving first $A$ enumerate all ordinary integer continuations to exhaustion with arbitrary precision. The resulting [check log](ones.log) records the upper bound and the stronger finite observation that the maximum of depth minus $2r$ is 4. We do not extrapolate that latter observation.

The row $r=21$ illustrates why first axis contact does not in itself bound the full path. With $j=17$ the low model after $AB$ in §3 is $(41,0)$ and the actual path still has twenty $A$ steps available. Also (2) fails if both high residues are 2. At $N=1$, $(1,0)+3(5,8)=(16,24)$ has the two-step path $AB$ to $(8,14)$. These checks keep the restrictions on precision and on the leading cofactor explicit.

