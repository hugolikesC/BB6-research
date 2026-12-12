# A sharper quadratic bound from the lengths of runs

This is a written argument for the same unguarded integer inverse depth $D_d(t)$ used in [Depth.lean](Depth.lean). It sharpens the leading constant in the [kernel-checked bound](inverse.md#6-a-kernel-checked-quadratic-depth-bound).

**Theorem.** Uniformly for the two stopping diagonals, as $t$ tends to infinity,
$$
             D_d(t)\ \le\ \left(\frac{3}{8\log_3 2}+o(1)\right)
                         (\log_3 t)^2 .
$$
The constant is about 0.5944. The earlier quadratic bound has leading constant 1.5. A linear bound with a suitable constant would be sufficient for the two specific starts. This argument still leaves that gap.

Here is the main idea. At the end of a long run, one counter has a large power of 3 as a factor. Two such powers on opposite sides of a short intervening word give a strong divisibility test on the smaller quantities. It usually forces a loss in the lengths of three consecutive runs. An exact equality can defeat the test. The price of this equality is additional growth of the counter sum or a severe restriction on the next equality. The proof below accounts for both effects.

## 1. Working in forward order

Read any finite integer inverse path in forward order. Every pair on it has $m\ge0,n\ge1$. We allow the boundary inputs produced by the integer inverse, so $A$ may have $m=n$ and $B$ may have $n=m+1$. Use
$$
              X=2m+1,\quad Y=2n,\quad F=X+Y.
$$
Thus $X$ is odd and $Y$ is even, both positive. The forward rules are
$$
 A:(X,Y)\longmapsto (X-Y,3Y),\qquad
 B:(X,Y)\longmapsto (3X,Y-X+1).
$$
The rule is forced by the larger of $X,Y$, and $F$ increases strictly.

Write $L=\log_3 F_{\rm end}$ and $M=\lceil\sqrt L\rceil$. A run is a maximal consecutive string of one letter on the given finite path, including possible initial or terminal runs. There are $O(L)$ runs. In fact, in the original $m,n$ coordinates the sum never increases under an inverse letter and decreases by a factor at most $2/3$ under any mixed pair. Apply this at the common boundary of the first two runs, then of the next two, and so on. The sum at the start of the forward path is at least 1.

Mark every run of length $r\ge M$. All other runs together cost $O(L^{3/2})$ letters. Index the marked runs in order. Use $e=0$ on $A$, $e=1$ on $B$, and write $P,c$ for the initial major and minor coordinates of a marked run. The order is $(X,Y)$ on $A$ and $(Y,X)$ on $B$. At the end of that run in the same order the coordinates are
$$
 U=P-(Z-c)/2+er,\qquad Z=3^r c.                                     \tag{1}
$$
In particular $r\le L$ and $F=P+c=U+(Z+c)/2-er$. For $r\ge3$ one has $F\ge Z/3$, as $2r\le3^{r-1}c$. Thus $c/F\le3^{1-M}$. The quantities $P,Z,F$ are all large, and $e r/F=o(1)$ uniformly. When another marked run follows, the letter immediately following this run is the opposite one, so $U\le Z$ and $Z/F$ is bounded away from zero.

The gap $g$ after a marked run counts all letters strictly between it and the next marked run. A prime denotes the start of that next run in its own order. We only use gap formulas if a next run exists. All errors $o(1)$ below are uniform as $L\to\infty$. Equivalently, a claimed exclusion for large $L$ can be checked on an arbitrary sequence of counterexamples with $L\to\infty$, passing to subsequences of finitely many discrete choices.

## 2. Growth across a gap

The following table gives the limiting lower bounds on $F'/F$.

| Gap | Lower bound up to $o(1)$ |
|---|---:|
| 0 or 1 | 2 |
| At least 2 | 3 |
| At least 3 | $18/5$ |
| Tending to infinity | 4 |

For $g=0$ we have $c'=U,\ P'=Z$. For $g\ge1$, just after the first opposite letter the sum is $2U+Z+1-e$, so at least $2F-c$. These formulas give the first bound since $c/F,c'/F'=o(1)$.

For $g\ge2$ invert the last $s=g-1$ letters, omitting the first opposite letter. The homogeneous inverse numerators are
$$
 P_A(x,y)=(3x+y,y),\qquad P_B(x,y)=(x,x+3y)
$$
with denominator 3 per letter. Their column sums are at most 3 and the affine translations in the inverse are nonpositive. The major-axis unit vector of the next run is taken by the first inverse numerator to $(1,1)$, since the last intervening letter expands that major coordinate. Thereafter the sum is at most $(3^s+1)/2$ after $s$ factors. Indeed both entries are at least 1 and a numerator sends a sum $S$ to at most $3S-1$. Thus
$$
         2F-c\le \frac{1+3^{-s}}2 P' + c' .
$$
This gives all the other entries.

We shall need a precise description when $g\ge2$ and the limiting growth is strictly below 4. Then $s$ stays bounded. Pass to a fixed intervening word. After the last $s$ inverse numerators the major-axis vector must have sum strictly greater than $3^s/2$. This is possible only for
$$
            (x,y)=((T-1)/2,1)\quad\text{or}\quad(1,(T-1)/2),
            \qquad T=3^s.                                            \tag{2}
$$
In fact, once the two entries are unequal, the first choice expanding the smaller one at step $j\ge3$ gives sum $3^{j-1}+2\le3^j/2$. The normalized sum cannot recover. Until such a choice the displayed forms follow by induction.

Use the coordinate order of the preceding marked run. Undoing the remaining first opposite letter takes $(x,y)$ to $(x/3,y+x/3)$ in the homogeneous inverse. From (1) we get
$$
             \frac{Z}{P}\longrightarrow
             \frac{2(x+3y)}{3(x+y)}
             \ \in\
             \left\{\frac{2(T+5)}{3(T+1)},\frac{2(3T-1)}{3(T+1)}\right\}.      \tag{3}
$$
Here and in other fixed-gap limits the neglected translation is bounded for each fixed word, and the minor coordinate of the next marked run is $o(F')$.

## 3. A divisibility test within a group

Group the marked runs by joining neighbors with gap 0 or 1. Within a group use $\delta_i=g_i\in\{0,1\}$ on an internal gap and put $R_i=3^{\delta_i}Z_i$. If $\delta_i=0$, $P_{i+1}=Z_i,\ c_{i+1}=U_i$. If $\delta_i=1$,
$$
            c_{i+1}=Z_i-U_i+1-e_i,\qquad P_{i+1}=3U_i.
$$
In particular the limits of $(P_{i+1}/Z_i,Z_i/P_i)$ are $(1,2)$ and $(3,2/3)$ respectively. Both types have limiting growth 2.

At an interior index $i$ of a group, write $l=\delta_{i-1}$ and $v=\delta_i$. Substitution gives the exact integer equation
$$
 R_i-2R_{i-1}
  =(1-6l)c_i+6l(1-e_i)+2e_i r_i
           +2(2v-1)c_{i+1}-2v(1-e_i).                               \tag{4}
$$
The left side is divisible by $3^{\min(r_{i-1},r_i)}$. Suppose all three marked outputs have $Z_j\le3^b$, with $b\le L+O(M)$. If the left side is nonzero, its magnitude is at most
$C L\,3^{b-\min(r_i,r_{i+1})}$ for an absolute constant $C$ since $c_j=Z_j/3^{r_j}$. Thus
$$
        \min(r_{i-1},r_i)+\min(r_i,r_{i+1})\le b+O(\log L).            \tag{5}
$$
An exact zero in (4) will be called an equality. We next locate all the places where it might occur.

## 4. The exceptional equalities

An equality forces $Z_i$ even, hence $e_i=0$ and $c_i$ even. In (4) the two off-diagonal possibilities $(l,v)=(0,1),(1,0)$ cannot give zero since $c_i\ge2$ and $c_{i+1}>0$. Only the following cases remain.
$$
 \begin{array}{c|c|c}
 (l,v)& c_{i+1}& Z_{i+1}/Z_i\\ \hline
 (0,0)& c_i/2 & 3^d/2\\
 (1,1)& (5c_i-4)/2 & 3^d(5/2-2/c_i)
 \end{array}
 \qquad d=r_{i+1}-r_i.                                                \tag{6}
$$
In the second row the next marked run is again $A$, hence $c_{i+1}$ is even and $4\mid c_i$. Its multiplier $5/2-2/c_i$ lies in $\{2\}\cup[9/4,5/2)$.

**Equality before a further internal gap.** Suppose the gap after $i+1$ is also 0 or 1. In the first row of (6) the limiting ratio must be 2 or $2/3$ by §3. Neither is a power of 3 divided by 2. In the second row it must be 6 or 2. Only $c_i=4$ is possible. Moreover the ratio must be exactly 6 or 2 as appropriate. This follows by discreteness of the powers near the indicated constants and the gap between 2 and $9/4$. The next center is then also an equality by the definition of $R$. Applying (6) again forces
$$
      c_i=4,\quad c_{i+1}=8,\quad c_{i+2}=18,\quad
      \delta_{i-1}=\delta_i=\delta_{i+1}=1,\quad Z_{i+1}=2Z_i.         \tag{7}
$$

These two equalities must be the only two interior centers of their group. Indeed, any additional center on the right would require $c_{i+1}=4$ by the same argument. If an additional center exists on the left, $Z_i=2Z_{i-1}$ gives $c_{i-1}=2\cdot3^h$ for an integer $h\ge0$. Since $e_{i-1}=0$ and $\delta_{i-1}=1$, the right side of (4) at that center is
$$
        (1-6l')c_{i-1}+6l'+6,\qquad l'=\delta_{i-2}.
$$
For $h=0,1$ the four possible values are $8,12,2,-18$. For $h\ge2$ they are nonzero modulo 9. None is divisible by 27, contradicting the left side. Thus (7) occurs only in a group of length four. Otherwise the only possible equality is at the last interior center.

**Growth following an equality at the last interior center.** If another group follows, the gap after $i+1$ has length at least two. Its growth is at least $4-o(1)$. For a contradiction suppose there is a sequence of such gaps with growth tending to a number below 4. Use (3) at $i+1$. In the first row of (6) the ratio $Z_{i+1}/Z_i$ tends to one of the two numbers in (3), since $P_{i+1}=Z_i$. The only possible value $3^d/2$ in the range is $3/2$. Equating this to either value in (3) gives $T=11/5$ or $13/3$, impossible.

In the second row $P_{i+1}/Z_i\to3$. The required ratio in (6) must tend to
$$
             2+8/(T+1)\qquad\text{or}\qquad6-8/(T+1).
$$
For $T=3,9,27$ the possibilities are $4$ or $14/5,26/5$ or $16/7,40/7$, respectively. The only candidate in $\{2,6\}\cup[9/4,5/2]\cup[27/4,15/2]$ is $16/7$, which would require $c_i=28/3$. It cannot be a limit either since the only accumulation point of $5/2-2/c_i$ is $5/2$. For $T\ge81$ the two numbers are strictly between 2 and $9/4$ and strictly between $5/2$ and 6 respectively. This proves the growth assertion.

In the two-equality case (7) there is a larger cost. Put $j=i+2$. Then $P_j=3Z_{j-1}-51$ and $Z_j/Z_{j-1}=(18/8)3^{r_j-r_{j-1}}$. At the end of this run, $0<U_j\le Z_j$ by existence of the next letter. From (1) the limiting ratio $Z_j/P_j$ is between $2/3$ and 2, so $r_j=r_{j-1}$ for all sufficiently large $L$. In units of $Z_{j-1}/8$, $F_j$ tends to 24 and the state $(U_j,Z_j)$ tends to $(15,18)$. The next seven homogeneous moves give
$$
 (15,18)\to(45,3)\to(42,9)\to(33,27)\to(6,81)
               \to(18,75)\to(54,57)\to(162,3).
$$
All coordinates are positive and all choices strict. No marked run can start at any of the first seven points since their normalized minor coordinates are bounded away from zero. As a following group exists, these seven moves must occur, and the growth to its first marked run is at least $165/24-o(1)$.

## 5. A two-letter gap after a group of two

One additional test is useful for a short group. Suppose the gaps on three successive links are $l,2,v$ with $l,v\in\{0,1\}$. At the center $i$ just before the two-letter gap, (5) still holds.

To see this, undo the ordering of the two possible gap words. The first letter is opposite to $e_i$. If the second is also opposite, the next minor is $c'=Z_i-4U_i+2(1-e_i)$, otherwise $c'=4U_i-Z_i+2e_i-1$. Thus
$$
       3Z_i=4P_i+2c_i+4e_i r_i+
       \begin{cases}
           -2(1-e_i)+c' &\text{two opposite letters},\\
           -1+2e_i-c' &\text{opposite then original}.
       \end{cases}                                                    \tag{8}
$$
Here $P_i=3^l Z_{i-1}+3l(1-e_i)-3l c_i$. If $3Z_i-4\cdot3^l Z_{i-1}\ne0$, the same divisibility and size proof as in (4) gives (5).

Otherwise $4\mid c_i$ and $e_i=0$. Positivity in (8) leaves only $c'=2c_i-1$ when $l=0$ or $c'=10(c_i-1)$ when $l=1$. Since $c'/F'\to0$, either gap word gives $U_i/Z_i\to1/4$ and $P'/Z_i\to9/4$. The next gap $v$ being 0 or 1 therefore gives $Z'/Z_i$ tending to $9/2$ or $3/2$. But this ratio is an integral power of 3 times $c'/c_i$, which lies in $[7/4,2)$ or $[15/2,10)$. Even the closed endpoints give no possibility. This proves the extra test.

## 6. Summing the losses in a bin

Partition the values of $\log_3 F$ into bins of width $M$ with positive upper endpoints $b=M,2M,\dots$. Assign a marked run to the bin containing its starting value. In each nonempty bin set aside the last marked run, leaving it available as a successor. Every retained $Z_i$ is at most $3^b$ since the sum increases and the next marked run still starts in the bin. Use the grouping of §3 on the retained list. At the very end of this list a final group may have been cut off.

Use $B=b-C_1\log_3(L+2)$ for a fixed sufficiently large $C_1$ covering both instances of (5). For large $L$ we have $B>0$. Define
$$
     h_i=\min(1,(b-r_i)/B),\qquad 0\le h_i\le1,\qquad r_i\le b-Bh_i.
$$
Each nonexceptional center in (5) satisfies
$$
              \max(h_{i-1},h_i)+\max(h_i,h_{i+1})\ge1 .               \tag{9}
$$

**Summation lemma.** On $n+2$ consecutive indices with (9) at all $n\ge1$ interior centers, the sum of the $h$'s is at least $(n+1)/4$.

For the proof, choose a common $\theta$ uniformly between 0 and $1/2$. Round $h$ to 0 below $\theta$, to 1 above $1-\theta$, and to $1/2$ otherwise. This preserves (9) because rounding is monotone and commutes with the complement $h\mapsto1-h$. Each rounded entry has expectation $h$. Summing (9) on the rounded entries and bounding each maximum by a sum gives $4\sum h_i\ge n$ for these entries. Equality is impossible. It would require zero at the two leftmost positions since their coefficients in the upper bound are less than 4. The first center would then require the third entry to equal 1. If it is an endpoint its coefficient is also too small, and if it is a center its own inequality is strict. Thus by half-integrality the sum is at least $(n+1)/4$. Taking expectations proves the lemma.

For a group of $q$ retained marks write $W=\sum(1-h_i)$ and charge each mark its link to the next mark, including the link out of the group. We claim the bound for a bin
$$
       \sum W \ \le\ \tfrac34\sum_{\text{retained }i}
                   \log_2(F_{i+1}/F_i)+o(1)\cdot\#\{\text{retained}\}+O(1).  \tag{10}
$$
Here the $o(1)$ is uniform. The $O(1)$ permits the last group to lack a charged external gap and any one preceding short group to lack a usable neighbor.

Here are the details of the accounting. Each internal link contributes $1-o(1)$ to the sum of logarithms. An external gap of length at least 2 contributes at least $\log_2 3-o(1)$, and one of length at least 3 contributes at least $\log_2(18/5)-o(1)$. We suppress those vanishing errors in the comparisons.

* For $q=1$, or $q\ge3$ with no equality, $W\le(3q+1)/4$ by the lemma (directly for $q=1$). The available amount $\tfrac34(q-1+\log_2 3)$ exceeds this by more than $1/8$.
* With only a final equality, the external growth is at least 4 by §4. For $q\ge4$ apply the lemma at $q-3$ centers to obtain $W\le(3q+2)/4$. This leaves at least $1/4$ from $\tfrac34(q-1+2)$. For $q=3$ use $W\le3$, exactly the available amount.
* With two equalities, $q=4$ and the external growth is at least $165/24$. Thus the available amount exceeds $4+1/8$.
* For $q=2$ followed by a gap of at least 3, the available amount exceeds $2+1/8$ because $\tfrac34(1+\log_2(18/5))>2+1/8$. With a two-letter gap it is at least $\tfrac34(1+\log_2 3)>2-1/8$. We only need further accounting in this latter case if the sum of the two $h_i$ is below $1/8$.

In that last case look at the very next group. A singleton has the spare $1/8$ already. Otherwise (9) holds by §5 at the last mark of the deficient group, so the first $h$ of the next group is at least $7/8$. That group has the necessary spare $1/8$ even in the $q=2$ and $q=3$ cases. No group needs to pay for more than one preceding group and no deficient group can be asked to pay. For a final cut-off group, the argument of §§3–4 still bounds the number and locations of its internal equalities. We can give it a fictitious external contribution of 3 at bounded cost. This proves (10).

## 7. From the bins to the theorem

Within a bin, $r_i\le b(1-h_i)+O(\log L)$ on the retained marks. Apply (10), multiply by $b$, and sum. There are $O(L)$ marks, each $b=O(L)$, and $O(\sqrt L)$ bins. The uniform errors contribute $o(L^2)$, including the set-aside marks, the unmarked letters and the endpoints of bins. With $s_i=\log_3 F_i$ we get
$$
   \sum_i r_i \ \le\
       \frac{3}{4\log_3 2}\sum_{\text{retained }i}
                            b_i(s_{i+1}-s_i)+o(L^2).
$$
The intervals $[s_i,s_{i+1}]$ have disjoint interiors in $[0,L]$ and $b_i\le s_i+M$. Therefore the weighted sum is at most $L^2/2+ML$. Finally $F_{\rm end}=4t+2d+1$, so $L=\log_3 t+O(1)$. This proves the claimed bound on every inverse path. $\square$

## Checks and scope

[runs_check.py](runs_check.py) checks the exact run equations, short integer trajectories, the possible small equalities, the numerical inequalities used in the charging argument and the rounded summation lemma. See [runs.log](runs.log). These finite checks complement the written asymptotic proof. The proof does not assume typical branch frequencies, and its $o(1)$ term does not provide a usable numerical cutoff for either assigned start.
