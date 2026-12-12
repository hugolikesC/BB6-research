# How many small starts can hit a diagonal within a logarithmic window?

Let $N_k(X)$ count positive integer pairs $m+n\le X$ whose guarded trajectory first reaches $(t,t+d)$ for some $t>0$, $d\in\{0,1\}$ after exactly $k$ strict moves. This note concerns **both counters varying**. It does not imply a probability estimate for either fixed machine.

**Theorem.** Put $s=97/200$, $\lambda=12955/10000$. Uniformly for $X\ge2$, $k\ge0$,
$$
 N_k(X)\ll (X+k)\left(\frac2{\sqrt 6}\right)^k+(X+k)^s\lambda^k.       \tag{1}
$$
In particular
$$
 \sum_{k\le 6\log_3 X} N_k(X)=O(X^{1.9}),\qquad
 \sum_{k\le 6.4\log_3 X} N_k(X)=O(X^{1.994}).
$$
Each window is bounded by a constant times a power strictly below the quadratic number of starts. The theorem uses the finite, exact integer inequalities in [branching.cpp](branching.cpp), reproducible by an independent [checker](verify_weights.py).

## 1. A direction weight and a sum over unrestricted words

Use the integer matrices for inverse moves, with the denominator 3 stripped off,
$$
 P_A=\begin{pmatrix}3&1\\0&1\end{pmatrix},
 \qquad P_B=\begin{pmatrix}1&0\\1&3\end{pmatrix}.
$$
Here every word is in **backward execution order**, so $P_{AB}=P_B P_A$. Put $q=(1,1)^t$ and $U_w=\|P_w q\|_1$. For a word of length $k$ with a genuine trajectory from a counted start, the inverse real formula gives
$$
           U_w t\le (X+k)3^k.                                      \tag{2}
$$
Indeed the linear inverses $P_i/3$ have nonnegative entries and column sums at most 1. Each inverse translation has 1-norm at most $2/3$. The linear contribution of the terminal offset $(0,d)$ is nonnegative. Hence $m+n\ge U_w t/3^k-2k/3$.

Let $c_1,c_2$ be the column sums of $P_w$. The image of all nonnegative directions under $P_w$ has length $3^k/(c_1 c_2)$ in coordinate $x/(x+y)$ by the determinant formula for the two normalized columns. These intervals partition $[0,1]$ up to endpoints as $w$ runs over all words of fixed length: the two one-step images are the two halves, and the two direction maps are increasing. The order convention simply permutes the complete list of compositions. Since $U_w=c_1+c_2\ge2\sqrt{c_1c_2}$, for $0<\sigma\le 2$, concavity of $z^{\sigma/2}$ gives
$$
 \sum_{|w|=k} U_w^{-\sigma}
 \le 2^{-\sigma}\,3^{-k\sigma/2}\,2^{k(1-\sigma/2)}
 =2^{-\sigma}\left(\frac2{6^{\sigma/2}}\right)^k.                \tag{3}
$$

## 2. A weighted bound for continuations of a specified integer endpoint

Start with *any* integer pair $z$ and a nonnegative vector $v$ of sum 1. Sum over reverse words $w$ of length $l$ admitting integer inverse steps from $z$, without positive guards. We prove
$$
 \sum_w \left(\frac{3^l}{\|P_w v\|_1}\right)^s\ll\lambda^l.      \tag{4}
$$
This permits all the multiplicities of the inverse relation. Simply counting the words or assuming uniqueness of the inverse would lose information.

Write $r=v_1$. A step $A$ multiplies the summand by $(3/(2+r))^s$ and updates $r$ to $(1+2r)/(2+r)$. A step $B$ instead uses $(3/(3-r))^s$ and $r/(3-r)$. Products telescope to the weight in (4). For any fixed collection of words the sum is convex as a function of the input $r$ since each summand is a positive constant times the negative $s$-power of a positive affine form. It suffices to bound such sums at $r=0,1/2,1$ and linearly interpolate above the two intervening intervals. We interpolate the actual sum, so the bounding weights themselves do not need a convexity hypothesis.

### The finite graph

Set $N=3^7=2187,M=3N$. A pair is active if it admits seven successive unguarded integer inverses. This depends only on its two residues modulo $N$, by the one-trit precision loss per inverse. Record a state by
$$
        (D,V)=((x-y)\bmod M, y\bmod N).
$$
Retain only active states. From a recorded state, choose one of the three lifts $y=V+iN$, $x=(D+y)\bmod M$ for $i=0,1,2$. The chosen lift determines which inverse letters work and both of their next recorded states. Indeed the new signed difference is $x$ on $A^{-1}$ and $-y$ on $B^{-1}$, and the second coordinate is respectively $y/3$ and $y+(x-1)/3$, taken modulo $N$. Retain a child only if active. This finite graph relaxes later choices of unseen digits. The two contributions from a single lift must be **added** together.

The generator constructs all active residues forward starting with the unique pair modulo 1. For a current modulus $k_0$, lift $x,y$ separately by multiples of $k_0$ modulo $3k_0$ and apply a forward branch. On $A$ the second output residue is fixed and the first has three choices differing by $k_0$. On $B$ the first is fixed and the second has three such choices. This produces precisely the images of the two enlarged residue sets. Induction gives 192,439 active pairs modulo $N$ and 577,317 states after keeping the extra digit of $D$.

### The integer certificate

For each state $z$ use three positive integer weights $f_z(0),f_z(1),f_z(2)$ at grid directions $0,1/2,1$. An absent child gives zero. For **each** lift let $x_i$ and $y_i$ denote the $i$-th weights of its $A,B$ children. Define
$$
   Q=10^6,\quad A_*=1217319,\quad B_*=1092454,\quad C=1295500.
$$
The exact certificate consists of the inequalities
$$
\begin{aligned}
 A_* x_1 + Q y_0 &\le C f_z(0),\\
 B_*(2x_1+3x_2+3y_0+2y_1)&\le5 C f_z(1),\\
 Q x_2 + A_* y_1&\le C f_z(2).
\end{aligned}                                                     \tag{5}
$$
Here $A_*/Q\ge(3/2)^s$, $B_*/Q\ge(6/5)^s$, and $C/Q=\lambda$. The middle line uses the directions $4/5$ and $1/5$ at a midpoint step. Raising to power 200 verifies the rational upper roundings. These inequalities are for all three possible lifts separately or equivalently their coordinatewise maxima.

For a fixed integer endpoint, the convex finite sum for paths of length $l$ staying active is at most $\lambda^l f_z(i)$ at each grid point. Induct on $l$ starting with $1\le f_z(i)$. At a grid point split according to the true lift and the next inverse letter. Interpolate the shorter sums as necessary and apply (5). At a general direction, interpolate once more. Dropping the last seven letters of an arbitrary legal inverse word leaves a path through active states, including its final vertex. The omitted subtree contributes a factor bounded by $(2(3/2)^s)^7$. This also covers lengths less than seven. As the largest $f$ is an absolute constant, (4) follows.

### Verification and arithmetic ranges

[branching.cpp](branching.cpp) obtains a candidate by scaled integer iteration and verifies (5) in a final pass, checking the maximum over lifts. Its output [branching.log](branching.log) records success at iteration 220, with weights ranging from 1,144,385 to 67,056,737 and minimum slack 479,680,000 after scaling all three lines by $5Q$ in the interpolation formulation. The iteration rate is irrelevant once (5) holds. Each weight is checked to fit an unsigned 32-bit word. Even the largest possible intermediate product or sum in (5) after scaling is at most $13\cdot10^6(2^{32}-1)$, within signed 64 bits. Indices are below $M N+1$ and fit signed 32 bits.

[verify_weights.py](verify_weights.py) does not trust this iteration or the generated graph. For each of 128 words of length seven it starts instead from $(j,0)$ for $0\le j<N$ and computes the actual forward images. These exhaust that word's output residues. To see this, varying the input first coordinate by 1 changes output difference by a unit modulo 3, since both linear parts preserve the difference modulo 3. Thus every output difference modulo $N$ is attained. Two output pairs with the same difference modulo $N$ differ by $(a,a)$ modulo $N$. Applying the word's scaled inverse gives $P_w q\,a\equiv0\pmod N$, because the translations cancel and the factor on the input is $N$. Both entries of $P_w q$ are 1 modulo 3, hence $a\equiv0\pmod N$. The checker uses this independently enumerated active set and the actual integer inverse formulas, and tests all three inequalities for **every** lift. The binary file holds consecutive unsigned little-endian triples in lexicographic $(D,V)$ order, after one zero triple.

## 3. Splitting at the trit length

Fix one diagonal and $k$. First consider $t\ge3^k$. Each length-$k$ word gives one residue modulo $3^k$ by the [inverse-word lemma](inverse.md). Each residue fixes at most one input for each choice of $t$. Among $t\ge3^k$ and at most the bound from (2), there are at most $(X+k)/U_w$ choices since the $a$-th one is at least $a3^k$. Sum with (3) at $\sigma=1$.

For $t<3^k$ let $j$ be its number of trits, so $1\le j\le k$ and $3^{j-1}\le t<3^j$. For each length-$j$ backward prefix $v$, (1) of [inverse.md](inverse.md) fixes **at most one** $t$ and hence one intermediate integer pair. Let $w$ be the remaining $l=k-j$ backward letters. A contributing word obeys, by (2),
$$
  1\le (3(X+k))^s U_v^{-s}
  \left(\frac{3^l}{\|P_w (P_v q/U_v)\|_1}\right)^s.
$$
Sum the final factor over all integer continuations using (4). Then sum $U_v^{-s}$ using (3). The total for these trit lengths is bounded by
$$
 O\left((X+k)^s\sum_{j=1}^k (2/6^{s/2})^j\lambda^{k-j}\right)
   =O((X+k)^s\lambda^k).
$$
Indeed $(2/6^{s/2})^{400}=2^{400}/6^{97}<\lambda^{400}$. Summing over the two diagonals proves (1).

Finally $\lambda^{140}<3^{33}$ by integer comparison. Up to $c\log_3 X$ the geometric sums give $O(X+X^{s+33c/140})$, yielding the claimed exponents at $c=6$ and $32/5$. Both this and the weight comparisons are exact integer tests in the independent checker. The result concerns a window growing with the starting box. It says nothing about the total density of eventual halters beyond that window or the fate of the two particular seeds.
