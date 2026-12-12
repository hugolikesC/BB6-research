# A complete live component must intersect a halting ray

This note supplies the dense case of [the ternary automaton obstruction](automatic.md). The main point is to allow state changes that depend on the **entire** digit string, including transitions that merge automaton states. The cone and congruence lemma alone does not handle that situation.

**Lemma.** Suppose a deterministic automaton on paired ternary digits has a reachable strongly connected component containing an accepting state, with every digit transition staying inside the component. Then its accepted pairs include a positive point that eventually hits $m=n$ under the strict guarded map.

In fact the lemma allows any fixed access prefix into the component. No assumption about inductivity is needed here.

## 1. Blocking and the family of lines

Group a fixed number of trits into one digit of base $b=3^l$ so that the transition for the all-zero digit is idempotent on the component. This is possible by finiteness of the powers of a single transformation. The grouped graph splits into closed strongly connected components. Indeed a grouped path from $q$ to $r$ of trit length divisible by $l$ can be followed by any original return path and then $l-1$ repeats of the resulting round trip, giving a return of length divisible by $l$. Choose a grouped component $Q$ containing an accepting state. Choose a trit prefix $P$ of positive integer pair value (both coordinates positive) reaching a state $q\in Q$, allowing further digits after the original access prefix. This is possible by first appending a pair of positive digits in the original complete component and then navigating to the designated state. The length of $P$ need not be a multiple of $l$.

Words act on the right. Write $[X]$ for the paired base-$b$ digits of $X\in\mathbb N^2$, padded to common length, and $[X]_k$ for a prescribed length $k$ whenever both entries are less than $b^k$. Identify a word with its transformation on $Q$ when acting on states or subsets of states. Denote the value of a word by $\operatorname{val}$. A **reset** in this proof means a word of *minimum image size* among all words acting on $Q$. Its image need not be a singleton. Every word containing a reset is a reset. All words act injectively on the image of a reset, and any reset maps each minimum image bijectively onto its own image. These facts follow from minimality of the size.

Fix a base-$b$ word $S$ which contains a reset and takes $q$ to an accepting state. Put
\[
             z_*=\operatorname{val}(PS),\qquad M=(b-1)b^{|S|},
\]
where in $PS$ the length of $S$ is counted in base-$b$ digits, so $z_*=b^{|S|}\operatorname{val}(P)+\operatorname{val}(S)$.

We will use a sequence of lines with primitive positive integer direction vectors $v_n=(t_n,p_n)$ such that

1. $t_n,p_n$ are units modulo 3. The slopes $\alpha_n=p_n/t_n$ converge in the reals to an irrational $\alpha>0$ and in $\mathbb Z_3$ to a 3-adic irrational $\beta$. Here irrational means outside $\mathbb Q$.
2. For all sufficiently large $n$ some word beginning with $P$ represents a positive multiple of $v_n$ (the remaining digits come in whole base-$b$ blocks).
3. On each line there is a positive pair $Z_n$ congruent to $z_*$ in both entries modulo $M$. The entire ray $Z_n+j v_n$ for sufficiently large $j$ follows a strict word to its first hit on $m=n$.

Here are details of their construction. Pick a real direction strictly within the cone of the open rectangle $\operatorname{val}(P)+(0,1)^2$. Choose an infinite homogeneous branch address in this cone with the two irrationality properties. Indeed the real inverse maps on directions give nested intervals with disjoint interiors at each depth and diameter at most $(3/4)^k$. We can first fix a finite prefix whose full interval is in the cone. The corresponding direction vectors for finite words are obtained from $(1,1)$ by prepending letters with
\[
       P_A(x,y)=(3x+y,y),\qquad P_B(x,y)=(x,x+3y).
\]
Their entries remain 1 modulo 3 and coprime since the determinants are 3. On the slope $s=y/x\equiv1\bmod3$ the two maps are $s/(3+s)$ and $1+3s$. They send this ball into the distinct classes 7 and 4 modulo 9, respectively, and multiply 3-adic distances by $1/3$. The two limit maps from infinite addresses have at most two preimages of any real direction and at most one preimage of any 3-adic slope. Removing countably many addresses leaves the required choice. The real cone condition gives property 2 by taking sufficiently large place shifts, since a long dilate of the rectangle cuts a segment of length tending to infinity on the given ray.

For the $n$-th line, take a long prefix of the chosen address and append enough $B$ letters to make the output difference at $z_*$ zero modulo $M$. This uses the unguarded modular steering lemma in [the shared proof, §1](../../deciders/ternary/obstruction.md). The longer suffix does not affect either slope limit. The output equation has the form $p_n x-t_n y+\gamma_n=0$. Coprimality gives an integer solution congruent to $z_*$ by adding multiples of $M$ to the input coordinates. One may then shift by a large multiple of $M v_n$. All sufficiently far points are genuine strict halters because the homogeneous direction has positive coordinates at every stage, including the equal terminal coordinates. This is the construction of the shared cone lemma. We can take both coordinates of $Z_n$ arbitrarily large.

The rest of the proof establishes the finite-state assertion allowing us to meet one of these rays with the given automaton.

## 2. States reached by multiples

Call a word a multiple at $n$ if its value is a nonnegative integer multiple of $v_n$. Concatenation preserves this property. At every sufficiently large $n$ there is a reset which is a multiple. In fact there is a positive integer pair $r$ whose digit word $R$ is a reset and
\[
         F(r)\in I,\qquad F(x,y)=\alpha x-y,\qquad I=(-\alpha,1).
\]
To find it, prescribe any reset as a suffix and choose the preceding digits by density of $\alpha x-y$ for nonnegative integers $x,y$ with both large. This density follows from the elementary irrational rotation argument of §4. If needed take $R$ nonempty. For large $n$ the corresponding strict condition holds with $\alpha_n$ and $I_n=(-\alpha_n,1)$.

More generally a nonnegative high pair $X$ with $F_n(X)\in I_n$, where $F_n(x,y)=\alpha_n x-y$, can be completed by a low word of any sufficiently large length $k$ to make a multiple at $n$. We need $p_n u-t_n v=-b^k(p_n X_1-t_n X_2)$ with $0\le u,v<b^k$. The strict strip condition means that the corresponding line crosses the interior of the square. Its intersection has length a positive constant times $b^k$, and the lattice solutions exist by coprimality and are spaced by $v_n$. Moreover two high pairs with the same $F_n$ can use the very same low word.

Apply this to $r$. Append another zero digit to the resulting multiple and then take a positive power so that its transformation $E_n$ is idempotent. This reset ends in a zero. Pass to a subsequence with common transformation $E$, and write $Q_0=QE$. The zero digit fixes $Q_0$ pointwise. On $Q_0$ the transformations $w E$ for multiples $w$ at $n$ form a permutation group, by closure under multiplication and finiteness. In forming products use the actual multiple representing $E$ at that $n$. Pass to a further subsequence with a common orbit partition $\mathcal C$ of $Q_0$. For $C\in\mathcal C$,
\[
                 C w E=C\qquad(w\text{ a multiple at }n).           \tag{1}
\]
Each member of $C$ can be reached from any other by one such $wE$.

Let $\mathcal A$ be the finite collection of subsets $C w$ of $Q$, for $C\in\mathcal C$ and arbitrary words $w$. All these subsets lie inside minimum images. We will show that the action on the classes
\[
                 A\sim A'\quad\Longleftrightarrow\quad AE=A'E,
                         \qquad A,A'\in\mathcal A                 \tag{2}
\]
is a permutation action depending only on the two coordinate residues of the word modulo $b-1$. This is the step that prevents an extra obstruction from the digit history.

## 3. A comparison along a strip

Keep $R,r$ from §2 and put $B_0=b^{|R|}$. For $X\in\mathbb Z^2$ put
\[
    c(X)=F(B_0 X+r),\qquad \pi(X)=X_2-\beta X_1\in\mathbb Z_3.
\]
The second map also acts on all of $\mathbb Z_3^2$. For $c(X)\in I$ and $C\in\mathcal C$ we define a subset $\psi_C(X)$ of $QR$.

For large $n$ we have $F_n(B_0 X+r)\in I_n$. Add any multiple of $v_n$ to $X$ to get a nonnegative $X'$ and form $C[X']R$. This does not depend on the chosen multiple. Indeed $B_0 X'+r$ has the same $F_n$ as before. Complete two such high words by a common low word $w$ as in §2. Both subsets become $C$ after $wE$ by (1), and $wE$ is injective on $QR$. Padding $[X']$ by zeroes also makes no difference. Take a diagonal subsequence in $n$ on which these subsets stabilize for every $X,C$ in question, and use the stabilized subset for $\psi_C(X)$. For $X\ge0$ this is just $C[X]R$. The extension to negative offsets avoids any one-sided boundary issue with the strip.

We need a comparison for changing the high vector by a fixed $d\in\mathbb Z^2$. Given $z\in\mathbb Z_3^2$, write $U=z\bmod b^k$ with entries in $[0,b^k)$. Suppose that $U+d$ is in the same square and that $[U]_k,[U+d]_k$ have a common leading part containing a reset. Call this an admissible comparison. There is a permutation $D_d(z)$ of $QR$ carrying
\[
                a[U]_k R\quad\text{to}\quad a[U+d]_k R              \tag{3}
\]
for every $a\in Q$. Indeed, after the common reset the two remaining maps are bijections between minimum images. This yields the same permutation for every longer lift since all higher digits are unchanged and the common reset erases dependence on the previous image. It is locally constant where defined, and $D_{-d}(z+d)$ is its inverse. The same notation denotes the action on subsets.

If $c(X),c(X+d)\in I$ and $\pi(z)=\pi(X)$, then for every admissible comparison
\[
                  \psi_C(X+d)=\psi_C(X)D_d(z).                     \tag{4}
\]
In fact choose a sufficiently large $n$ in the stabilizing subsequence with $\alpha_n\equiv\beta\bmod b^k$ 3-adically. We may add an arbitrarily large multiple of $v_n$ to $X$ to prescribe the two low entries $U$, since $t_n$ is a unit and the second entry is then forced by $\pi(z)=\pi(X)$ modulo $b^k$. Adding $d$ gives the same higher digits and changes the low entries to $U+d$. Formula (3) now applies. This argument uses the rational lines for the comparison at every finite precision.

## 4. Constancy in the real coordinate and finite 3-adic precision

Two elementary density facts will be useful.

* The pairs $(c(X),\pi(X))$ with $X\in\mathbb Z^2$ and $c(X)\in I$ are dense in $I\times\mathbb Z_3$. Indeed we can prescribe both entries modulo any power of $b$ to get the desired residue of $\pi$, then use real density of $\alpha x-y$. For the latter, pigeonholing fractional parts of $j\alpha$ gives nonzero signed steps modulo 1 of arbitrarily small size, whose multiples approximate every fractional part. One can start arbitrarily far along the positive orbit, and then choose $y$ large as well.
* For each $h\in\mathbb Z_3$ and fixed $d$, there is a $z$ with $\pi(z)=h$ admitting (3). In the square of side $b^k$ take the points $(x,(\beta x+h)\bmod b^k)$ for $0\le x<b^k$. After dividing by $b^k$ their averages at any fixed nonzero integer frequency $(i,j)$ vanish for all sufficiently large $k$, by the geometric sum and $i+j\beta\ne0$ in $\mathbb Z_3$. Thus they meet any fixed open rectangle for large $k$, as follows for example from the trigonometric polynomial in [§2 of the main proof](automatic.md#2-forcing-every-digit-block). Take a rectangle strictly inside the cell specifying a fixed leading reset word. Adding $d$ then keeps both pairs inside the same cell. Lift $x$ to $\mathbb Z_3$ and set the other coordinate to $\beta x+h$.

For $(a,h)\in I\times\mathbb Z_3$ let $\mathcal Q(a,h)$ consist of all subsets that occur over this point in the closure of
\[
             (c(X),\pi(X),\psi_C(X)),\qquad c(X)\in I,\ C\in\mathcal C.
\]
It is nonempty, the possible labels being finite and the projection dense. For a shift $d$ write $\delta_d=B_0 F(d)$. Whenever $a,a+\delta_d\in I$, for any admissible $z$ with $\pi(z)=h$ we have
\[
          \mathcal Q(a+\delta_d,h+\pi(d))=\mathcal Q(a,h)D_d(z).     \tag{5}
\]
For the forward inclusion on images apply (4) along a sequence for a label, replacing $z$ by a nearby lift over each projected residue with the same low $k$ digits. The reverse follows with $-d$. In particular the size of the fiber is unchanged by these translations. Its size is upper semicontinuous, since each label occurs on a closed subset and there are finitely many labels. The translations of any interior point ending inside the strip are dense there, by the first density fact applied to the differences. Thus a point of maximum size has translates dense in the whole strip and the size is constant. A closed graph with finitely many labels and constant cardinality is locally constant. The connectedness of $I$ gives
\[
                    \mathcal Q(a,h)=\mathcal Q(h).
\]
By compactness of $\mathbb Z_3$ the right side depends only on $h$ modulo a fixed power of $b$.

There is one additional precision statement. For each $d$ with $|\delta_d|<|I|$ and each $J\in\mathcal Q(h)$, the value
\[
                       J D_d(z),\qquad \pi(z)=h,                    \tag{6}
\]
is independent of the admissible lift $z$. Choose $a,a+\delta_d\in I$ and approximate $(a,h,J)$ by the same sequence of triples in the closure argument. Any two admissible lifts give the very same labels $\psi_C(X+d)$ by (4), proving equality. Moreover (6) depends, for fixed $d$, only on $J$ and $h\bmod b^{k_d}$ for some uniform $k_d$. One admissible comparison for $h$ works with the same permutation on a neighborhood of $h$ by keeping its low digits, and finitely many such neighborhoods cover $\mathbb Z_3$. On each corresponding fiber the rule is a restriction of a permutation, so is injective on labels.

## 5. Moving low digits without and with a carry

Choose a finite list of integer shifts $d$ with both entries positive and $|\delta_d|<|I|$ generating $\mathbb Z^2$ using signed sums. To see this for either unit vector $e$, take $m$ large and choose $m-1$ identical positive shifts whose $F$ value approximates $F(e)/m$ with error less than $|I|/(3mB_0)$. They can be taken arbitrarily large in both entries. The difference of their sum and $e$ is another positive shift of the required small $F$ value, by taking $m$ sufficiently large. Use both signs of the chosen list from now on.

First we extend the set of labels we can use. For every nonnegative integer pair $X$ and every $C\in\mathcal C$,
\[
                          C[X]R\in\mathcal Q(\pi(X)).               \tag{7}
\]
This no longer requires the strip condition. It holds at zero since $c(0)=F(r)\in I$. Walk from zero to $X$ with the chosen shifts, keeping all partial sums nonnegative by taking the positive terms first. At a partial sum $Y$ take a fixed large block length $k$ holding all partial sums. Precede $[Y]_k$ by a word representing the reset $E$. The two vectors encoded before and after the shift have a common leading reset and give an admissible comparison. To apply (5) at $h=\pi(Y)$ one must account for the high reset's contribution to $\pi$. This contribution is zero modulo $b^k$. Take $k$ larger than the uniform precision for the fibers in (5). The actual encoded vector therefore has the same fiber as $Y$, and likewise after the shift. Since $CE=C$, the compared labels are exactly $C[Y]R$ and $C[Y+d]R$. Equation (5) applies on some pair of real centers for the shift, regardless of the current partial sum. This proves (7).

For a large fixed $k$ put $H=b^k$, and for $U\in[0,H)^2\cap\mathbb Z^2$ let $T_U=[U]_k R$. The comparison rule of (6) gives the following useful identity. For a chosen shift $d$, define $U'$ and the carry $e$ by $U+d=U'+H e$ with $U'$ in the square. There is an injective rule on the relevant labels, depending on $U,d$ but independent of $C,X$, taking
\[
                 C[X]T_U\quad\longmapsto\quad C[X+e]T_{U'}         \tag{8}
\]
whenever $X,X+e$ are nonnegative. Indeed (7) puts the first label over $\pi(HX+U)$, whose low $k$ digits depend only on $U$. Choose $k$ above the fiber and comparison precisions for the finite list of shifts. As in the proof of (7), use an additional high reset $E$ in front of padded $[X]$ and $[X+e]$ to obtain an actual admissible comparison (3). The low digits still specify the same rule (6). The reset fixes $C$ and is common to both. This proves (8), including the case of carries.

**Without a carry.** If $e=0$, then by injectivity in (8) the equivalence relations on $\mathcal A$ obtained by testing equality after $T_U$ and $T_{U+d}$ are identical. All $U$ a fixed distance from the four edges have the same equivalence relation. Indeed represent each signed coordinate unit move by a fixed finite walk of the chosen shifts, with bounded excursion $D_0$. Any grid path in the inner square at distance at least $D_0$ from the edges can be followed by these walks in the larger square. Take $D_0$ at least 1. In fact equality after **any** reset $T$ gives the same equivalence relation as (2). To compare two fixed resets choose $k$ sufficiently large that both can begin a length-$k$ word with remaining digits chosen near the middle of the remaining interval in both coordinates. The resulting two values are in the inner square, even if a leading coordinate is all zeroes or all maximal digits. Their $T_U$ tests are equivalent to testing the respective leading resets alone, since subsequent words are injective on a minimum image. Compare in particular with $E$.

Consequently (2) is preserved and reflected by all words, since $wE$ is itself a reset for every word $w$. All digit maps are permutations on the finite quotient, and the zero digit acts as the identity by idempotence.

**With a carry.** Take a positive shift $d$ and choose $U=(H-1,\lfloor H/2\rfloor)$ for large $k$, so $e=(1,0)$. Equation (8) shows that the class of $C[X+e]$ is determined by the class of $C[X]$ alone. The two tests $T_U,T_{U'}$ are resets and hence both test exactly (2). For the action from **any** initial class represented by $A=C[P']$, one may take in (8) the high digits $P'$ followed by a padded word for $X$ with space for the increment. Thus the class of $A[X+e]$ is determined by that of $A[X]$ by the same rule. Setting $X=0$ identifies the rule as the digit action of $e$. Interchanging the two coordinates of the choice of $U$ gives the same result for $(0,1)$.

It follows by unit increments that the two digit actions commute, and every word acts by the corresponding powers of these two permutations using its numerical coordinates. Since appending a zero digit multiplies the coordinates by $b$ and leaves the action unchanged, each permutation has order dividing $b-1$. This proves the assertion after (2). Denote this abelian action by $\rho(X)$ for a numerical pair $X$. Negative inputs now make sense as well.

## 6. Returning to actual states and the halting ray

The reset $E$ acts as the identity on the quotient by idempotence. Each multiple word $w$ at any retained $n$ acts trivially there. Indeed (1) shows that $wE$ fixes each initial class $[C]_\sim$ for $C\in\mathcal C$, and the action commutes with every word, so fixes all classes. In particular $\rho(v_n)=1$.

Each quotient class has a representative in $\mathcal C$. In fact $C w E$ is invariant under all multiple words followed by $E$, by triviality on the quotient and idempotence of $E$. It is therefore a union of orbits in $Q_0$. For a fixed $w$ the subsets $C w E$ as $C$ varies partition $Q_0$ into $|\mathcal C|$ nonempty sets by bijectivity on minimum images. Thus each is one orbit. Assign a class to every state $s\in Q$ by the orbit containing $sE$. This assignment intertwines the digit action with $\rho$. Indeed every state belongs to some $Cw$ by strong connectivity, and all states there have the class of $Cw$ by what we just proved. For any reset word $T$ the sets $CT$ are exactly the class fibers **inside $QT$**, since they partition that minimum image and their distinct classes are permuted by $T$.

Fix a sufficiently late $n$. Take a positive multiple of $v_n$ whose high trit prefix is $P$ followed by a whole number of base-$b$ digits $U$. The state after $P U E$ belongs to some orbit $C$. Since the whole number represented by $P U$ is a multiple, and $b$ acts as 1 in the residue action, its class is that of $q$ acted on by $\rho(-\operatorname{val}(P))$. Here and below realize $E$ by the chosen multiple at this $n$. After applying the word for $Z_n$ of §1, that class becomes the class of $qS$ because $Z_n\equiv z_*\pmod{b-1}$. Also $[Z_n]$ ends in $S$ by the other congruence. Its minimum image is $QS$. It follows that $C[Z_n]$ contains the specific accepting state $qS$.

By (1) we can insert a multiple word followed by $E$ just before $[Z_n]$ to choose the required member of $C$. The resulting input equals $Z_n$ plus a nonnegative multiple of $v_n$. If necessary make the multiple arbitrarily large by inserting extra copies of a positive multiple representing $E$ when already in $Q_0$, where it fixes the state. This is an accepted genuine halter, proving the lemma.

All references to a state class here use the finite automaton. They do not identify arithmetic states with the same residues or assume that the actual branch map is invertible.
