# A longer logarithmic window for Antihydra via projections of signed differences

## Result and scope

Write \(H(x)=\lfloor3x/2\rfloor\). For a positive integer seed \(x\), let
\[
e_i(x)=H^i(x)\bmod 2,\qquad B_t(x)=\sum_{i=0}^{t-1}(2-3e_i(x)),
\qquad \tau(x)=\inf\{t\ge 1:B_t(x)<0\}.
\]
Use \(\inf\varnothing=\infty\).

**Theorem.** For \(X\ge2\), put \(m=\lfloor\log_2 X\rfloor\). Then
\[
\#\{1\le x\le X:m<\tau(x)\le\lfloor 2.34m\rfloor\}
    =O(X^{1-10^{-7}}).
\]
In fact the bound also counts seeds satisfying \(B_{m+r}<0\) for *any* integer
\(1\le r\le1.34m\), whether or not they failed earlier. The implied
constant is ineffective. No inference for the individual seed 8 follows.

This builds on [Yi Yu's 3 December 2026 preprint](https://zenodo.org/records/24803825)
([indexed abstract](https://aixiv.online/abs/2612.02187)), which reports a
threshold near \(1.95379012\) in this normalization. The shared idea is to
bound collisions from signed parity differences and then use Cauchy–Schwarz.
The new argument in this investigation uses the Subspace Theorem to show
that **many different projections of the collision vectors are simultaneously
injective**. Hölder's inequality can then use every coordinate. The proof
below is independent of the correctness of the earlier estimates. No claim
of publication priority or of peer review is intended.

## Setup and a general counting bound

For a word \(v\) of length \(t\) on integer digits, set
\[
P_t(v)=\sum_{i=0}^{t-1}2^i3^{t-1-i}v_i.
\]
Iterating \(2H(x)=3x-e_0(x)\) gives
\(3^t x=2^t H^t(x)+P_t(e(x))\), using the first \(t\) digits.
Binary words have distinct \(P_t\) modulo \(2^t\), by the first differing
position. Consequently parity words and starting residues modulo \(2^t\)
are in bijection. Each length-\(m\) parity word occurs at most twice for
\(1\le x\le X<2^{m+1}\). For **signed** words on \(\{-1,0,1\}\) the values
\(P_t\) are distinct modulo \(3^t\), by the *last* differing position, where
a nonzero digit difference is a unit modulo 3. Also
\(\lvert P_t(v)\rvert\le3^t-2^t\) for signed words.

For an integer \(r\ge 1\), put \(Y(x)=H^m(x)\bmod 2^r\).
Let \(\mathcal C\) consist of the signed first-\(m\) differences
\(c=e(x)-e(x')\) of pairs of seeds with \(Y(x)=Y(x')\). Every such word satisfies
\[
3^m d-2^{m+r}z=P_m(c),\qquad |d|<2^{m+1},\quad d,z\in\mathbb Z,
\tag{1}
\]
by taking \(d=x-x'\) and \(z=(H^m(x)-H^m(x'))/2^r\). For
\(w(c)=\#\{i:c_i\ne0\}\) the number of ordered binary word pairs with
difference \(c\) is \(2^{m-w(c)}\). Thus, writing \(C_y=\#\{x:Y(x)=y\}\),
\[
\sum_y C_y^2\le4\cdot2^m\sum_{c\in\mathcal C}2^{-w(c)}. \tag{2}
\]
For any set \(S\) of target residues, Cauchy–Schwarz gives
\[
\#\{x:Y(x)\in S\}\le |S|^{1/2}\left(\sum_y C_y^2\right)^{1/2}. \tag{3}
\]

## Short windows

When \(r\) is sufficiently large, fixing the last \(m-k\) digits of a
collision vector determines it, for \(k=\lfloor5r/8\rfloor\le m\).
Indeed subtract (1) for two vectors agreeing on this suffix. The difference
on the right is \(3^{m-k}U\) with \(|U|<2\cdot3^k\). As 2 and 3 are coprime,
after division one obtains
\(3^k D-2^{m+r}Z=U\) with \(|D|<2^{m+2}\), \(Z\in\mathbb Z\).
Since \(b=\log_2 3<8/5\), one has
\(3^k(2^{m+2}+2)<2^{m+r}\) for sufficiently large \(r\), forcing
\(Z=0\). Distinct signed words cannot agree modulo \(3^k\). This proves
injectivity. On dropping the weight of the omitted digits, (2) gives
\[
\sum_y C_y^2\le4\cdot 2^{2m-k}, \tag{4}
\]
since each position satisfies \(1+1/2+1/2=2\).

## Projection lemma

Fix constants \(\eta,\gamma>0\) and a positive integer \(J\). Suppose
\(r\ge0.9m\). Let \(I\) be a union of at most \(J\) integer intervals in
\([0,m)\), of total length \(K\), with each intervening gap at least
\(\gamma m\) digits long. Assume \(bK\le r-\eta m\). For all sufficiently
large \(m\) the restriction \(c\mapsto c|_{[0,m)\setminus I}\) is injective
on \(\mathcal C\), uniformly in these parameters with \(J,\eta,\gamma\)
fixed.

**Proof.** We use the rational case of Schlickewei's \(p\)-adic Subspace
Theorem, for example [Varjú, *Diophantine Analysis*, Theorem 7](https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf#page=6).
For each place in a fixed finite set containing infinity, choose a basis of
rational linear forms in \(n\ge2\) variables. Integer vectors of sup norm
\(R\ge1\) for which the product of all corresponding absolute values is at
most \(R^{-\epsilon}\), for a fixed \(\epsilon>0\), lie in finitely many
proper rational linear subspaces. Here \(|p|_p=1/p\).

Suppose distinct words \(c,c'\) agree off \(I\). Subtract the two instances
of (1). Discard intervals on which the words agree identically and write the
remaining intervals, from left to right, as \([p_i,p_i+h_i)\) for \(1\le i\le j\).
Here \(1\le j\le J\). Set
\[
 A=3^m D,\quad T=2^{m+r}Z,\quad
 U_i=P_{h_i}(c|_i)-P_{h_i}(c'|_i),\quad
 V_i=2^{p_i}3^{m-p_i-h_i}U_i .
\]
The notation \(c|_i\) means the subword on interval \(i\), indexed from zero.
We have
\[
 A-T=\sum_i V_i=P_m(c)-P_m(c'),\quad
 |D|<2^{m+2},\quad 0<|U_i|<2\cdot 3^{h_i}.
\]
If \(T=0\) the words coincide modulo \(3^m\) in the signed coding, a
contradiction. Thus \(|T|\ge 2^{m+r}\). As
\(|A-T|<2\cdot3^m\) and \(r\ge0.9m\), eventually
\(|A|\ge 2^{m+r-1}\). In particular \(A\ne0\), and
\(|V_i|\le 2\cdot 3^m=o(|A|)\) uniformly.

Apply the theorem to the integer vector \((A,V_1,\ldots,V_j)\), using the
coordinate forms at infinity and 3. At 2 replace the first coordinate by
\(T=A-\sum_iV_i\), retaining all other coordinates. These fixed forms are
linearly independent at each place. Their product is at most
\[
 |A|\,3^{-m}\,2^{-(m+r)}
  \prod_{i=1}^j \bigl(|V_i|\,2^{-p_i}3^{-m+p_i+h_i}\bigr)
 \le 2^{J+2}2^{-r}3^K\le 2^{J+2-\eta m}.
\]
The vector has sup norm at most \(2^{m+2}3^m\le 2^{4m}\) for large \(m\),
so we may take \(\epsilon=\eta/8\).

If counterexamples occurred for arbitrarily large \(m\), an infinite
subsequence with fixed \(j\) would satisfy one fixed nonzero integral relation
\(a_0 A+\sum_i a_i V_i=0\). The estimate \(V_i=o(|A|)\) forces
\(a_0=0\) by dividing by \(A\) and taking the limit. Let \(i\) be the
rightmost interval with \(a_i\ne0\). If it is the only such interval this
already contradicts \(V_i\ne0\). Otherwise all terms to its left are
divisible by \(3^{m-p_i+\lceil\gamma m\rceil}\), since their right endpoints
are at most \(p_i-\lceil\gamma m\rceil\). It follows that
\[
 3^{h_i+\lceil\gamma m\rceil}\mid a_i U_i.
\]
This is impossible for large \(m\) because \(0<|a_i U_i|<2|a_i|3^{h_i}\).
The contradiction proves the lemma. \(\square\)

## Averaging the projections

Partition the \(m\) positions into \(q\) consecutive blocks of lengths
\(\lfloor m/q\rfloor\) or \(\lceil m/q\rceil\). Fix \(1\le a<q\) and put
\(\theta=a/q\). Use every choice \(F\) of \(a\) retained blocks. The
omitted blocks coalesce into at most \(q\) intervals with gaps at least
\(m/(2q)\) for large \(m\), and their total length is at most
\((1-\theta)m+q\). If \(r/m>b(1-\theta)\) by a fixed positive margin
and \(r/m\ge0.9\), the lemma proves all these projections are injective.

Each position occurs in a fraction \(\theta\) of the retained sets. Write
\(w_F(c)\) for the number of nonzero retained digits. Hölder's inequality
for the geometric mean over all \(F\) gives
\[
 \sum_{c\in\mathcal C}2^{-w(c)}
 \le\prod_F\left(\sum_{c\in\mathcal C}2^{-w_F(c)/\theta}\right)^{1/\binom qa}
 \le (1+2^{1-1/\theta})^{\theta m}.
\]
The second inequality sums over all signed words on the retained coordinates
using injectivity. The average retained length is exactly \(\theta m\),
including when block lengths differ. Thus (2) yields
\[
\sum_y C_y^2\le4\cdot 2^{(2-F(\theta))m},\quad
F(\theta)=1-\theta\log_2(1+2^{1-1/\theta}). \tag{5}
\]

## Application to first passage

Let \(s=499/1000\), and let \(h(p)=-p\log_2p-(1-p)\log_2(1-p)\), with
the continuous endpoint convention. For \(0<p\le1/2\), the number of
binary words with at most a fraction \(p\) of zeros is at most \(2^{t h(p)}\)
at length \(t\), since each has probability at least \(2^{-th(p)}\) if
zeros have probability \(p\). The function \(h\) is increasing on this range.

The seeds with \(B_m<sm\) have fewer than \((1+s)m/3\) even entries in the
initial segment. There are at most
\(2\cdot2^{mh((1+s)/3)}\) such seeds, with
\(h((1+s)/3)<1-3\cdot10^{-7}\).
For all other seeds, if \(B_{m+r}<0\) then \(r>sm\) and the next \(r\)
entries have fewer than \((r-sm)/3\) even entries. With \(u=r/m\), their
possible starting residues \(S\) modulo \(2^r\) therefore satisfy
\[
 |S|\le 2^{mG(u)},\qquad G(u)=u h((1-s/u)/3).
\]
Both factors of \(G\) are nonnegative and increasing for \(u>s\). When
\(s<u\le0.9\), we have \(G(u)<0.61u\), so (3) and (4) give a saving in
the exponent of at least \((5/8-0.61)r/2\) up to a constant factor.
For larger \(u\) use the following rational bounds. All decimals in this
table denote exact rational numbers.

| Range of \(u\) | \(\theta\) | Strict upper bound on \(G(u)\) | Strict lower bound on \(F(\theta)\) |
|---|---|---|---|
| 0.900–1.020 | 1/2 | 0.6720 | 0.7070 |
| 1.020–1.115 | 2/5 | 0.7690 | 0.8240 |
| 1.115–1.200 | 1/3 | 0.8540 | 0.8920 |
| 1.200–1.290 | 1/4 | 0.9430 | 0.9570 |
| 1.290–1.324 | 1/5 | 0.9760 | 0.9820 |
| 1.324–1.340 | 1/6 | 0.9916 | 0.9926 |

In each row the left endpoint exceeds \(b(1-\theta)\) by more than 0.003,
so the projection lemma applies for all sufficiently large \(m\). The file
[check_horizon.py](check_horizon.py) checks every stated numerical inequality
using only rational arithmetic. To reproduce by hand, reduce the natural
logarithm argument by powers of 2 to \(1\le z\le 2\), put
\(t=(z-1)/(z+1)\), and use
\[
0\le \ln z-2\sum_{j=0}^{19}\frac{t^{2j+1}}{2j+1}
\le \frac{2t^{41}}{41(1-t^2)}.
\]
This follows by integrating the geometric series for \(2/(1-t^2)\).
In the second row use \(2^{-3/2}<354/1000\) for an upper bound in the
logarithm defining \(F\).

Equations (3) and (5) now give at most \(2\cdot 2^{(1-0.0005)m}\) seeds
for each such \(r\). Summing over \(O(m)\) possible times and including the
low-credit seeds proves the theorem, since \(2^m\le X\). \(\square\)

## Limiting survival proportions and the fixed-seed limitation

Fix a residue class modulo \(2^d\), with fixed \(d\ge0\). Its first \(d\)
parities are fixed. If some such prefix fails, eventually no seeds in the
class survive through \(\lfloor2.34m\rfloor\). Otherwise, for \(u=B_d\) the
limiting survival proportion in the class is
\[
1-\rho^{u+1},\qquad \rho=(\sqrt5-1)/2.
\]

Indeed each fixed finite continuation after \(d\) parities has asymptotically
its fair-coin frequency by the residue bijection. A fair walk with increments
\(+2,-1\), started at \(u\), hits \(-1\) with probability \(\rho^{u+1}\).
To see this, if \(a\) is the probability of ever descending one level, then
conditioning on the first step and using independence at first crossings
gives \(a=(1+a^3)/2\). For a finite horizon, the corresponding probabilities
are bounded by \(\rho\) inductively, since after an upward step the three
successive descents must each occur within the remaining horizon. Hence
\(a\le\rho\), which picks the unique root in \([0,\rho]\). The walk must
make \(u+1\) successive first descents to fail, proving the claim.
For any fixed \(L\ge d\), the proportion first failing after \(L\) through
\(m\) in the given class is at most three times the fair-walk probability
of first failure after \(L-d\) but at a finite time, for all large \(X\).
Indeed there are \(2^{m-d}\) compatible words, each with at most two seeds,
and at least \(X/2^d-1\) seeds in the class. The tail tends to zero as
\(L\to\infty\). The main theorem makes the remaining finite window negligible
in this fixed class, proving the limit.

A fixed seed can belong to an exceptional set of size one. The theorem
does not establish infinite survival density or settle the blank-tape
problem. The argument loses its power when the entropy of possible future
suffixes approaches one bit **per initial digit**, since the number of initial
seeds is only of order \(2^m\). Extending this method substantially further
would require more information about *which* residues occur.
