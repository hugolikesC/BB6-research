# Effective digit and Hamming bounds at seed 8

Here \(x_0=8,\ x_{j+1}=\lfloor3x_j/2\rfloor\) and \(e_j=x_j\bmod2\)
are continued arithmetically. Put \(E(N)=\#\{0\le j<N:e_j=0\}\),
\(O(N)=N-E(N)\), and
\(J(N)=\#\{1\le j<N:e_{j-1}\ne e_j\}\).

## Result

For each integer \(k\ge1\), define \(B_k=2^{5k+110}(k+2)^{20}\).
With \(T=\lfloor\log_2 N\rfloor\), \(N\ge1\), one has the simultaneous
inequality
\[
 \min(E(N),O(N),J(N),N-1-J(N))
 \ \ge\ (k+1)\max(0,T-B_k). \tag{18}
\]
In particular
\[
 \liminf_{N\to\infty}
 \frac{\min(E(N),O(N),J(N),N-1-J(N))}
      {\log_2 N\,\log_2\log_2 N}\ \ge\ \frac15. \tag{19}
\]
The same lower bound, multiplied by \(1-\alpha\), holds for the
minimum number of disagreements of \(e_0\ldots e_{N-1}\) with
**any** binary word having preperiod and period each at most \(N^\alpha\),
for fixed \(0\le\alpha<1\). There is also a bound uniform over
lags in §4. These are statements about one orbit. The constants in
(18) make the explicit estimate impractical at simulation sizes.

There is a spacing guarantee. Divide each interval \([i,2i)\), \(i=2^t\),
into \(4k\) consecutive bins with endpoints \(i+\lfloor ji/(4k)\rfloor\).
With at most \(B_k\) exceptions in \(t\), each digit occurs in at least
\(k+1\) bins. For every lag \(1\le h\le i\), matches and mismatches
with lag \(h\) each occur in at least \(k+1\) bins on the same scales.
The sets of bins need not coincide.

The target \(E(N)\ge N/3\) still requires a linear lower bound with
the correct coefficient at every prefix.

## 1. A simultaneous sparse-interval lemma

Write \(q=2/3,\ b=\log_2 3,\ \lambda=b-1=\log_2(3/2)\).
Use \(b<317/200\), equivalently \(3^{200}<2^{317}\).

For fixed \(k\ge1\) call \(t\ge0\) exceptional if, with \(i=2^t\),
there exist integers \(z_0,\ldots,z_i\), a positive integer \(d\)
coprime to 3, and digits \(a_0,\ldots,a_{i-1}\in\{-2,-1,0,1,2\}\)
satisfying
\[
\begin{split}
 &1\le |z_j|\le64d(3/2)^{i+j}\quad (0\le j\le i),\qquad
 d\le 2^{i/(1024(k+1))},\\
 &2z_{j+1}=3z_j-d a_j,\qquad
 \text{the support of }a\text{ has the cover specified below}.
\end{split} \tag{20}
\]
Here the \(M=4k\) bins in \([0,i)\) have integer endpoints
\(\lfloor ji/M\rfloor\). Mark at most \(k\) of the bins. A nonzero
digit must lie in a marked bin, in the \(H=\lfloor i/(4096(k+1))\rfloor\)
positions immediately before a marked bin, or in the last \(H\)
positions of the interval. The extra positions accommodate bounded
lookahead in [the counter-digit argument](counter.md). In particular
one may simply mark every bin with a nonzero digit if at most \(k\)
such bins occur.

**Lemma D.** There are at most \(B_k\) exceptional exponents \(t\).
All data in (20) can be different at different exponents. This freedom
is useful for the comparison words and lags in §4.

We use only the quantitative theorem stated with its
[normalization and reference in §1 of the quantitative supplement](quantitative.md).
The following proof does not require Theorem Q.

## 2. A small product of forms

Count \(i<4096(k+1)^2\) separately. For each remaining exceptional \(t\)
choose one witness. Stop the sum at \(s=i-H\). Among the marked
bins, discard any whose left-extended interval contains no nonzero
digit in \([0,s)\). Let \(u\) be the number of consecutive retained
marks at the start. Begin at \(m=\lfloor ui/M\rfloor\), the left
endpoint of the **first unmarked** bin. Group maximal consecutive
marked bins after it into clusters \([A_j,C_j)\) in bin indices,
numbered in increasing order, \(j=1,\ldots,r\). Then
\(u+\sum_j(C_j-A_j)\le k\). Let
\(I_j=[\lfloor A_j i/M\rfloor-H,\min(\lfloor C_j i/M\rfloor,s))\).
These disjoint intervals cover the nonzero indices in \([m,s)\).
Each contains at least one. Put
\[
 X_0=3z_m,\qquad X_j=d\sum_{h\in I_j} a_h q^{h-m}\quad(1\le j\le r).
\]
Summing the weighted identities (20) gives
\[
 F=X_0-X_1-\cdots-X_r=3q^{s-m} z_s . \tag{21}
\]
The first unmarked bin ensures a 3-adic gap between the initial
coordinate and the first cluster. The argument uses the **last**
nonzero digit in each cluster. This permits signed digits of magnitude
2 even though their first powers of 2 can cancel. If \(r=0\), then
\(2^{s-m}\mid X_0\) but \(0<|X_0|\le192d(3/2)^{i+m}<2^{s-m}\),
using \(m\le i/4\), \(b<317/200\) and the large-\(i\) threshold.
So \(r\ge1\).

Work with the \(r+1\) coordinates \(X_0,\ldots,X_r\). At infinity and
3 use coordinate forms. At 2 replace the first coordinate by \(F\).
All systems have determinant 1. Elsewhere keep coordinates, which are
integral there. Put \(v_p(x)=-\log_p|x|_p\) for nonzero rationals \(x\).

Set \(\tau=1/(256(k+1))\). The following are upper bounds on the
base-two log norm of each evaluated form divided by \(i\).

| Column | At infinity | At 3 | At 2 |
|---|---|---|---|
| 0 | \(\lambda(1+u/M)+\tau\) | \(0\) | \(-1+u/M+\tau\) |
| \(j\ge1\) | \(-\lambda(A_j-u)/M+\tau\) | \(b(C_j-u)/M\) | \(-(A_j-u)/M+\tau\) |

Indeed \(|X_j|\le6d q^{\lfloor A_j i/M\rfloor-H-m}\). If \(h_j\)
is the last nonzero index in \(I_j\), then \(v_3(X_j)=m-h_j\),
by the unique minimum 3-valuation since \(3\nmid d a_{h_j}\).
Here \(h_j-m\le(C_j-u)i/M\). The 2-valuation is at least
\(\lfloor A_j i/M\rfloor-H-m\). For the first row use (20) and (21).
The slack \(\tau i\) covers \(8+\log_2 d+H\), including rounding,
by \(i\ge4096(k+1)^2\).
Denote the table entries by \(b_{\ell v}\). Their sum is at most
\[
 \lambda-1+\frac bM\left(u+\sum_j(C_j-A_j)\right)+2(k+1)\tau
 \le \lambda-1+b/4+2/256<-1/100. \tag{22}
\]
The initial marked bins are charged once through \(z_m\), and each
later cluster once through its width.

For each fixed occupancy pattern the array is fixed. Use
\(Q=2^{16i}\) and weights \(c_{\ell v}=(b_{\ell v}-\overline b_v)/16\)
at the three places, where the bar denotes the mean over columns,
and zero elsewhere. The sums at each place vanish. The sum of local
maxima is less than 1 since all table entries are between \(-1\)
and \(2\). From (22) the twisted height of \(X\) is at most
\(Q^{-1/(1600(r+1))}\).

Take \(\xi=1/(4096(k+1))\), \(n=\max(3,r+1)\) and \(R_0=k+4\).
If \(r=1\), append a coordinate with its own coordinate form, weight
\(\xi\) at infinity and zero elsewhere. Subtract \(\xi/2\) from the
two original infinity weights. The conditions on weights still hold
and the padded \(X\) has twisted height at most \(Q^{-\xi}\), since
\(1/(1600(r+1))>3\xi/2\). The extra unit vector also has height
\(Q^{-\xi}\). Every nonzero full minor of the union of forms has
absolute determinant 1. Thus \(\Delta=\mathcal H=1\), and the
condition \(Q>n^{1/\xi}\) follows from the large-\(i\) threshold.
By [Evertse–Ferretti, Theorem 2.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=8)
and (9) of the supplement, there are at most
\[
 2^{91}(k+2)^{17}\,4^r \tag{23}
\]
proper rational subspaces covering the points in their original
\(r+1\) dimensions. In the padded case use the **same** subspace
for the point and the extra unit vector at that \(Q\), then restrict.
For (23), bound \(10^6<2^{20}\), \(2^{2n}\le 2^4 4^r\),
\(\xi^{-3}\le 2^{36}(k+2)^3\) and each log in (9) by
\(3\xi^{-1}R_0\le2^{15}(k+2)^2\).

## 3. Bounding points per subspace and counting patterns

Reorder the columns as \((X_r,\ldots,X_1,X_0)\).
The 3-valuations along this row are strictly increasing, with successive
gaps at least \(i/M-1-H\ge i/(8k)\). Between clusters and at \(m\)
there is an unmarked bin, with at most \(H\) positions lost to the
extension of the following cluster.
All valuations are between \(-i\) and \(2i\) since
\[
 1\le v_3(X_0)\le\log_2(192d)+\lambda(i+m)\le 2i .
\]

Let \(P=\lceil\log_2(32k)\rceil\). Among exponents \(t\) in a single
residue class modulo \(P\), the larger of two successive \(i\)'s is
at least \(32k\) times the smaller. The minimum gap in a later row
therefore exceeds the **entire** range of the valuations in any earlier
row. In any square matrix of \(r+1\) such rows in increasing \(i\),
the term of minimum 3-valuation in the determinant expansion is unique.
In a minimizing permutation the last row must take the first column,
since swapping it into that column saves more than the earlier row can
lose. Apply the same argument after deleting that row and column.
The minimum term cannot cancel. This proves independence.
A proper subspace can therefore hold at most \(rP\le kP\) exponents
of this pattern. No bound for its defining coefficients is needed.

For counting use the generating polynomial \(Z_j(x)\) of binary
strings of length \(j\), giving weight \(4^{\#\text{runs of ones}}\)
times \(x^{\#\text{ones}}\). Conditioning on the last bit gives
\[
 Z_0=1,\quad Z_1=1+4x,\qquad
 Z_j=(1+x)Z_{j-1}+3x Z_{j-2}\quad(j\ge2).
\]
At \(x=1/10\), \(Z_j(x)\le 2(133/100)^j\), by induction using
\((133/100)^2>(11/10)(133/100)+3/10\). The cluster count before
truncation is at least the retained count \(r\).
Summing the \(4^r\) factor in (23) over admissible patterns thus costs
at most
\[
 10^k Z_{4k}(1/10)\le2\big(10(133/100)^4\big)^k<2\cdot32^k.
\]
The total count is at most
\[
 \lceil\log_2(4096(k+1)^2)\rceil+
 kP\,2^{92}(k+2)^{17} 2^{5k}
 \le B_k .
\]
This proves Lemma D. \(\square\)

## 4. Applying the lemma

At each nonexceptional \(t\), put \(i=2^t\). In (20) first take
\(z_j=x_{i+j}\), then \(z_j=x_{i+j}-1\), both with \(d=1\).
The nonzero \(a_j\)'s count ones, then zeros in the interval
\([i,2i)\). For any lag \(1\le h\le i\), two other choices work.
\[
 \begin{array}{ll}
 z_j=x_{i+j}-x_{i+j-h},&a_j=e_{i+j}-e_{i+j-h},\\
 z_j=x_{i+j}+x_{i+j-h}-1,&a_j=e_{i+j}+e_{i+j-h}-1 .
 \end{array}
\]
They count mismatches, then matches. Every indicated \(z_j\) is
positive because the orbit increases strictly from 8. All satisfy
the upper bound by \(x_s\le8(3/2)^s\). Thus **simultaneously**, for
every such lag and both signs, as well as both individual digits,
the count of occupied bins on this interval is at least \(k+1\). Summing over the
disjoint intervals for \(0\le t<T\), and taking lag 1, proves (18).

More generally, for \(1\le h<N\) and for each sign,
\[
 \#\{h\le j<N:e_j\ne e_{j-h}\ \text{(respectively }e_j=e_{j-h}\text{)}\}
 \ \ge\ (k+1)\max(0,T-\lceil\log_2 h\rceil-B_k). \tag{24}
\]
The threshold is independent of the lag. For (19) take
\(k=\lfloor(1/5-\varepsilon)\log_2 T\rfloor\) for any fixed
\(0<\varepsilon<1/5\). Then \(B_k=o(T)\). Let \(\varepsilon\)
decrease to zero after taking the lower limit. Equation (24) gives
the same bound times \(1-\alpha\) uniformly for \(h\le N^\alpha\).

Finally, compare with an arbitrary word that is periodic after
\(a\) bits with period \(p\ge1\). For \(i\ge a\), write \(f_j\) for
the comparison digit at \(i+j\). Its periodic tail has values
\[
 g_j=\frac{\sum_{s=0}^{p-1} 2^s3^{p-1-s} f_{j+s}}{3^p-2^p}
 \in[0,1],\qquad 2g_{j+1}=3g_j-f_j.
\]
Taking \(d=3^p-2^p\) and \(z_j=d(x_{i+j}-g_j)\) gives integers as
in (20), with \(a_j=e_{i+j}-f_j\), provided
\(i\ge2048(k+1)p\). Indeed \(\log_2 d<2p\).
Thus the Hamming distance in the first \(N\) positions is at least
\[
 (k+1)\max\{0,T-\lceil\log_2\max(a,2048(k+1)p)\rceil-B_k\}.
 \tag{25}
\]
For \(a,p\le N^\alpha\) the initial exclusion is at most
\(\alpha\log_2 N+O(\log(k+1))\). The same choice of \(k\) proves
the periodic comparison assertion, even when the word is chosen
separately at each length.

These lower bounds are compatible with an asymptotic zero frequency
below \(1/3\). They give necessary digit restrictions and rule out
sparse-error periodic descriptions, without deciding the stopping test.
