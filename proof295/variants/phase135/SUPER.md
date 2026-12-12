# A longer unconditional prefix on line 135

**Theorem.** The blank-tape computation of
`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` executes strictly more than
\[
                        \boxed{2^{\,2^{\,2^{1048576}}}}
\]
raw transitions before any possible halt. The proof below is a finite mathematical argument with an integer certificate. It makes no assumption about eventual halting, exceptional machine branches, equidistribution or the much larger phase calculation.

## 1. How to reproduce the finite certificate

From this directory with Python 3.9 or newer, keep assertions enabled.

```sh
python3 -B super_prefix.py --small
python3 -B super_prefix.py
```

The smaller check proves the same statement with \(J=65536\) in place of \(J=1048576\). The full-size run can use the optional `gmpy2` package for the same integer operations. With it installed, the following command reproduces both certificates more quickly.

```sh
BB6_USE_GMP=1 python3 -B super_prefix.py
```

[super_prefix.py](super_prefix.py) recomputes the arithmetic before comparing it against [the transcript](super_prefix.json). [strip_gap.py](strip_gap.py) contains the integer logarithm and rational approximation routines. Three independent small-scale checks compare these logs with the [earlier atanh series](../scale.py).

The initial verification is the [shorter prefix proof](LARGE.md). It provides the ordinary raw trajectory through a particular cut in the stream of original entries. A separate [first pass](ANALYSIS.md) determines the locations at which the writer later emits entries with multiplier 7. These are statements about two views of the same deterministic trajectory.

**Idea.** After level 1200 no entry of multiplier 7 is written before level \(588414656\). For the two other multipliers, 1 and 3, the large-front halting condition is out of reach at every pending test. A remaining problem is the small set of exact equalities omitted from the ordinary table. We exclude all these equalities at once with two logarithmic distances. Consequently we can certify huge additional progress without calculating the exact choices of intermediate crossings.

## 2. A counting identity at a boundary

Use \(F_0=0,F_1=1\), \(\phi=(1+\sqrt5)/2\), \(B_r=F_{r+3}-2\), \(W_r=B_r+1\) and \(H(r)=F_{r+5}-r\). A boundary of the ordinary reader at \((n,t)\) is a checkpoint before the first pending test of the next original value, or before its take when \(t=0\). Denote the **physical** level and register there by \(r,x\). Then
\[
 (r,x)=
 \begin{cases}
 (n,W_n),&t=0,\\
 (n-t+1,1),&t=1,2.
 \end{cases}
\]
In particular there is no remaining increment on the front. The original stream starts with the four seed entries followed by successive written entries. Let \(i\) be the total number of original entries already taken and \(D_i\) their original sum. If \(E_i\) is the absolute exponent emitted by the actual machine from its initial checkpoint \((1,[3,6,12,28],5)\) through this boundary, then
\[
       2E_i =3(F_{n-t+5}-D_i-\nu)-(r-1)-4i,\qquad
       \nu=\begin{cases}11,&t=0,\\9,&t>0.\end{cases}       \tag{1}
\]
The exponent adds 1, 2 or 3 per emitted value of multiplier 1, 3 or 7, respectively.

For the proof let \(A\) count pair rows, \(S\) successful zero tests, and \(U\) successful tests returning at 4. The up rows subtract \(F_{r+4}-5-(r-1)\) from the register. The taken fronts sum to \(D_i+S\) since every earlier increment has already been taken. Counting displacement and the exponent in the ordinary table gives
\[
 x-5=-F_{r+4}+5+(r-1)+D_i+2(i+A+S+U),\qquad
 E_i=(r-1)+i+3(A+S+U).
\]
Eliminating \(A+S+U\) proves (1).

## 3. Enough entries with no new multiplier 7

Fix one of the two values of \(J\) above. Put
\[
                b=J+16,\qquad I=2^{J+10}.
\]
We shall read \(I\) entries, including the seeds. The exponent **of that input prefix** counts multipliers of the written entries in it. It differs from the output exponent \(E_I\) of the much longer trajectory needed to read it.

The first pass certifies all writer rows through level \(R=588414686\), and identifies the first large test after level 1200 at \(R-30\), on original entry \(i=272334777-14\) in zero-based order. Consider the boundary before reading this entry. Its first pending level \(r=n-t+1\) is at least \(R-31\), since there are at most two pending tests. Put
\[
 Q=q_*2^e,\quad L=\log_\phi 2,\quad
 y=n-\log_\phi(Q\sqrt5)+5,
\]
using the first pass's 3,072-output anchor \(q_*\) and input exponent \(e\) since that anchor.

At the boundary \(y-t>0.01\). Here and below this strict margin follows directly for the first pass with multipliers 1 and 3. In detail, writing \(k\) for the number of levels to the first crossing, the new \(y-t\) is the old \(y+k-\log_2(d+1)L\). A crossing at \(k\) requires
\[
 y>\log_\phi d-\log_\phi(\phi^k-1)-2^{-4000}.               \tag{2}
\]
This follows from \(H(n+k)>H(n)+V+t\) and the error bound in section 3 of [the phase analysis](ANALYSIS.md). For \(d=1\), \(k\le2\) and the first cut is 1. For \(d=3\), \(k\le3\) and the first two cuts are \(\log_\phi3+1,\log_\phi3-1\). For the last crossing in each case use just \(y\ge0\). The smallest lower bound among the five cases exceeds 0.11, using \(1.440<L<1.441\) and \(\log_\phi3>2.28\). The initial margin at the 3,072-output anchor exceeds 2 before subtracting the delay. These are the same elementary cuts checked in [tail.py](tail.py).

The prefix of \(i\) entries is produced before writer level 41. In that portion all normalised sum errors are less than \(2^{41}\) relative to \(q_*\), and at most 17 removed values from the beginning of the stream affect the comparison with \(D_i\). Their sum is less than \(2^{40}\), by the offset check on take rows or direct summation. Thus \(D_i<1.0001Q\). On the other hand
\[
  |F_{n-t+5}-Q\phi^{y-t}|<1,\qquad
  \phi^{0.01}>1.003
\]
by Binet and \(\log\phi>1/3\). In particular \(D_i<0.998 F_{n-t+5}\). Formula (1) gives \(E_i>F_{n-t+5}/1000\), since \(r,i<10^9\) and \(F_{n-t+5}>2^{200000000}\) even by \(F_{a+2}\ge2F_a\).

Every written entry contributes at most three exponent units, so the writer has already provided more than \(I\) original entries strictly before this large row. All entries after the level-1200 portion through the desired index therefore have multiplier 1 or 3. This proves availability as well. The physical run has supplied the required prefix before the reader needs any continuation beyond the first pass. New outputs always go behind this prefix.

## 4. A later exact reference sum

For a sharper error bound choose a later anchor in the same stream. The table uses the count \(i_0\) of **original** entries up to that point, including the four seeds. Its queue sum is \(q_0\), its bit length \(w\), and its physical writer level \(r_0\).

| \(J\) | \(i_0\) | \(r_0\) | \(w\) | \(D_{i_0}-q_0\) |
|---:|---:|---:|---:|---:|
| 65536 | 50000 | 20 | 74987 | 828 |
| 1048576 | 750001 | 25 | 1124985 | 6637 |

[formula.py](formula.py) reconstructs \(q_0\) by the exact affine pair formula in section 2 of the phase analysis. Both cuts are at pair boundaries. The code checks their positions against a separate compressed block representation. In either case \(w>b+5000\).

At each input position \(i\) from \(i_0\) through \(I\), let \(e_i\) count the exponent accumulated in those entries after the anchor and **before** \(i\). Put \(Q_i=q_0 2^{e_i}\). Since there is at least one and at most three units per entry,
\[
           i-i_0\le e_i\le 3i<2^b.
\]
For the original input \(V_i\) of multiplier \(d_i\), and also for the preceding total \(D_i\), we use
\[
 \left|\frac{V_i}{d_i Q_i}-1\right|<2^{-b-300},\qquad
 \left|\frac{D_i}{Q_i}-1\right|<2^{-b-300}.                         \tag{3}
\]

To prove (3), write a generated value as \(V=dq+h\) with updated physical sum \(q'=(d+1)q+h+j\). The ordinary row formulas bound both \(|h|\) and \(|h+j|\) at the emission numbered \(u=i-i_0\) by \(2^{4620}\phi^u\). Here are details of that generous estimate.

* At emission \(u\) the level \(s\) is at most \(25+u\), since an up step adds one level and writes an entry. All local Fibonacci terms are bounded by \(\phi^{s+5}\).
* A successful test uses a front less than \(2B_{s+2}\), and a pair starts with \(x\le B_s\). At a take the first 3,076 possible original entries have fewer than 4,608 bits by the explicit prefix. For any later original the first pass gives \(V\le4\phi^{s+5}\) at its take, since \(n=s\), \(y\ge t\), its multiplier in that first pass is at most 3 and its relative error is less than \(2^{-4000}\). There can be at most two increments.
* After a take the new register is the old register plus the front plus 2. Consecutive up rows decrease it. The other starts of up runs have \(x\le B_s+2\) or \(x\le4\). Substitution in the [six rows](../../reader/Queue295.lean) gives the stated estimate, with room even for the sums of offsets and the terms \(B_s+3v-6\) in large rows.

For the physical sum, the total normalized error is at most
\[
      2^{4620}\sum_{u\ge0}\phi^u 2^{-u-1}<2^{4622}.
\]
This proves the first inequality of (3) with the stronger exponent \(-b-350\), using \(w>b+5000\). The ideal summands telescope since \(d_i Q_i=Q_{i+1}-Q_i\). Summing their relative errors and including \(D_{i_0}-q_0<2^{15}\) proves the second inequality of (3).

## 5. A single check for all exponents in the range

Write \(\|x\|\) for the distance of \(x\) from the nearest integer. For \(d=1,3\), set \(A_d=\log_\phi(dq_0\sqrt5)\). The finite calculation establishes
\[
       \|A_d+eL\|>2^{-b-80}
       \qquad(0\le e<2^b,\ e\ \text{integral}).                         \tag{4}
\]
This part does not require knowing which of these exponents occur.

Let \(p=2b+256,\ P=2^p\). The integer routines below produce \(l,a_1,a_3\) with
\[
              |l-PL|<2,\qquad |a_d-PA_d|<2^{26}.
\]
Find integers \(H,K>0\) and put \(\Delta=|Kl-HP|\). For both \(d\), the checker computes the ordinary integer distance of \(Ka_d\) from the multiples of \(P\). It verifies
\[
       \operatorname{dist}(Ka_d,P\mathbb Z)>
           K\big(2^{p-b-80}+2\cdot 2^b+2^{26}\big)+2^b\Delta.           \tag{5}
\]
If (4) failed at some \(e\), multiplying the failed inequality by \(KP\) and subtracting the integer multiple \(eHP\) would contradict (5). The continued fraction routine that proposes \(H,K\) can discard leading or trailing digits during intermediate work without affecting this argument. Only the final integer inequalities are needed.

| \(J\) | Precision \(p\) | Bits of \(K\) | Smallest left side of (5) divided by the right side, rounded down |
|---:|---:|---:|---:|
| 65536 | 131360 | 65572 | 1089809 |
| 1048576 | 2097440 | 1048613 | 106432 |

### Logarithms from integer means

For completeness, the [integral argument](ANALYSIS.md) gives, for \(0<s<1\),
\[
       J_0(s)=\frac{\pi}{2M(1,s)},\qquad
       |J_0(s)-\log(4/s)|\le s/2
\]
where \(M\) is the arithmetic-geometric mean. Put \(m=p+128,\ t_0=4\cdot2^{-m}\), and define
\[
 a=M(1,t_0),\quad c=M(1,t_0/\phi),\quad
 \eta_d=dq_0\sqrt5/2^w,\quad b_d=M(1,t_0/\eta_d).
\]
Here \(1<\eta_d<7\). The formulas used for \(L\) and \(\log_\phi\eta_d\) are respectively
\[
               \frac{c}{m(a-c)},\qquad
               \frac{(a-b_d)c}{(a-c)b_d}.                              \tag{6}
\]
Indeed, with \(X=J_0(t_0),Y=J_0(t_0/\phi),Z=J_0(t_0/\eta_d)\), they equal \(X/(m(Y-X))\) and \((Z-X)/(Y-X)\). The differences \(Y-X,Z-X\) approximate \(\log\phi,\log\eta_d\) within \(2^{2-m}\), and \(|X-m\log2|\le2^{1-m}\). Since \(Y-X,\log\phi>1/3\) and \(\log\eta_d<2\), the errors in (6) from the integral approximation are below \(2^{-p-118}\).

Use the scale \(S=2^{p+180}\) for each mean. The starting scaled operands are \(S\) and one of
\[
 S,\qquad \left\lfloor\frac{\sqrt{5S^2}-S}{2}\right\rfloor,\qquad
 \left\lfloor\sqrt{\frac{2^{2(p+180+w)}}{5(dq_0)^2}}\right\rfloor .
\]
The second operand also carries the power-of-two divisor \(2^{m-2}\). The floors are obtained exactly by integer square root, since first flooring an input to integer square root does not change the floored result. Each subsequent step uses the same integer scaling and downward rounding as the `mean` algorithm in [the phase analysis](ANALYSIS.md). The code checks at most 150 steps, operands at least \(S2^{-40}\) in their scaled coordinates, and a final difference at most two units at a common scale. Monotonicity and homogeneity bound the accumulated relative error by \(160\cdot2^{40}/S<2^{-p-132}\) in each returned mean.

For the sensitivity of (6), set \(U=a/c-1,\ V_d=a/b_d-1\), so \(U=(Y-X)/X>1/(3m)>2^{-24}\). Both ratios before subtracting 1 are below 2. The absolute error of each of \(U,V_d\) using the returned means is therefore below \(8\cdot2^{-p-132}\). The two expressions in (6) are \(1/(mU)\) and \(V_d/U\), both less than 7. Their errors from rounding the means are below \(2^{-p-98}\). Flooring at scale \(P\) costs less than one further unit, giving \(|l-PL|<2\). Adding \(wl\) to the scaled, floored second expression in (6) gives \(a_d\), with error below \(2^{26}\) since \(w<2^{24}\). This justifies all inputs to (5).

## 6. No exceptional strips and no gate

Return to the boundary **after** the entries written through level 1200 in [the shorter proof](LARGE.md). Its proxy for \(y\) in the 3,072-output convention exceeds 1000. The error is less than one and \(t=2\), so \(y-t>997\). Replacing the old reference by \(q_0\) changes \(y\) by less than one. Indeed the old bound at this later anchor gives \(|q_0 2^{4599-E_0}-q_*|<2^{41}\) for its absolute input exponent \(E_0\). From here onward put
\[
                y=n-\log_\phi(Q_i\sqrt5)+5 .
\]
We prove by induction, through \(I\) takes, that all earlier steps use the ordinary nonhalting rows and \(y-t>0.01\) at each new boundary.

For the next original item the multiplier \(d_i\) is 1 or 3 by section 3. A pending test numbered \(j=0,\ldots,t-1\) has level \(s=n-t+1+j\) and actual front \(v=V_i+j\). In particular \(z=B_{s+2}\) differs from \(Q_i\phi^{y-t+1+j}\) by less than 3. Since \(2\phi>3.23\), inequality (3) gives \(v<2z-1\), excluding both the ordinary halt and the last omitted endpoint.

Any other missing case would have \(v\) equal to \(B_s,B_s+1,z-1\) or \(z\). This would put \(V_i\) within 4 of \(F_{s+3}\) or \(F_{s+5}\). By (3) and Binet, \(d_i Q_i\) would then be within relative distance \(2^{-b-295}\) of \(\phi^a/\sqrt5\) for an integer \(a\). Taking \(\log_\phi\) changes this error by a factor less than 10. The resulting inequality contradicts (4) with \(e=e_i\). Every test is therefore one of the ordinary small, middle or large returns. This statement allows the reader itself to emit fresh multiplier-seven items behind the prefix.

At the take the crossing condition is again \(H(n+k)>H(n)+V_i+t\) with least \(k\ge1\). For clarity,
\[
 H(n+k)-H(n)=Q_i\phi^y(\phi^k-1)-k+\epsilon,\qquad|\epsilon|<2.
\]
At \(k=2\) for 1 or \(k=3\) for 3 one has \(\phi^k-1>d_i\), so the crossing has already occurred. Inequality (2) holds for any earlier crossing by (3), since \(b>65000\). The same finite margins as in section 3 give \(y_{\rm new}-t_{\rm new}>0.01\). This completes the induction. Every crossing advances the reader level by at least one and by at most five including its new delay. The generous bound \(n<7I+4\) also covers the earlier part, by the initial certificate's terminal level and item count.

## 7. From the boundary to a raw duration

At the boundary after \(I\) takes, let \(r,x\) have the meaning in (1). Use \(Q=Q_I\) and \(e=e_I\). We have
\[
 e\ge I-i_0>2^{J+9},\qquad
 D_I<1.0001Q,\qquad F_{n-t+5}>1.003Q-1 .
\]
Since \(n<7I+4\) and \(Q=q_0 2^e\), formula (1) yields
\[
                 E_I>Q/1000>2^e.
\]

To lower-bound actual marks, let \(q_{\rm end}\) be the physical live sum here. We have followed the same trajectory past the earlier physical level \(R\) from the first pass. At that split the absolute exponent \(E_R\) satisfies \(E_R-4599>2^{408502138}\) and the sum normalized to the original anchor differs from \(q_*\) by less than \(2^{41}\), as proved in section 3 of [the phase analysis](ANALYSIS.md). After the split all physical levels are at most \(7I+4\), all taken entries are from the first \(I\) items, and (3) bounds these by \(4q_0 2^{3I}\) beyond the anchor. The earlier ones are smaller by the initial prefix calculation. Each later affine sum offset is consequently bounded by \(2^{2^b}\), using \(7I+4<2^b\) with ample margin for the fixed factors in the six rows. Each emitted entry adds at least one exponent unit, so even the entire resulting geometric error after the split contributes less than one at the original anchor. Thus
\[
          |q_{\rm end}2^{4599-E_I}-q_*|<2^{42}.
\]
The anchor has 4,605 bits. In particular \(q_{\rm end}>2^{E_I}\). The encoded queue alone has \(3q_{\rm end}\) ones. A raw transition can add at most one 1 from the blank start, hence the number of executed raw transitions at this checkpoint exceeds
\[
            2^{E_I}>2^{\,2^e}>2^{\,2^{\,2^J}}.
\]

No later entry, including the distant multiplier-seven entry studied separately, is needed for this conclusion.

