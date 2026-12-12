# Exact comparisons for the compressed reader

This note gives the integer proof behind [the comparison theorem](Compare295.lean).
The independent Python audit uses ordinary logarithms as mathematical
notation. The formal proof derives every needed inequality from natural
number powers and the Fibonacci recurrence.

## Statement

Write \(F_0=0,F_1=1,F_{i+2}=F_i+F_{i+1}\), \(B_i=F_{i+3}-2\) and
\(J_i=F_{i+5}-i\). Use the constants in [Geo295](Geo295.lean). In
particular \(P=2^{2240}\), \(H=2^{850}\), \(C=L+A-5M\), with the
anchor sum \(q\) after 3,072 new outputs. All constants are explicit
integers. Set \(D_1=0\) and take \(D_3,D_7\) from the same file.

For \(7000\le n\le H-100\), \(0\le t\le2\), \(e\ge0\),
\(b\in\{1,2,3\}\), \(d=2^b-1\), suppose
\[
 d(q-H)2^e\le v\le d(q+H)2^e,\qquad y=nM-C-eP\ge tM.
\]
The formal input allows any narrower symmetric margin. Its parity field
has no influence on this comparison.

Take \(k\) equal to one plus the count of thresholds in row \(d\)
strictly greater than \(y\).

| \(d\) | Thresholds |
|---:|---|
| 1 | \(M\) |
| 3 | \(D_3+M,D_3-M\) |
| 7 | \(D_7+M,D_7-M,D_7-M-P,D_7-2M-A\) |

Then \(1\le k\le5\), \(y+kM\ge bP\), and
\[
  J_{n+k-1}\le J_n+v+t<J_{n+k}.
\]
If \(t>0\), \(b=3\) and \(y-tM<D_7-M-P\), then
\(2B_{n-t+3}\le v\). Otherwise, for every \(0\le j<t\), let
\(r=n-t+1+j\) and \(w=v+j\). At least one interval below contains \(w\).
\[
  w<B_r,\qquad B_r+2\le w\le B_{r+2}-2,\qquad
  B_{r+2}+1\le w\le2B_{r+2}-2 .
\]
This last part excludes the exceptional strips where the queue transition
would fail. The statement uses all signs of strict inequalities exactly,
including the choice at a threshold.

## A logarithm certificate with no real numbers

For natural \(l,u,a,c\) the notation \([l,u](a/c)\) means
\[
  2^l c^P \le a^P \le 2^u c^P .
\]
The same notation with another indicated exponent is used in
[Log295](Log295.lean). To certify a lower bound, fix an integer
\(h\) with \(2^h c\le a\), and use precision \(D=2^{2496}\). Initialize
\(x=\lfloor aD/(2^h c)\rfloor\ge D\). At a step compute
\(z=\lfloor x^2/D\rfloor\), then use \((x',h')=(z,2h)\) if
\(z<2D\) and \((\lfloor z/2\rfloor,2h+1)\) otherwise.
In both cases \(x'\ge D\) and
\[
  2^{h'} x' D\le (2^h x)^2 .
\]
Thus after 2,240 steps the final \(h\) is a certified lower bound.
Taking \(s\) with \(a\le2^s c\) and running the same calculation on
\(2^s c/a\) gives a lower bound \(h_*\) for the reciprocal factor,
so \(sP-h_*\) gives an upper bound for the original ratio. This
calculation needs only modest integer sizes at each squaring.

## Extending six short certificates to the whole trace

Define
\[
  X_{i,0}=F_i, \qquad X_{i,j}=F_{i+j}-F_i\quad(1\le j\le5).
\]
For fixed \(j\) this sequence obeys the Fibonacci recurrence with
nonnegative values. Set
\[
  (s_0,s_1,s_2,s_3,s_4,s_5)
  =(-A,-A-M,-A+M,-A+M+P,2M,\texttt{last}).
\]
The explicit integer `last` in [Start295](Start295.lean) only needs to
satisfy the bounds there. [Fast295](Fast295.lean) checks exact values at
5,000 and 5,001 using the addition identity for Fibonacci pairs. For each
\(j\) the preceding algorithm certifies
\[
 [5000M+s_j-10000,5000M+s_j+10000](X_{5000,j}).
\]
It separately certifies \([M,M+1]\) for both \(R/D_0\) and
\((R+1)/D_0\), where \(D_0=2^{2341}\) and \(R\) is the literal
integer `r` from [Start295](Start295.lean). Direct integer products give
\[
 R^2\le D_0^2+RD_0,\qquad (R+1)^2\ge D_0^2+(R+1)D_0,
 \quad RX_{5000,j}\le D_0 X_{5001,j}\le (R+1)X_{5000,j}.
\]
Induction on the recurrence proves
\[
 X_{5000,j}R^a\le D_0^aX_{5000+a,j}\le X_{5000,j}(R+1)^a.
\]
Indeed the two bounds at adjacent levels combine with the corresponding
quadratic inequality to give the bound at the next level.
Multiplying the certificates, then cancelling the positive denominator,
gives for \(5000\le i\le H\)
\[
 [iM+s_j-E,iM+s_j+E](X_{i,j}),\qquad E=H+10000 .
\]
The proof in [Fib295](Fib295.lean) carries the narrower, nonnegative
natural endpoints directly. The exact exponent factor \(2^a\) shifts
both endpoints by \(aP\).

The same calculation for \(q,3,7\) yields
\([L,L+1](q)\) and \([D_d,D_d+1](d)\) including the trivial case
\(d=1\). Thus \(x_*=dq2^e\) has center \(D_d+L+eP\) and error at
most two. All centers therefore have error at most \(E\).

## Keeping signs after rounding

Let \(G=2^{1280}\). For the positive integers \(U,V\) supplied in
[Gap295](Gap295.lean), put \(T=|VM-UP|\). For each
\(K\in\{C+D_d,C+D_d-A:d=1,3,7\}\), check
\[
 HT+VG < VK-aP < P-HT-VG,\qquad a=\lfloor VK/P\rfloor .
\]
If \(0\le j\le H\) and \(z\) is any integer, then
\[
 V(jM-K-zP)=j(VM-UP)-(VK-aP)+(jU-Vz-a)P.
\]
When the final integer coefficient is nonpositive this expression is less
than \(-VG\). Otherwise it exceeds \(VG\). In particular the center
difference has magnitude at least \(G\) wherever it has this form.

The center of \(X_{n+5,k}\) less that of \(x_*\) equals
\(y+A+s_k-D_d\). For \(1\le k\le4\) these differences are covered by
the six checks above. For \(k=5\), the checked inequality
\(A+s_5-D_d\ge G\) suffices. At a special test one compares
\(F_{r+3},F_{r+5},2F_{r+5}\) against \(x_*\). The corresponding
center differences also have the displayed form, with \(j=r-2,r,r\)
respectively and \(K=C+D_d\). Every index is in the required range
by the hypotheses on \(n,t\).

As \(G\ge2E+2\), the smaller value \(a\) and larger value \(c\)
satisfy \(2a^P<c^P\). To see how much room this gives, let
\(W=2^{860}2^e\). Direct products show \((2P+1)W\le x_*\).
If \(c\le a+W\), then \(2PW\le a\), regardless of which of \(a,c\)
equals \(x_*\). Consequently
\[
 c(2P)\le a(2P+1),\qquad (2P+1)^P\le2(2P)^P.
\]
The latter follows by induction from
\((m+1)^i(m-i)\le m^i m\) for \(i\le m\), setting \(m=2P,i=P\).
These inequalities would yield \(c^P\le2a^P\), a contradiction.
Hence \(c>a+W\). The actual queue item differs from \(x_*\) by at
most \(7H2^e\), so every comparison retains a strict additive margin
greater than 100 after substitution. This argument in
[Bounds295](Bounds295.lean) needs no analytic estimate.

## Reading off the answer

The threshold sign for \(k=1,2,3,4\) changes at
\(D_d+M,D_d-M,D_d-M-P,D_d-2M-A\), respectively. The omitted tests
are already positive for \(y\ge0\). The fifth test is always positive.
At the first positive test \(X_{n+5,k}>v+100\), which yields the strict
upper bound for \(J\) since \(k+t\le7\). The preceding negative test
gives the lower bound, trivially true at \(k=1\). Substitution at the
lower endpoint of each chosen interval verifies \(y+kM\ge bP\).

At a special test the doubled threshold has center difference
\[
  y-tM+M+P-D_d+jM .
\]
At \(j=0\) this is negative exactly in the claimed terminal case,
using \(D_3\le M+P\). Otherwise it stays nonnegative. In that case
the signs of the two undoubled comparisons select the safe interval,
with the additive margin covering all shifts from \(F\) to \(B\)
and from \(v\) to \(v+j\). The final argument is in
[Threshold295](Threshold295.lean), [Guard295](Guard295.lean) and
[Compare295](Compare295.lean).

## Replay

Build the project dependencies `reader/Queue295`, `reader/Valid295`,
`reader/Ghost295`, `reader/Control295` and `writer/Interface` first.
Then run [check.sh](check.sh). Set `LEAN` to a Lean 4.19 executable if
the project copy is unavailable. The three Python files with prefix
`write` regenerate literal tables for convenience. They play no role in
the kernel proof.

The optional integration file [WithLift295.lean](WithLift295.lean)
additionally imports `jumps.Lift295` and `writer.Definitions`. It verifies
that the writer's sum is exactly the anchor used here and its chosen margin
satisfies the comparison bound. After those two imports are built, run

```sh
./check.sh WithLift295
```

Both `Check295.comparison` and `Check295.lift_writer_entries` passed Lean
4.19 with axiom list `[propext, Classical.choice, Quot.sound]`. The latter
still takes the writer's matching proof, a length bound and a cursor
execution through the gate as inputs.
