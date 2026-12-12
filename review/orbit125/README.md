# Exact threshold comparisons for line 125

The machine is `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---`.
This component of the project concerns a universal arithmetic step of
the reader. The raw reduction, producer, finite cursor trace and reader
simulation are separate obligations. See [the family replay](../family/README.md)
for the independent computational audit and for the index shift between
the first three-item configuration and the four-item one.

Here we start at level 2 with queue \((4,12,26,49)\) and parameter 6.
After 20,480 further emissions the producer is at level 18 with
parameter 8,850, the queue sum \(q\) has 30,715 bits, and the projected
reader is at level 48,586 with one test pending.
[anchor125.py](anchor125.py) recomputes these values. The first output
49 is included in the initial queue, which accounts for the one-event
difference from the three-entry anchor.

The public statement is [Geo295.lean](Geo295.lean)'s
`Check295.Comparison`. The module names mirror those used for line 295
because the two formal developments are compiled in separate Lean
search paths. Here the required hypotheses are
\[
 48000\le n,\quad n+100\le H=2^{13050},\quad 0\le t\le2,
 \quad 0\le m\le H,\quad 1\le b\le3,
\]
\[
 d=2^b-1,\qquad d(q-m)2^e\le v\le d(q+m)2^e,\qquad
 y=nM-C-eP\ge tM .
\]
The intended writer margin is \(m=2^{13000}\). The exponent \(e\)
has no size restriction. The scale is \(P=2^{26880}\).
The conclusions about crossing, the next nonnegative phase and
the exceptional-strip guards are exactly those in
[the comparison statement for the family](../orbit295/proof.md#statement).

## A short integer proof for a large logarithm scale

For each positive ratio \(a/b\) used by the comparison, the proof checks
natural-number endpoints
\[
  2^l b^P\le a^P\le 2^u b^P .
\]
The powers themselves would be impractical to expand. The certificates
use a common base \(B=(D+1)/D\), with \(D=2^{27392}\). Put
\(r=192\). For each ratio the generator proposes two integers \(L,J\)
and the checker proves
\[
 B^{L2^r}\le a/b\le B^{J2^r}.
 \tag{1}
\]
Once these are known for both the ratio and 2, the target bounds follow
from the two small products \(J_2 l\le LP\) and \(JP\le L_2 u\).
In the actual integer proof all denominators are cleared.

Here is how to check (1). Define integers \(Z(n,j),N(n,j)\) by
\[
 Z(0,j)=N(0,j)=1,\quad
 Z(n+1,j)=D(j+1)Z(n,j+1),
\]
\[
 N(n+1,j)=Z(n+1,j)+(n+1)N(n,j+1).
\]
One induction gives \(Z(n+1,j)=D(j+n+1)Z(n,j)\). A second gives
\[
 (D+1)N(n,j)=D Z(n,j)+N(n,j+1).
\]
Indeed, substituting the recurrences and the induction hypothesis leaves
\(Z(n+1,j)+(n+1)D Z(n,j+1)=Z(n+1,j+1)\), exactly the two formulas for
\(Z\). Hence \(N(n+1,0)=(n+1)(D+1)N(n,0)\) and
\[
 N(n,0)/Z(n,0)=B^n .
\]

The useful feature is the short tail recurrence for \(R=N/Z\),
\[
 R(n,j)=1+\frac{n}{D(j+1)}R(n-1,j+1)\quad(n>0).
\]
For \(2n\le D\) we have \(1\le R(n,j)\le2\) by induction.
Consequently a computation may stop after just 192 terms at the
interval \([1,2]\). Work back up the recurrence at fixed-point scale
\(D\), rounding down for a lower bound and taking the rounded-down
value plus 1 for an upper bound. Lower bounds do not need \(2n\le D\).
This argument in [Binom295.lean](Binom295.lean) never constructs a
factorial. It only needs the integer products and quotients along the
first 192 levels of the recurrence.

Now square both bounds 192 times, truncating in the same directions at
scale \(D\). This gives a lower bound for \(B^{J2^r}\) and an upper
bound for \(B^{L2^r}\). Compare the former to \(a/b\) from above and
the latter from below, which suffices to prove (1).
[Pow295.lean](Pow295.lean) contains these lifting and comparison lemmas.
The use of \(D\) as both a denominator in the base and a fixed-point
unit is a convenience only. The proof works with independent values.

## Fibonacci calibration

Write \(X_{i,0}=F_i\) and \(X_{i,j}=F_{i+j}-F_i\) for \(1\le j\le5\).
The [initial data](Fast295.lean) now begin at index 20,000. The six
bounds for \(X_{20000,j}\) have centers \(20000M+s_j\) and half-width
100,000 with the same shifts as in
[the earlier proof](../orbit295/proof.md#extending-six-short-certificates-to-the-whole-trace).
The two ratios bracketing positive recurrence growth have denominator
\(2^{26981}\). The 12 certificates in [Start295.lean](Start295.lean)
are for 2, these two ratios, \(q,3,7\) and the six starting data.
The checked recurrence gives endpoints no further than
\(E=H+100000\) from the corresponding centers throughout the required
index range. The approximants in [Gap295.lean](Gap295.lean) verify the
six integer modular separations with gap \(G=2^{13300}\).

## Why the additive buffer still works

A scaled log gap of *only one unit* would be too small to account for the
writer margin here. Instead put
\[
  R_0=2^{13200},\qquad p=2^{13680},\qquad P=pR_0 .
\]
We checked \(G\ge2E+R_0+1\). Thus, for the smaller value \(y_0\) and
larger value \(x_0\), the endpoints imply
\[
  2^{R_0} y_0^P < x_0^P.
\]
If \(2 y_0^p\ge x_0^p\), raising to the power \(R_0\) contradicts this
inequality. It follows that \(2 y_0^p < x_0^p\), now with a small enough
power for the additive buffer lemma. Set \(W=2^{13060}2^e\). Then
\[
 (2p+1)W\le dq2^e,\qquad 7H2^e+101\le W.
\]
Exactly as in the [earlier buffer argument](../orbit295/proof.md#keeping-signs-after-rounding),
we obtain \(y_0+W<x_0\). Every directed comparison therefore holds by
more than 100 even after replacing the nominal entry \(dq2^e\) by the
actual entry \(v\). See [Bounds295.lean](Bounds295.lean). The threshold
translations and the selection of the cut use the same algebra as for
line 295.

## Replay

From this directory run [check.sh](check.sh) using Lean 4.19, after
building the shared reader modules `Queue295`, `Valid295`, `Control295`,
`Ghost295` and the line-125 `writer.Interface`. After also building
`jumps.Lift295` and `writer.Definitions` for line 125, the integration
check is `./check.sh WithLift295`. The build uses the serialized Lean
wrapper by default. Set `LEAN` to a direct executable for standalone use.

No generator is invoked by Lean. To regenerate the literal inputs use
`python3 anchor125.py`, `python3 writeFast.py`, `python3 writeGap.py`
and `python3 writeStart.py` in this directory. The auxiliary exponents
were chosen with the integer log estimator of [the independent replay](../family/replay.py).
The proof only needs the certified inequalities for the proposed values.
[check_calibration.py](check_calibration.py) independently checks all 12
Horner and repeated-squaring enclosures from the proposed literals. It
uses integer arithmetic and a separate doubling implementation for the
initial Fibonacci values.

The comparison and writer integration theorems have both been verified
using Lean 4.19.0. The [terminal check output](lean-check.txt) shows
that the reported axiom sets contain only `propext`, `Classical.choice`
and `Quot.sound`.
