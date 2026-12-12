# Scores from certified queues

The seven basic modules use only the queue and raw machine developments. From
`proof295`, build `Transfer295` and `reader.Read295` first, then run
`./score/build.sh` with Lean 4.19 and Std. The optional numerical modules
use the matching producer, reader and arithmetic certificates.

## The quantity counted

`HasScore c k` means that every sufficiently large symmetric window of
the actual tape contains exactly `k` ones, including the cell under the
head. It also requires that cells outside the window are blank. The proof
`HasScore.unique` gives uniqueness. The score here includes the final
write of one and the move into state Z.

At the terminal gate write \(N\) for the queue level, \(Q\) for the live
list, \(q_G\) for its sum and \(L_G\) for its length. Write
\(B_n=F_{n+3}-2\), with \(F_0=0,F_1=1\).
`Score295.lean` derives the following formula by counting the encoded
blocks on the two sides of the head after the last two transitions.

\[
 \sigma=16q_G-4B_N+L_G+17+\tau_N,\quad
 \tau_0=3,\quad\tau_1=7,\quad\tau_{n+2}=B_{n+2}+4+\tau_n .
\]

`Gate.score_balance` checks that the subtraction cannot truncate.
`tailOnes_eq`, in namespace `Bell295`, also gives
\(\tau_N=B_{N+1}+N+(N\bmod 2)+2\).

## Why the last queue can be so large

Use \(X(s)=B_{n+1}+x\) for a queue \(s=(n,Q,x)\). Its potential is
\(X(s)+\sum Q+|Q|\). The proof `Step.ledger` in `Ledger295.lean`
checks that a row emitting a list \(A\) raises this potential by
\(\sum A+2|A|\). Give a one-output row weight one, a two-output row
weight three and a four-output row weight six. These weights add to a
total \(w\) along the complete producer computation.

Let \(R\) count all emitted values, including those that will never be
read. Let \(K\) be the number of original entries consumed by the gate,
and \(D\) their original sum. The first item in a live queue is the only
item that may differ from its original value. A changed item is strictly
below the gate threshold, which can only increase until the next take.
Thus the gate's entire live queue is the unchanged suffix of the original
history. The theorem `Writes.gate_history_from` proves this fact.

For initial queue \(s_0\) of level \(n_0\), the two identities in
`Weighted.general_terminal` are

\[
 F_{N+4}=1+X(s_0)+D+K+R, \qquad
 2w+N+K=3R+n_0 .
\]

The constant \(1+X(s_0)\) equals 8 for the seed on line 295. It equals 13
for the four-entry seed on line 125.

`Envelope295.lean` checks two useful bounds across each of the six row
types and composes them. Put \(q_0=\sum Q_0\) and
\(c_0=n_0+\min(1,x_0-1)\). At the gate they give

\[
 q_G+4X_G\le(q_0+4X_G)2^w,\qquad q_0 2^d\le q_G,
 \qquad d+N+K=w+c_0 .
\]

This calculation uses integer inequalities on the queue. In particular,
the exponential factor for an advance, take or test need not be estimated
from the size of the entry being consumed.

## Computing the second binary length

`IsLength n k` asserts \(0<k\) and \(2^{k-1}\le n<2^k\).
`BinaryScale n r` asserts that the binary length of the binary length of
\(n\) is \(r\). Both values are unique. The proof `Writes.scale` in
`Magnitude295.lean` derives that second length from inequalities in
\(F_{N+4},D,K,N\) using the two identities and the bounds above.

Let \(q\) be the exact warm anchor's sum, \(e\) the sum of bits of
post-anchor marks consumed before the gate, and \(Q_*=q2^e\).
The variables \(w\) and \(e\) measure different parts of the run.
`Prefix295.lean` bounds \(D\) by summing each closed interval of the
producer's `Matches` relation. The bounds telescope because the increment
associated with a mark of width \(b\) is \((2^b-1)2^i\) at exponent
\(i\). The earlier warm emissions are bounded by their count times the
anchor's queue sum. These estimates give
\(999Q_*\le1000D\le1001Q_*\).

`Enclose295.lean` uses the existing exact integer-power estimates for
Fibonacci numbers and \(q\). It compares a ratio with a rational number
by raising both to positive powers, preserving the order. The numerical
checks are integral even for the final comparison to the thousandth.
The concrete intervals used in `Ratios295.lean` are as follows.

| Line | \(1000F_{N+4}/Q_*\) | \(1000q/2^a\) | \(a\) | Second binary length |
|---|---|---|---|---|
| 295 | [1890, 1911] | [1515, 1516] | 4603 | \(e+4605\) |
| 125 | [1375, 1380] | [1480, 1481] | 30714 | \(e+30714\) |

The theorem `BinaryScale.powers` makes the implications explicit. A
second length of \(r\) places the score in the half-open interval

\[
 [2^{2^{r-1}-1},\ 2^{2^r-1}).
\]

## Numerical dependencies

* `./score/build.sh Lower295` uses the complete jump pass, the writer,
  the warm reader and the comparison proof. Its `Check295.huge_halt`
  applies the simpler lower bound in `Growth295.lean`. It needs only the
  number of emitted values. Each certified prefix of length \(m\) gives
  \(644\cdot2^{\lfloor m/2\rfloor}\le\sigma\le T\) at the halt.
* `./score/build.sh Prefix295 Enclose295 Numeric295` requires line 295's
  `Guard295`, `writer.Anchor` and `gscore.Prefix`. The theorem
  `Check295.Scale295.score_bound` takes a terminal queue trace, its exact
  history split, level and producer match. It returns the actual raw
  score, the second binary length, and a double-exponential lower bound.
* The corresponding line 125 modules are in `../../proof125/score`.
  They use the same integer-power argument compiled against line 125's
  distinct arithmetic constants. Use the build script there so Lean
  resolves the correct modules.

The ratio theorems are implications. Supplying the exact gate index,
level and trajectory is the separate job of the replay and queue proofs.
None of these calculations asserts that either machine is maximal.

## Decimal length of the decimal length

Use `IsDecimalLength x d` for \(0<d\) and
\(10^{d-1}\le x<10^d\). The predicate `DecimalScale x T` applies this
definition twice. The values in [scales.json](scales.json) give the
exact second lengths in decimal notation. In particular, the value of
\(T\) for line 295 itself has 251 decimal digits. See the line 125
[scale file](../../proof125/score/scales.json) for its 3,890-digit
counterpart.

The proof in `Decimal295.lean` only needs a mixed-base power comparison
in addition to the binary estimates. Let \(r\) be the second binary
length. For line 295 put \(b=r\), and for line 125 put \(b=r+1\).
The numerical certificates establish

\[
             10^T\le 2^b,\qquad 2^{r+2}\le 10^{T+1}.
\]

For the lower estimate, line 295 has
\(2^{r-1}-1\ge 4\cdot10^{T-1}\). Line 125 needs a sharper bound.
The exact ledger and the ratios above give \(5d\ge4\cdot2^r\), where
\(2^d\) is a lower bound on the score. In either case,
\(10^{10^{T-1}}\le\sigma\). For the upper estimate, the second
mixed-base inequality implies
\(2^r-1\le3(10^T-1)\), and hence
\(\sigma<10^{10^T-1}\). Those inequalities place the decimal length
strictly below \(10^T\) and at least \(10^{T-1}\).

The mixed-base comparison is integral. If
\(2^l\le 10^p\le2^u\) for \(p>0\), its two checks are just
\(uT\le bp\) and \((r+2)p\le l(T+1)\).
`DecimalCert295.lean` uses 2,240 binary squarings. Its
[line 125 counterpart](../../proof125/score/DecimalCert125.lean) uses
the same power bound at 26,880 bits of precision via the binomial
enclosure from that line's comparison proof.

## Final assembly and checks

`Final295.lean` supplies the exact trajectory from `gscore.Gate` to the
ratio theorem. The unconditional theorem
`Check295.Scale295.score295` certifies a first blank-tape halt after
\(n\) transitions and an actual score \(k\) with
\(2^{2^{10^{250}}}<k\le n\).
`Check295.Scale295.full_score295` in `Result295.lean` states both exact
second lengths for the same run. These assertions describe one machine.

Run `./score/build.sh --all` from `proof295` after building the raw
machine, comparison, writer, warm reader, jump certificates and
`gscore.Gate`, `gscore.Digits` and `gscore.LowScore` for line 295. The seven basic modules can be built separately
before compiling the dependent `gscore` modules. The shell script accepts
module names to check individual files. Use `LEAN` to choose an executable
when Lean 4.19 is not on the path.

Run `python3 -B verify_scales.py` from this directory for a separate
integer check of both numeral transcriptions, the two power conversions,
and the leading digits of line 125. Its lower and upper logarithmic bounds
are produced by repeated downward-rounded squaring of reciprocal ratios.
The Lean proofs work independently of Python. Running
`python3 -B emit_decimal.py` reproduces both calibration sources, scale
files, and the line 125 hexadecimal prefix from the numerical transcripts.

## An explicit integer for the score

The recursion in `Value295.lean` takes a queue and a budget of steps.
`nextQueue` computes the next queue by inspecting the level, register
and front entry. The recursion stops when this function returns no
successor. Its behavior on unreachable inputs is immaterial to the
theorem. Each certified row has the indicated successor and emits at
least one entry. A queue at the gate has no successor. The terminal
ledger bounds the total number of emissions by \(F_{N+4}\).

Consequently `scoreAt seed hitLevel` denotes the actual integer score.
It applies the exact count above to the queue reached by this bounded
recursion. The expression is finite but much too large for ordinary
evaluation. Its size and endpoint digits come from separate proofs.

The theorem `Check295.Scale295.exact_ones295` in `Exact295.lean`
certifies the exact value together with the length, its two second
lengths, the first 3,048 bits and the last 3,072 bits. The equality
uses the very same terminal queue as the arithmetic certificates in
[`gscore`](../../teams/G/gscore). No step of this verification needs
the expanded integer.

## Joining the exact clock

After the main score build, run `python3 -B check_lean.py --timed-only clock`
from `teams/G` to build [`gtime.Exact`](../../teams/G/gtime/Exact.lean). Then
run `./score/build.sh Clock295` from `proof295`. The theorem
`Check295.Scale295.timed_digits` in `Clock295.lean` uses uniqueness of
first halt to identify the computation above with the one timed by
`Check295.Exact.exactTime`. Its exact duration is

\[
  53561+\operatorname{elapsed}(F_{N+4}, \text{seed}).
\]

Here `elapsed` adds the exact cost of each completed queue step and the
final gate, including the transition into state Z.
