# Scores from certified queues

The six basic modules use only the queue and raw machine developments. From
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
