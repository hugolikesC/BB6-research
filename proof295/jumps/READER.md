# Connecting the integer cursor to the queue

The module `Lift295.lean` supplies `Check295.lift`. Its two semantic inputs are a producer certificate `Matches` and a comparison theorem `Comparison`. Given the size and margin bounds, the finite cursor proof `Pass start ms` then implies `Bell295.ReadCert 7558 2 vs` on the producer's actual values. The induction keeps the exact state

```text
r = (n + 3*((height n - t) mod 2)) mod 6
y = n*M - C - e*P
t = number of pending tests
```

The additional inequality `t*M ≤ y` is propagated by the lower bound on the selected cut. The level increases by at most seven at each step, five from the cut and two from the pending tests. At a reported hit the comparison proves that test zero already reaches the gate. At every other mark the comparison supplies all the safe strips and the exact crossing, while `Bell295.tax_identity` supplies the new residue and pending count.

`Length295.lean` calculates the size bound from the number of batches and each repetition count. The append lemma `countMarks_combine` permits separate checks of short literal lists. No expanded run has to be allocated.

## High periods

`High295.lean` concerns the literal discrete cursor alone. When a pair starts at `y ≥ 5*M`, each of the two single steps has cut one. At the first step this follows from `D3 + M ≤ 5*M`. The second step begins at or above `y + M - 2*P ≥ M`. The table lists the cycles of the resulting map. The increments in the third column are successive level changes per pair, taken in the indicated rotation.

| Parity | Residues in order | Increments | Drift per period |
| --- | --- | --- | --- |
| 0 | 1, 5, 4 | 4, 5, 3 | `12*M - 9*P` |
| 1 | 1, 3 | 2, 4 | `6*M - 6*P` |
| 1 | 2, 5 | 3, 3 | `6*M - 6*P` |
| 1 | 4 | 6 | `6*M - 3*P` |

For each starting residue, take the minimum of the offsets at the pair starts inside one period. Its negative added to `5*M` gives the threshold `need`. For instance, from residue 4 of the even cycle the offsets are `0`, `3*M-3*P` and `7*M-6*P`. A negative drift `delta` permits up to

```text
1 + floor((y-need)/(-delta))
```

complete periods when `y ≥ need`. Equality at the final permissible start is allowed. A positive drift needs only the first threshold check. In all cases the count is capped at the available number of complete periods. The theorem `high_correct` includes the last value of `t`, which matters for any gate immediately following a jump.

The jump may return zero. This covers transient residues, an insufficient number of available pairs and a failed threshold test. A separate execution proof chooses the next action in such cases. The jump theorem places no precondition on its cursor or count.
