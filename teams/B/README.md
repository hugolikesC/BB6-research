# Two-counter orbits for six-state machines

[Results, assumptions and reproduction](RESULT.md) · [Shared raw-machine proof](../../deciders/ternary/obstruction.md)

**Both blank-tape cases remain open in this work.** The statements below are necessary conditions and obstructions to certain proof methods. The indices refer to the [29 November 2026 holdout list](https://wiki.bbchallenge.org/wiki/Holdouts_lists).

| Line | Printed transition table | Start |
|---|---|---|
| 446 | `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | $(1,9)$ |
| 468 | `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | $(4,2)$ |

Both reduce to the map $(m,n)\mapsto(m-n,3n)$ for $m>n$ and $(m,n)\mapsto(3m+1,n-m)$ for $n>m+1$. A hit means reaching $(t,t+d)$ with $d=0$ or $1$. All prefix lengths here count strict updates of this map.

## What can be checked

| Result | Argument or implementation | Status |
|---|---|---|
| A hit requires $20D_d(t)>83\log_3t$, where $D$ is the maximum integer inverse depth. The last $\lceil20k/83\rceil$ letters and $d$ determine $t$ for a length-$k$ hit. | [Orbit](Orbit.lean), [Depth](Depth.lean), [Digits](Digits.lean) | Lean kernel from both raw tables, [axiom log](formal.log) |
| Both trajectories are live after $2^{26}$ updates. Any later hit would require $D_d(t)>4.15\log_3t+13{,}264{,}131$. | [Forward evaluator](orbits.py), [inverse replay](replay.py), [fingerprints](prefix26.json) | [Lean replay criterion and conditional implication](Blocks.lean), large computations outside Lean |
| $3^{D_d(t)}<t^4$ for every $2\le t<3^{28}$ on both diagonals | [Inverse search](inverse.md), [table](depth.tsv) | Finite exhaustive computation |
| A sharper quadratic upper bound $D_d(t)\le(3/(8\log_3 2)+o(1))(\log_3 t)^2$ | [Run estimates](runs.md), [adversarial examples](runs_check.py) | Written proof with [integer tests](runs.log) |
| A string of runs each taking a fixed positive fraction of the terminal trit length, separated by at most one letter, has total length at most 11 times that trit length asymptotically | [Subspace Theorem argument](scales.md), [support calculations](scales_check.py) | Written proof with [polynomial tests](scales.log) |
| Restrictions on eventual periodicity and long constant strings of low ternary digits, including $D_0((3^r-1)/2)\le3r-2$ for all $r\ge1$ | [Rational models](inverse.md), [repeated ones](ones.md) | Written proofs and integer checks |
| No nonempty safe inductive set recognized on synchronized digits in any fixed integer base | [Ternary proof](automatic.md), [complete components](automatic-lines.md), [sparse languages](automatic-sparse.md), [other bases and raw checkpoints](automatic-bases.md) | Written proof with [finite stress tests](automatic.log) |
| For an $n$-state candidate automaton on positive counter pairs a local error needs fewer than $36(n+1)^2$ paired digits | [Product construction and input format](witness.md), [error finder](digit_witness.py) | [Checked on 400 tables and both prefix tries](witness.log) |
| Repetition bounds, long gaps in certain safe covers, and an exceptional count for small starts hitting within a logarithmic window | [Patterns](patterns.md), [weighted count](counting.md), [weight verification](verify_weights.py) | Written proofs with numerical certificates |

The [verification script](verify.sh) can run the checks serially. From this directory, use `sh verify.sh quick` for Python alone, `sh verify.sh full` for the finite scans, or `sh verify.sh lean` for the formal results. The [reproduction section](RESULT.md#reproduction) gives dependencies, separate long replays and the exact input conventions.

The two machine accelerations are also present in [Google DeepMind’s cryptids repository](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction). The Lean proofs here import the local shared reductions. They do not import the external repository. See [targets and dependencies](RESULT.md#targets-and-dependencies) for the source comparison.
