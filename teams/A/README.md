# Proof review for three six-state machines

[Findings, line references and open questions](RESULT.md) · [Conditional entropy proof](entropy.md) · [Projection lemma](window.md) · [Semilinear obstruction](rays.md) · [Phase tests](phase.md)

The review covers Antihydra and two machines reducible to the same guarded map on pairs of integers. **None of their three blank-tape outcomes is settled here.** The formal results identify exact stopping criteria and rule out a family of proposed proofs of nonhalting.

## Which results are checked?

| Evidence | Result | Files |
|---|---|---|
| Lean 4.19.0 | The 36 actions in the three identifiers match the tables used by the integer-tape interpreter. The relative tape encodings preserve each step and the halt state. | [Snapshot](Snapshot.lean), [Raw](Raw.lean) |
| Lean 4.19.0 | A safe semilinear set misses arbitrarily late blocks of any fixed length on every infinite positive guarded path. Every pair of safe flag sections misses a reached checkpoint of the corresponding machine. | [Samples](Samples.lean), [Gaps](Gaps.lean), [Checkpoints](Checkpoints.lean) |
| Lean 4.19.0 | Each halting criterion holds for a literal string interpreter. On either two-counter machine an invariant on absolute configurations cannot have semilinear projections at both checkpoint flags. | [Literal](Literal.lean) |
| Written mathematics, awaiting independent review | For $m=\lfloor\log_2 X\rfloor$, the statistical Antihydra bound extends through $2.721m$. The argument also bounds the number of exceptional dyadic blocks of lengths, without locating them. | [Conditional entropy](entropy.md), [Shifted window](window.md), [Exceptional scales](scales.md) |
| Written mathematics, awaiting independent review | A fixed safe semilinear set receives $O_S(\sqrt{N/\ln(2+N)})$ visits per $N$ consecutive arithmetic points. The phase obstruction also handles real linear comparisons. | [Return times](returns.md), [Modular balance](rays.md), [Phases](phase.md) |
| Finite checks | Collision counts, exact bounds, modular periods, strict guards, directions, comparisons and raw transition counts. | [Test inventory](RESULT.md#proof-engineering-and-independent-replay) |

The fresh [16-module replay](build.log) passed without the optional 515-row source. The [Python checks](tests.log) also passed with that source. The two Python outputs differed only in the reported source check.

## Reproduce

Use Python 3.9 or newer with assertions enabled. For the formal replay use Lean **4.19.0** with its standard library on the executable search path. The optional `LEAN` environment variable selects the executable. There are no package downloads or generated machine inputs.

From the repository root, run the complete check using

~~~sh
sh teams/A/check.sh
~~~

To run just one part, choose either command below.

~~~sh
sh teams/A/check.sh --python-only
sh teams/A/check.sh --lean-only
~~~

Without a POSIX shell, run the individual Python programs below from this directory. The last one invokes Lean. Each command should exit with status zero.

~~~text
python3 -B check_bounds.py
python3 -B test_words.py
python3 -B test_classes.py
python3 -B scale_check.py
python3 -B check_entropy.py
python3 -B test_entropy.py
python3 -B test_pairs.py
python3 -B test_returns.py
python3 -B test_phases.py
python3 -B test_raw.py
python3 -B rebuild.py
~~~

The Python tests run on this directory alone. [test_raw.py](test_raw.py) compares the supplied IDs with the Lean source. If the repository also contains `sources/515.txt`, the test checks the three row numbers against it and reports doing so. Otherwise it reports that this additional check was skipped.

The Lean replay needs the following source files from this repository in their existing positions.

* [dynamics/Antihydra.lean](../../dynamics/Antihydra.lean)
* [deciders/ternary](../../deciders/ternary/) modules `Machine`, `Sweeps`, `Pair`, `Line446`, `Line468`, `Vertical`, `Quadrant`, `Narrow` and `Invariant`.
* The Lean files in this directory, in the order specified by [rebuild.py](rebuild.py).

The driver uses a fresh build directory and a single Lean worker. It prints SHA-256 hashes, checks for required axiom reports and rejects dependencies other than `propext`, `Classical.choice` and `Quot.sound`. The expected final line is `Clean build passed`. The output logs are records of a run and are never inputs to the proofs.

## Sources and scope

The three literal inputs come from [mxdys’s 29 November 2026 list](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt), rows 33, 446 and 468. The archived file used for the review had SHA-256 `7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca`. Each `---` is interpreted as a counted move writing 1, moving right and entering absorbing state Z. The conclusions concern stopping, with no maximizing score assumption.

The checkpoint families draw on [Google DeepMind’s fixed-arity reductions](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction). This directory uses the repository’s own [counter reduction](../../deciders/ternary/obstruction.md) and [Antihydra proof](../../dynamics/Antihydra.lean). The analytic arguments build on the [signed-difference note](../../dynamics/horizon.md) and the [overlapping-window bound](../../dynamics/overlap.md). They depend on the rational $p$-adic Subspace Theorem. The [report](RESULT.md#prior-work-scope-and-continuation) and the individual proofs give references and distinguish source comparisons, mathematical arguments and executable verification.
