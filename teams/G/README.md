# Line 295 of the 515-machine snapshot

The six-state binary table

```text
1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---
```

**halts from the blank tape.** [Solved295.lean](../../proof295/Solved295.lean) proves a first halt with the final transition counted. The final action for counting ones is `1RZ`. This result classifies the one printed table. It gives no upper bound on either six-state Busy Beaver maximum.

[RESULT.md](RESULT.md) gives the proof, parameters and verification status. The main decomposition is into a chronological queue producer, a reader driven by Fibonacci thresholds and an integer acceleration for long runs of identical pairs. The producer can certify the relevant entries long before the reader consumes them. Its tenth multiplier-seven event supplies the decisive entry.

## Reproduce the arithmetic

Use Python 3.10 or newer with no third-party packages. Run these commands inside `teams/G`. Assertions must be enabled.

```sh
python3 verify.py
python3 -m unittest -v test_certificate test_extent test_clock test_artifacts
python3 extent.py
python3 aging.py
python3 prior.py
```

`verify.py` prints the exact emission index and gate level. It works with the embedded table. If `sources/515.txt` is available at the repository root it also checks the line number. The tests regenerate the candidate Lean constants in memory and compare them byte for byte with the published source. `prior.py` is a separate provenance audit. It reports skipped checks when optional archived metadata or third-party sources are absent. No command downloads data.

## Compare with direct tape execution

With a C++17 compiler, run

```sh
mkdir -p scratch
c++ -std=c++17 -O3 -Wall -Wextra raw_check.cpp -o scratch/paths
python3 clock_check.py scratch/paths
```

The 74 direct runs check startup, early queue rows, individual branch boundaries and artificial gates. The symbolic clock comparison covers the durations and final counts of ones. It does not simulate the full orbit. `python3 cost_audit.py` additionally needs the sibling `proof295` source tree to check the inventory of raw macro calls.

## Lean proof components

The local modules target Lean 4.19.0 and Std. `./build-lean.sh` rechecks the writer from the group's `reader/Queue295.lean`. It uses a serial wrapper if available, or `lean` on the executable search path. The `LEAN` environment variable can specify the executable. For a complete check of the first-halt proof from source, run `python3 check_lean.py halt`. This rebuilds the matching arithmetic, raw and writer dependencies in `scratch/kernel`. Use `python3 check_lean.py --plan halt` to list the source files without compiling. The [group notes](../../proof295/RAW.md) explain the raw proof and its generator checks. Avoid mixing proof trees for different tables, since some module names coincide.

* [BRIDGE.md](BRIDGE.md) explains the raw-machine reduction. [writer/](writer/) implements the proof of all 6,241 compressed records.
* [CLOSED.md](CLOSED.md) covers the strengthened endpoint, original consumed sum, and low-bit analysis. [AGING.md](AGING.md) bounds the queue sum using each entry's position. [gscore/](gscore/) contains these extensions. See [the status by module](RESULT.md#6-what-has-been-checked) before relying on a particular theorem.
* [CLOCK.md](CLOCK.md), [COST.md](COST.md) and [SIZE.md](SIZE.md) derive the exact symbolic duration and bit lengths. The [Lean clock](gtime/Exact.lean) proves the first halt at the exact arithmetic time. Run `python3 -B check_lean.py clock` to check it and the raw row fixtures. [time_port.py](time_port.py) generates the strengthened word proofs from the local Apache-licensed group port. The matrix acceleration remains a paper calculation with finite tests.

## Attribution

The [dated holdout lists](https://wiki.bbchallenge.org/wiki/Holdouts_lists) identify the table. The [Google DeepMind Cryptids word-run reduction](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH) supplies the earlier macro descriptions, predictors and Fibonacci thresholds. The shared port documents the adapted sources in its [NOTICE](../../proof295/NOTICE) and [Apache 2.0 license](../../proof295/LICENSE). [BusyCoq's TM226](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/Eqv_v3.v#L4651-L4666) provides a separate halting equivalence.

This directory contributes the explicit writer and reader separation, a finite synchronized arithmetic verifier, the formal writer, the endpoint and score analysis, and the independent clock calculations. The raw transfer, general queue reader, comparison, jump and score libraries come from the shared proof tree. The extensions in `gscore/Read.lean`, `Trace.lean` and `Walk.lean` adapt those local proofs to retain an exact endpoint. Source references and the limits of the priority check are recorded in [RESULT.md](RESULT.md#7-scope-of-the-prior-work-check).
