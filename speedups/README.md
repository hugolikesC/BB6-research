# Faster ways to run and verify six-state machines

Start with the [64-cell simulator](../tiles/flat.cpp) for short prefixes of arbitrary tables. For the families below there are stronger shortcuts that use the structure of a specific machine. Every number is a count of raw transitions unless marked as a return, update or iteration. No finite run alone proves nonhalting.

## Reproduce the main results

From the repository root, use Python 3.10 or later with assertions enabled. The second and third commands also need a C++17 compiler. They build in a temporary directory. Each command includes the preceding checks.

~~~sh
python3 -B speedups/check.py
python3 -B speedups/check.py --run
python3 -B speedups/check.py --whole
~~~

The first command checks the index, saved clocks, sample comparisons, three large countdown receipts and the list of proof packs. The second compiles the simulators, runs 5,561 different cases in each mode, regenerates the 64-bit CSV, times the three sweep machines against literal execution, repeats the countdown calculation and checks two implementations of the final line 135 calculation at the supplied phase. The third adds 5.15 billion individual transitions of direct simulation and checks every visited cell for the 515 inputs at all four literal tile sizes. For the much larger phase calculation and formal proofs, use the separate instructions below.

[Earlier complete replay](verified.txt) records the tests above. It predates the extra index entries for the repeated sweep engine and the compound-operation search. The [repeated sweep check](../review/strips/README.md) has its own short verification command.

For the [112 long prefixes](../review/prefixes/README.md), run `python3 -B review/prefixes/verify.py`. The [self-contained archive](../certificates/BB6-112-prefixes.zip) includes all witnesses and the standard-library Python verifier. [Replay output](../review/prefixes/checked.txt) includes a second check at $2^{96}$ for two of these starts.

## Tape simulation

| Technique | What it skips | Results and checks |
|---|---|---|
| [Repeated sweeps](../teams/I/strips.cpp) | A [linear change in run lengths](../teams/I/affine.hpp) preserves control through a checked interval of repetitions. The head position can be quadratic in the copy number. | [88 complete tapes](../review/strips/checked.tsv) at exactly $2^{60}$ steps each. [Certificates](../review/strips/prefixes.cert), [independent verifier](../teams/I/verify.py), [driver](../review/strips/check.py), [replay](../review/strips/replay.txt), [literal tests](../review/strips/literal.txt). |
| [Return histories](../teams/I/returns.cpp) | [Concatenate](../teams/I/path.hpp) paths whose final and initial states and all overlapping tape bits agree. Any path can be reused. | [24 additional starts](../review/prefixes/paths.tsv) at $2^{60}$ steps each. [Independent verifier](../review/prefixes/verify.py) and [audit](../teams/I/audit/RETURNS.md). |
| [Paired carries](../teams/S/infer/README.md) | [Find digit and spacer rules](../teams/S/infer/synth.py) for two counters with different encodings. Count every carry by dividing incoming visits by two with the initial bit included. | Lines 67 and 237 through [$2^{96}$](../review/prefixes/carry96.jsonl). [Guard checks](../teams/S/infer/guard.py), [signed-tape replay](../teams/S/infer/replay.py) and [tests](../teams/S/infer/test_paired.py). |
| [Overlapping intervals](../teams/I/arches.cpp) | [Cache repeated exits](../teams/I/halo.cpp) with the incoming state and read region fixed. | [Audit](../teams/I/audit/INTERVALS.md) and [boundary tests](../teams/I/audit/edges.py). |
| [Word cache](../tiles/flat.cpp) | Reuses a previously completed visit to a word of 8, 16, 32 or 64 cells. A miss descends to smaller words. | [515 complete tape comparisons per width](../tiles/verification.txt). At width 64, [637,796 literal steps](../tiles/flat64.csv) and 114,929,861 interval calls cover 5.15 billion steps. |
| [Recursive intervals](../tiles/tiles.cpp) | Uses an ordered pair of exact words to stand for a twice-longer interval. A repeated local state allows whole cycles to be skipped. | [Tests](../tiles/test_tiles.py) include a straight 2^60-step write and a confined cycle. The [default memory and work limits](../tiles/bench.txt) stop 190 of 515 irregular prefixes. |
| [Common transition graphs](../frontier/graphs.py) | Shares completed visits across starts after checking all twelve instructions under reflection and renaming. | [334 groups](../frontier/graphs.csv). In the [64-cell experiment](../tiles/README.md) 1,464,772,541 steps were covered by work from earlier starts. Each start was tested separately. |
| [Cancel opposite sweeps](../bell136/fast.cpp) | Moves a whole list of unequal words by one splice and combines repeated round trips. | Lines 136, 472 and 481 reached [more than 479 billion steps each](../bell136/million.txt) in one million turns. At 20,000 turns [observed ratios](../bell136/timing.txt) ranged from 181 to 239. The one-million-turn results are also recomputed in the second check. [Word proof](../bell136/Round136.lean), [raw rules](../bell136/Raw136.lean) and [adversarial checks](../bell136/synthetic.py). |
| [Binary countdown](../experiment/e1/skip.py) | Adds the effect of long countdowns using integer formulas, including [exact elapsed time](../experiment/e1/timed.py). | Lines 53, 316 and 512 passed [10^115 steps](../experiment/e1/run.json). See [second implementation](../experiment/e1/verify.py), [local Lean lemmas](../experiment/e1/Sweep.lean) and [proof limits](../experiment/e1/README.md). |
| [Counter renewal](../teams/D/renewal400.py) | Replaces repeated shifted carries with integer arithmetic on a word. | [Line 400 never halts](../teams/D/Classification400.md). A different [line 144 accelerator](../teams/D/accelerate144.py) has [return tests](../teams/D/test144.py), with closure still to prove. |
| [Paired and skewed returns](../teams/C/paired.cpp) | Combines [successive passes](../teams/C/skew.cpp) over variable-length strings. | Lines 447 and 32 have [trillions of grouped returns](../teams/C/checkpoints.tsv). The [conversion to a lower bound](../teams/C/PREFIX.md) counts raw steps. Both fates remain unknown here. |

## Symbolic and integer shortcuts

| Method | Scope | Evidence |
|---|---|---|
| [Fibonacci queue producer](../teams/G/source.py) and [reader](../teams/G/verify.py) | A short prefix controls the writing of an enormous later entry. Uniform bounds eliminate the need to recompute every comparison. | [Time and score proof for 295](../teams/G/RESULT.md), [independent arithmetic](../review/orbit295/independent295.py), [shared checker for 125 and 295](../review/family/replay.py). |
| [Closed reader formulas](../teams/J/RESULT.md) | Use an [18-cell even map](../teams/J/EvenChart.lean) or [ranked odd map](../teams/J/OddChart.lean) for long runs of pairs. | [Line 125 proof](../review/jump/Accept125.lean) uses the six earlier bands. [Checked endpoints](../review/jump/comparison.txt) and [reproduction](../review/jump/README.md) cover 1,226 leaves from two machines. |
| [Ordered product](../proof125/score/rotation8.py) | A long sequence of clock and queue updates can be composed without visiting every position. | [Time modulo eight](../proof125/score/CLOCK8.md), [integer checker](../proof125/score/clock8.py) and [tests](../review/jump/residues.txt). |
| [Matrix clock](../teams/G/clock295.py) | Uses the first moment of the pending list to supply the raw time. Repeated pair rows become powers of a ten-dimensional matrix. | [Derivation](../teams/G/CLOCK.md), [test program](../teams/G/clock_check.py) and [symbolic score](../teams/G/CLOSED.md). |
| [Upper products with GMP](../teams/J/upper.h) | Use nine products to recover the same truncated result as the ten-product loop. The [seven-product variant](../teams/J/upper7.h) instead admits a bounded downward error, which must be budgeted by the caller. | [Test harness](../teams/J/bench_upper.c) and [measurements](../review/jump/upper.txt). At 2,097,152 bits the nine-product version measured 1.10 times as fast and the seven-product version 1.36 times as fast on this host. These ratios cover only the multiplication. |
| [Large phase via integer means](../proof295/variants/phase135/phase.c) | Evaluates a single logarithmic residue at 408,502,400 bits. A [short straight-line program](../proof295/variants/phase135/formula.py) generates the exponent. | [Detailed proof and full arithmetic commands](../proof295/variants/phase135/ANALYSIS.md), [643-entry window](../proof295/variants/phase135/tail.py) and [separate window checker](../review/orbit135/audit.py). The full argument combines computer-assisted calculation and paper proof. |
| [Uniform strip exclusion](../proof295/variants/phase135/strip_gap.py) | A rational approximation plus two integer inequalities rules out dangerous equalities at every exponent in an interval. | [Finite-prefix proof](../proof295/variants/phase135/SUPER.md) and [certificate checker](../proof295/variants/phase135/super_prefix.py). |
| [Two-counter products](../teams/B/orbits.py) | Propose a long word at low precision, then accept it only after exact integer guard checks. | Lines 446 and 468 each passed [67,108,864 updates](../teams/B/RESULT.md). [Inverse replay](../teams/B/replay.py) and [Lean criterion](../teams/B/Blocks.lean). |
| [Antihydra run lengths](../dynamics/verify_reduction.py) | Uses the valuation of y−1 to collapse a maximal odd run after the evens. | [Reduction](../dynamics/README.md), [independent time calculation](../teams/H/arithmetic.py) and [literal audit](../teams/H/RESULT.md). The orbit of 8 remains unresolved. |
| [Record machine resets](../champion/closed.py) | Replaces nested counter resets with an exact finite expression. [Small residues](../champion/residues.py) can be computed without constructing the full time. | [Derivation](../champion/PROOF.md) and [fresh 15-module Lean build](../review/champion-total.log). |

## Search and proof generation

- [Weighted tree enumeration](../coverage/tree.cpp) leaves untouched transition slots unspecified and counts all completions together. [Independent counts](../coverage/audit.py) check the accounting for separate time and score spaces. The depth-12 cut leaves unresolved branches.
- [Mutation search](../teams/F/shellfour.py), [repeated block runs](../teams/F/blocks.cpp), [symbolic rays](../teams/F/rays.py), [inverse synthesis](../teams/F/synth8.py) and [compound operations](../teams/F/COMPOSE.md) cover different parts of the record search. [The first four shells](../teams/F/RESULT.md) exclude 167,308,704 changes at distances one through four.
- [Proof packing](../proof125/bundle.py) groups 344 generated modules into 43 imports by default. The [generator](../proof125/gen_blocks.py) can regenerate the individual modules. The [compact import file](../proof125/blocks/Compact.lean) and packed sources are already included. The individual statements and kernel calculations are preserved.
- [Exact clock generation](../teams/G/time_port.py) builds the timed versions of word reductions from their checked sources. See the [clock guide](../teams/G/CLOCK.md) for the trust boundary and required order.
- [Portable first-halt proofs](../review/portable.py) use fresh directories and list theorem dependencies. Download [125](../certificates/BB6-125-proof.zip), [295](../certificates/BB6-295-proof.zip) and [400](../certificates/BB6-400-proof.zip) separately. For 400 use the verifier included in its own archive.

Timings depend on the host and its other work. The [integrated report](../REPORT.md) and [machine ledger](../frontier/ledger.csv) distinguish proofs, computed bounds, proposals and unresolved cases.
