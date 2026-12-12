# Six-state Busy Beaver research

**Three halting results and one nonhalting proof on the 515-machine list, a verified reconstruction of the record holder, and work on the remaining cases.** The exact values of both BB(6) and Σ(6) remain open in this investigation.

[Research summaries](summaries/README.md) · [All speedups and tests](speedups/README.md) · [Mathematical report](REPORT.md) · [Proof package for line 295](certificates/BB6-295-proof.zip) · [Machine ledger](frontier/ledger.csv) · [Research index](INDEX.md)

The main case study uses a queue of integers encoded in repeating tape words. One part of the computation writes entries. Another consumes them in order. We prove which entries can be skipped without changing the first successful halt test, then connect that test to the literal six-state transition table. The [joint derivation](review/family/README.md) explains why a different blank start on the same graph needs a different calculation.

| Machine | Main result | Where to check |
|---|---|---|
| [Line 295](proof295/Solved295.lean) | Halts. Lean 4.19 verifies the first halt and [bounds the final population](proof295/score/Result295.lean). | [Verification instructions](review/readme295.md) and [first-halt build log](review/Solved295.log) |
| [Line 125](proof295/variants/PROOF.md) | Halts. Lean 4.19 verified [the complete blank-tape theorem](proof125/Solved125.lean). | [Lean package](certificates/BB6-125-proof.zip) and [build log](review/Solved125.log) |
| [Line 400](teams/D/Classification400.md) | Never halts. The proof covers every natural step count on a blank integer tape. | [Lean package](certificates/BB6-400-proof.zip) and [fresh verification](review/clean400.log) |
| [Line 135](proof295/variants/phase135/SUPER.md) | Halts after more than $2^{2^{2^{1048576}}}$ transitions. This computer-assisted proof allows for an earlier halt than the selected gate. | [Proof and high-precision calculation](proof295/variants/phase135/ANALYSIS.md) |
| [mxdys record holder](champion/PROOF.md) | Exact runtime and score, including tower bounds. | [Lean proof](champion/Champion.lean) |
| [Antihydra](dynamics/README.md) | Exact equivalence to a parity balance condition. For the arithmetic orbit starting at 8 the number of distinct length-$k$ parity strings grows faster than every constant times $k$. The balance question stays open. | [Lean reduction](dynamics/Antihydra.lean) and [paper proof of the pattern bound](dynamics/blocks.md) |

Numbers refer to one-based rows of the [29 November 2026 holdout list](sources/515.txt). See [source notes](frontier/README.md) for citations, pinned versions and the limits of this cross-reference. These are local results relative to those inputs. No claim of publication priority is intended.

[Three low bits of two clocks](review/jump/README.md) can be checked without expanding either time. Line 125 ends in 011 and line 295 in 110 in base two. The residue evaluation uses an ordered product of small updates. The Lean proof of the new shortcut checks the reader on line 125.

For lines 125 and 295, write $T$ for the time and $N$ for the number of ones at first halt. The [last-block analysis](review/ratio/README.md) gives $6T<25N^2$ and matching fractional digits of $6T/N$ on both machines. After two leading ones the same 21-bit pattern repeats for a proved finite range.

## Accelerated simulator

[112 distinct tables](review/prefixes/README.md) reached $2^{60}$ transitions each. For lines 67 and 237 two separate replays agree on every marked cell, and the [paired-carry method](teams/S/infer/README.md) continues through $2^{96}$ transitions. [Download the verifier and evidence](certificates/BB6-112-prefixes.zip) or run `python3 -B review/prefixes/verify.py` in the repository. These are finite runs.

The [cached tape simulator](tiles/README.md) reproduces all 515 ten-million-step prefixes at four block sizes. Each matched the complete final tape of a separate ordinary interpreter.

On [three further starts](bell136/README.md) the same list of positive integers represents words on both sides of the head. Passing a long list from one side to the other takes a single splice. The time for all the skipped steps follows from the length and sum of the labels. A second shortcut batches whole round trips. [Direct measurements](bell136/timing.txt) compare the full resulting tapes on roughly 190 million literal steps per case. The simulator has reached over 479 billion transitions on each machine without deciding whether any of the three eventually halt.

~~~sh
mkdir -p .tools
./build-cxx bell136/fast.cpp -o .tools/fast136
.tools/fast136 136 1000000
~~~

## Quick checks

Use Python 3.9 or later with assertions on. The first command compares the saved calculations. The next two check the word rules for a different three-start family and reconstruct the grouping by transition graph.

~~~sh
python3 review/family/crosscheck.py
python3 bell136/basis.py
python3 frontier/graphs.py
~~~

To run the arithmetic from scratch, use [the two-start verifier](review/family/README.md). To check line 295 with the Lean 4.19.0 distribution and Std, extract the source-only package into a fresh directory.

~~~sh
python3 -m zipfile -e certificates/BB6-295-proof.zip .tools
cd .tools/BB6-295-proof
python3 verify.py
~~~

The verification script checks source hashes, compares the literal table to the list, rebuilds all required modules without precompiled project objects and prints theorem dependencies. This can take considerable time. The theorem proves existence of a first halt. The [comparison](review/twin295/Final.lean) and [score lower bound](proof295/Large295.lean) are separate conclusions.

## Scope

We use a two-way infinite blank binary tape, six active states, and a counted final write and move. Time and final population are distinct objectives. A large finite prefix alone establishes neither nonhalting nor a Busy Beaver lower bound. [Partial enumeration](coverage/README.md) describes the remaining gap between counting all tables and trusting a list of representatives.

This is a live research repository. The report distinguishes completed work from proposed arguments, exploratory programs and incomplete formalizations. For reproducibility, cite the specific commit you checked. Research was carried out with AI coding and mathematical reasoning agents. See the [third-party notices](proof295/NOTICE) and [Apache 2.0 terms](proof295/LICENSE) for the adapted Google DeepMind material.
