# First halt for six-state machine 125

This package concerns one machine in the [29 November 2026 list](https://wiki.bbchallenge.org/wiki/Holdouts_lists), row 125 in one-based order. The missing instruction is completed as 1LZ.

~~~text
1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD1LZ
~~~

On an all-zero, two-way infinite binary tape the machine starts in A and executes a final counted write and move into Z. The theorem `Bell295.solved125` asserts the existence of a first halting time strictly greater than 52,581. It concerns this table alone. A global maximum would also require a bound on every other halting machine.

## Check from scratch

Use Lean 4.19.0 from its standard distribution and Python 3.9 or later. Start in the extracted directory. With elan the toolchain file selects the Lean version. Alternatively set the LEAN environment variable to an absolute path to the executable. Run

~~~sh
python3 verify.py
~~~

The program verifies source hashes and the entire transition table against the list. It then compiles all necessary sources in a new temporary directory, checks the printed theorem dependencies and ends with PASS on success. There are no compiled Lean files or external mathematical packages in this archive. This is a substantial computation. Keep Python assertions enabled.

For a separate exact integer calculation of the terminal event run

~~~sh
python3 review/family/replay.py 125 > answer.json
python3 -c 'import json; assert json.load(open("answer.json")) == json.load(open("review/family/125.json"))'
~~~

The large level and index in the transcript count arithmetic events. The number of raw Turing transitions is much larger. The Python arithmetic is independent of the Lean verification process.

## Reading the proof

1. [Literal transition table](src/variants/Mirror.lean), [initial startup and connection](src/variants/Link.lean). The label map ABCDEF to CDEABF and reflection take this machine to a different start on the same graph as line 295. The conclusion returns to the untransformed line-125 blank tape.
2. [Queue specification](src/reader/Queue295.lean), [reader](src/reader/Read295.lean) and [rows](src/Rows295.lean). After a first emission the seed has level 2, register 6, queue 4, 12, 26, 49. The reader starts at level 4 with one test pending.
3. [First 20,480 outputs](src/warm/Reader295.lean) and [the old input prefix](src/old/Full.lean). A separate projection proves that later writer takes are reading the correct old values.
4. [Composition of pieces](src/blocks/Piece.lean) and [the packed proof](src/blocks/Compact.lean). The writer and reader are linked through 1,030 sections. Every witness and every endpoint is checked. The old input, comparison precision and synchronization are specific to this machine.
5. [Arithmetic join](src/blocks/Beginning.lean), [final transfer](src/Solved125.lean). Some modules retain the 295 name for shared definitions. Only this archive's own parameter files should be used when rebuilding.

The [source attribution](NOTICE) and [Apache License 2.0](LICENSE) cover material adapted from the Google DeepMind proof repository. This package makes no claim of publication priority.
