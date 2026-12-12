# Checking 88 machine prefixes at 2^60 transitions

Each row in the [table of results](checked.tsv) starts from state A on a blank tape. The [certificates](prefixes.cert) record complete endpoint configurations in a run encoding, plus 10,303 instructions to skip repeated groups of sweeps. An instruction gives the clock before the skip, a period, a repetition count and integer changes in the lengths of the tape runs. It supplies no precomputed transition function. All 88 rows finished in a working state at exactly 1,152,921,504,606,846,976 transitions each. This establishes only the stated finite prefixes.

The search chose 79 rows at a width of 12 cells, five at 6, two at 8 and one at 10. A further search at width 3 added line 133. These [choices](widths.tsv) are sufficient to repeat the calculation. They make no claim about the limits of the method on other machines.

## Verify from the repository root

Use Python 3.10 or later with assertions enabled. The first command is enough to verify the stored data. The second also needs a C++17 compiler supporting 128-bit arithmetic and rebuilds the simulation in a temporary directory. The third compares shorter runs against two ordinary simulators.

~~~sh
python3 -B review/strips/check.py
python3 -B review/strips/check.py --rebuild
python3 -B review/strips/literal.py --whole
~~~

The [driver](check.py) checks all table strings, leading states and clocks against the [one-based input](../../sources/515.txt), checks that each selected row occurs once and compares the derived endpoint data to the tab-separated file. The hash covers the verifier's entire final integer array as decimal strings separated by single ASCII spaces, with no line break. This commits to the precise representation, including the cut position. Hashes are for identification. The verifier checks equality of the arrays themselves.

[Replay output](replay.txt) includes six negative tests that change one field at a time in line 431. [Literal test results](literal.txt) include the raw transcript digest. The [literal comparison](literal.py) uses the same 5,561 small inputs as the tile experiment and accepts an optional full run of 10 million transitions from each of the 515 tables. It compares every cell between the two extreme positions, as well as both extrema, state, clock, head, population and the set of invoked instructions.

## What a repeated sweep proves

The [main program](../../teams/I/strips.cpp) and [affine calculation](../../teams/I/affine.hpp) propose shortcuts. A [separate Python verifier](../../teams/I/verify.py) interprets the transition table one action at a time within a pair of words. On leaving the pair it retains one word, deposits the other, takes one new word and moves the cut. On each side of this pair the rest of the tape is a list of runs of equal words followed by an infinite zero tail.

1. A complete first exit depends only on the input pair, side and state. All reads before exit lie within the pair. A repeated internal configuration allows exact cycles to be removed for a finite budget. An enclosed cycle cannot certify a required exit.
2. If a move exits forward, retains the same state and restores the trailing word, a further identical incoming word recreates the entry. A whole run of these words can be consumed. Repetitions contribute equal clocks and translate the visited interval by one word each. A finite budget may cut that run short.
3. A longer candidate period starts with fixed words and run lengths of the form $a_i+j b_i$ at copy $j$. Check the first and last starts. For each move the fixed register words and state determine the first exit. The word at the front of each nonempty run determines whether the program consumes an entire matching run. The only branch on its length after this is whether taking one word exhausts a run. This is visible in the resulting ordered list of words. In particular two different outcomes cannot merge into the same control list on that side, since the newly deposited word goes to the opposite side.
4. Consequently equal control paths at the endpoints give identical branches throughout the integer interval. A positive run length at both ends is positive in between. Changes to counts, clock and displacement for an individual move are affine along the interval. Equality to the next prescribed configuration at both endpoints proves it for every copy by interpolation. Induction over the period and then the copies establishes the skipped raw computation. An early halt, internal cycle or infinite repetition inside the period fails a required finite exit.
5. Summing affine durations gives an arithmetic progression. Relative to the start of the entire group the cut is quadratic in the copy index. Each move's minimum and maximum position adds an affine offset to this quadratic. The verifier tests the ends and both integer neighbours of the vertex, when one exists. The set of rules read is the union of the finite paths, with no weighting for repeats.

The verifier and the argument above are ordinary software and mathematics. They have not been formalized in a proof assistant. In particular, nothing here shows that a given recurring pattern must continue past its checked interval.

