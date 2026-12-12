# Exact jumps between tape boundaries

Two bounded C++17 simulators compute the same observation as an ordinary blank-tape interpreter. The [literal-word version](flat.cpp) passed full comparisons at ten million transitions on each of the 515 tables. This is a finite experiment. None of the runs halted before this cutoff.

## Reproduce

Run from the repository root with Python 3.9 or later and a C++17 compiler (Clang or GCC).

~~~sh
mkdir -p .tools
./build-cxx tiles/tiles.cpp -o .tools/tiles
./build-cxx tiles/flat.cpp -o .tools/flat
./build-cxx frontier/run.cpp -o .tools/run-ref
python3 -B tiles/test_tiles.py --whole
python3 -B tiles/study.py --flat 3 --output .tools/flat64.csv
cmp tiles/flat64.csv .tools/flat64.csv
python3 -B tiles/study.py --output .tools/tenmillion.csv
cmp tiles/tenmillion.csv .tools/tenmillion.csv
~~~

The [test program](test_tiles.py) compares all visited tape cells in a further 5,561 test cases against a separate Python interpreter, tests the one- through five-state time records, handles an explicit halt writing either bit and moving either way, and tests a confined cycle and a growing tape at 2^60 moves. Its optional full study uses [ordinary C++ execution](../frontier/run.cpp) starting in A on each original table as a reference. The simulator verifies all twelve actions under the proposed symmetry before running a shared transition graph from potentially different initial states. In the C++ simulator an undefined stop means 1RZ. Reflection reverses this move when translating the result back, so a reflected stop would mean 1LZ. None of the 515 full comparisons used a stop.

To try a single query, provide an identifier, literal table, start state and number of transitions. The positional parameters are the word cap, work cap, output style and, for flat only, maximum recursion depth. Here is the five-state time record at the 32-cell setting. The cutoff exceeds its first halt.

~~~sh
echo 'record 1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA A 1000000000' | .tools/flat 1000000 30000000 sample 2
~~~

The ten-million-step [64-cell data](flat64.csv) reports time, state, position, extremes (including the final head), population, visited rule mask and a tape sample. Rule slots from A0 to F1 are numbered from bit 0 through bit 11. Short samples include everything between the extremes. Longer samples show the first and last 48 cells and up to 96 centered on the current position. The executable accepts `full` for whole tapes shorter than ten million cells between extremes. A lowercase start selects the reflected sampling convention alone. The Python driver performs the state and position translations.

## Why the reuse is exact

1. Fix a table, word and entry at one of its endpoints in a given state. Up to the first move outside the interval or the first halt, whichever comes first, every read is of either an original bit of the word or a previous write inside the word. Induction on transitions shows independence of all exterior cells. A first exit records the updated word, final head offset and state, extrema, mask of all instructions read and elapsed steps. A halt is marked even if the last move crosses the boundary.
2. A parent interval consists of two adjacent children. Every time control transfers from one child to the other, it enters the child at the shared boundary. Successive first exits therefore compose exactly. The parent adds times, translates the extrema to its own coordinates and takes a mask union. At the bottom layer the literal interpreter executes each instruction. This proves correctness by induction on interval size and number of completed child visits.
3. The remaining time is always a hard limit. An unfinished visit ending strictly inside an interval due to a time limit is never installed as a first exit. A later call with insufficient time to use an existing exit descends again. Reaching the exact same local word, position and state within a visit allows any whole number of repeats within the time limit. The intervening cycle has positive length and stayed inside, so every duplicate visit gives the same extrema and mask. This rule is also valid at the root for an exact repeated whole configuration.
4. An exact cache miss may cost time and an eviction can only cause work to be repeated. Reuse in the literal implementation requires the full word, entry side, state, tile width and table identity to match. A hash collision alone is never sufficient. The larger tree implementation interns ordered pairs of exact child identifiers at all higher layers. Its first 256 identifiers are bytes, each further identifier names one unique pair. Induction therefore fixes the entire word and the width. It starts with both sides longer than the maximum travel distance.
5. Reflection and renaming preserve the transformed run one transition at a time. They preserve the clock and population but can change the sign of the position and the naming of the state. The [grouping code](../frontier/graphs.py) separately checks the renaming on every table. Each query starts on its own blank tape. A verdict is never inherited from another start.

## Measurements and limitations

| Maximum literal width | Interval visits | Literal steps | Steps reused from previous starts |
|---|---:|---:|---:|
| 8 | 646,969,999 | 637,796 | 1,786,678,181 |
| 16 | 327,888,089 | 637,796 | 1,681,574,677 |
| 32 | 173,081,088 | 637,796 | 1,545,930,225 |
| 64 | 114,929,861 | 637,796 | 1,464,772,541 |

The [full comparisons](verification.txt) checked 2,315,080 visited cells per setting. Each width accounts for 5,150,000,000 transitions. For every completed query, literal ticks plus steps reused from the cache plus repeated cycle steps equal the elapsed time. Steps reused from an earlier query are a subset of cached steps. For the 64-bit run the [counters](flatbench.txt) include 94,365,817 hits. In one local comparison the ordinary interpreter ran in 50.12 seconds and the 64-cell simulator in 3.07 seconds including full output. Load varied. Timing is illustrative and the comparison count excludes reading and checking the emitted text. In a separate 32-cell run on the five-state record holder, 446 literal ticks plus 47,176,424 cached steps give 47,176,870 transitions and 4,098 final ones.

The [recursive tree version](tiles.cpp) supports intervals far longer than 64 cells. It jumps over 2^60 consecutive fresh writes in the straight-line test but has higher memory overhead on irregular words. Under its default caps [325 of 515 queries](bench.txt) agreed with the reference ledger. The other [190 entries](tenmillion.csv) report LIMIT. Increasing the caps can complete more prefixes at greater memory cost. Only a completed answer is a configuration. No cutoff is used as a nonhalting certificate.
