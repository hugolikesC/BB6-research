# Independent replay of 112 blank-tape runs

[Download the self-contained verifier and data](../../certificates/BB6-112-prefixes.zip) · [SHA-256](../../certificates/BB6-112-prefixes.zip.sha256) · [Checked output](checked.txt)

Each table starts in A on zeros at position 0. The common horizon is $2^{60}=1,152,921,504,606,846,976$ ordinary transitions. The sum across the 112 separate runs is 129,127,208,515,966,861,312. Each endpoint still has a live state. This certifies finite lower bounds on running time. It leaves every later step open.

Run this command from the extracted directory or from the repository root. Use Python 3.10 or later, with assertions enabled. The replay uses the standard library.

~~~sh
python3 -B review/prefixes/verify.py
~~~

| Method | Rows at the common horizon | Additional evidence |
|---|---:|---|
| [Repeated sweeps](../strips/README.md) | [88](../strips/checked.tsv) | Every compressed tape run is checked. |
| [Ordered joins of raw instructions](paths.tsv) | 24 more | The verifier checks 372,441 joins, then compares all endpoint fields and the entire tape. |
| [Two simultaneous carries](../../teams/S/infer/README.md) | Same lines 67 and 237 as above | The two replays agree cell by cell. The carry method also reaches [$2^{96}$](carry96.jsonl) on both. |

The [verifier](verify.py) checks the digest and uniqueness of all 515 [literal tables](../../sources/515.txt) before comparing the two lists of row numbers. The index counts different starts even if the graphs coincide under a state renaming and a reflection with a different initial state. In particular, lines 67 and 237 have this relationship. The second proof for each contributes zero to the count of distinct rows.

## Why ordered joins work

The [generator](../../teams/I/returns.cpp) looks for repeated visits to a recent sequence of instructions. On a return it tries to save progressively longer paths. Missing the right history or filling the cache can make the search slow. Neither condition appears in the proof. A saved history becomes a list of pairs of indices referring only to earlier entries. The first twelve entries are individual transitions of the given six-state table. Reusing an earlier entry is how a short file can stand for a very long computation. See the [return search audit](../../teams/I/audit/RETURNS.md) and the [generator's own checker](../../teams/I/check_path.py).

A proof entry carries the incoming and outgoing states, the exact time, the displacement, the half-open interval of cells read relative to its initial head, the required bits there, the bits left behind and the set of instructions used. A path that moves by one square can only read a contiguous interval. Every square it reads is written, and the outside tape is arbitrary and unchanged.

To join paths $U$ then $V$, translate the interval of $V$ by the displacement of $U$. The intermediate states must agree and both intervals must overlap or touch. Where they overlap, the bits left by $U$ must equal the bits needed by $V$. On the union take the first input supplied at each square and the last output. Displacements and times add. The induction holds for an arbitrary outside tape, so repeated uses of the same subpath require no assumption that the global configurations recur. A halted state can never start the next subpath. At the root the required bits must all be zero, the entry state must be A and the exit must be live. The last head position is included when reporting the full visited interval, including a final move beyond the last read.

For line 223 the fixed [table of inputs and endpoints](paths.tsv) records 5,852 joins. In that file bit zero of the hexadecimal tape corresponds to the **minimum visited coordinate**. The carry evidence instead lists bits between the first and last marked cells in ascending coordinate order. [The comparison](verify.py) reconstructs the absolute sets of marked cells in both conventions.

## Longer runs for two starts

| Line | Steps | State | Head | Ones | First and last marked positions | Literal steps | Carry batches |
|---:|---:|:---:|---:|---:|---|---:|---:|
| 67 | $2^{96}$ | E | −4 | 216 | −355 through 467 | 259,654 | 396 |
| 237 | $2^{96}$ | B | −2 | 228 | −462 through 357 | 325,326 | 445 |

The [word checker](../../teams/S/infer/guard.py) follows the raw machine through each proposed module, disallowing any exterior read. It checks six left modules, five right modules and the reflected state correspondence. The [replayer](../../teams/S/infer/replay.py) tracks individual marked cells. At a digit initially equal to $b$, $m$ visits leave $(m+b)\bmod 2$ and pass $\lfloor(m+b)/2\rfloor$ carries to the next digit. The two sides use different words and times. The exact cost is obtained by counting visits and carries, including the times spent crossing any spacers. Guards and the tape beyond the changed digits are preserved. The checker uses the [rules](../../teams/S/infer/rules.json) and transcripts directly, without running the learner.

The 112 rows break down into 60 Bell-like, 25 Quadratic Mess, 24 shift-overflow, two Chaotic Fractal Type 1 and one Chaotic Bell Class 2 according to [snapshot labels](../../frontier/ledger.csv). Seven rows have a separately indexed external nonhalting claim. Those claims play no role in the replay.

## Rebuild the transcripts

The archive already includes all the long histories. For a separate regeneration using the complete repository and a C++17 compiler, run the following. The row arguments freeze the selected histories if the search subsequently finds more.

~~~sh
mkdir -p .tools/prefixes
./build-cxx teams/I/returns.cpp -o .tools/returns
python3 -B teams/I/returns_check.py .tools/returns --save .tools/prefixes --only $(awk 'NR>1 {print $1}' review/prefixes/paths.tsv)
printf '67 79228162514264337593543950336\n237 79228162514264337593543950336\n' | python3 -B teams/S/infer/paired.py trace | cmp - review/prefixes/carry96.jsonl
python3 -B review/prefixes/pack.py .tools/prefixes
~~~

The [packager](pack.py) checks the expected hash of each history and reruns the combined verifier after extracting the new package into an empty directory.
