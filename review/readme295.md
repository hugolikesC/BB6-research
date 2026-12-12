# A first halt for six-state machine 295

The machine below is line 295 of the [29 November 2026 list of 515](https://wiki.bbchallenge.org/wiki/Holdouts_lists) with its halt written as 1RZ. It starts in state A on a blank two-sided tape. The final transition counts. This package treats the displayed machine and its partner. No classification of the entire six-state space is implicit.

~~~text
1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA1RZ
~~~

## Run the proof

Install Lean 4.19.0 with its standard distribution and Python 3.9 or later. From this extracted directory run

~~~sh
python3 verify.py
~~~

With elan, the included lean-toolchain selects the version. The LEAN environment variable can instead name an absolute Lean executable. This command checks the file hashes, constructs the literal ID from the Lean table and compares it to the one-based list entry. It then compiles all local sources in a new temporary directory, one at a time, and checks the printed theorem dependencies. The archive supplies no .olean files. Lean uses no external mathematical packages. On success the last line begins with PASS. Depending on the computer this can take many minutes.

To review the statements, start with these files.

* [Raw295.lean](src/Raw295.lean) gives all transitions, the initial configuration, and the definition of a run. [Transfer295.lean](src/Transfer295.lean) defines first halt.
* [Solved295.lean](src/Solved295.lean) joins the exact writer, the numerical comparison theorem, the compressed reader and the direct tape proof. The theorem Bell295.solved295 states that there is a first halt later than 53,561.
* [Large295.lean](src/Large295.lean) gives the stronger statement Bell295.solved295_large. For that first halt the score is at least 644 times 2 raised to the power 10^250. The clock is at least the score. These are coarse lower bounds for this particular machine. [score/Growth295.lean](src/score/Growth295.lean) explains the window argument.
* [Final.lean](src/Final.lean) proves Bell295.both_halt. The second table, defined in [Twin.lean](src/Twin.lean), is `1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA1RZ`. Its equivalence appeared as [BusyCoq TM226](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/Eqv_v3.v#L4651-L4667). For some m and k the two first times are m+2k and m with 2k+2 at most m. Only the second cell left of the final head differs between the relative tapes.

## Check the arithmetic separately

The two optional Python calculations use different initial exact prefixes, logarithm bounds and synchronization periods. The Lean build never invokes them. Run with assertions enabled.

~~~sh
python3 teams/G/verify.py
python3 review/orbit295/independent295.py
~~~

The output and level indices agree. The reported cumulative exponents have origins 1,536 exponent units apart. An index counts emissions in a queue. A level controls a Fibonacci recurrence. The Turing machine executes many more transitions.

## Provenance

See [NOTICE](NOTICE) and [LICENSE](LICENSE) for the adapted Google DeepMind proof material. The literal queue seed, proof of the decisive numerical trajectory and its application to first halting are the focus of this investigation. We make no assertion of publication priority.
