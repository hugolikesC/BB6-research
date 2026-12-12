# Exact clock and score of six-state machine @line@

The machine is line @line@ of [the 515-machine list](sources/515.txt), counted from one. Its unspecified instruction has been completed by @stop@. The six groups below are states A through F, each with instructions for zero and one in that order.

~~~text
@table@
~~~

The machine begins in A on an all-zero, two-way infinite binary tape. The transition that enters Z counts toward its running time. Its last write counts toward the number of ones. This proof identifies those two integers for this machine. Determining a global maximum would require additional arguments about other machines.

## Verify independently

Use Python 3.9 or newer with assertions enabled and Lean 4.19.0 with the standard library. With elan the included toolchain file selects Lean. Alternatively, set the environment variable LEAN to an absolute path to the Lean executable. In the extracted directory run

~~~sh
python3 score_numbers.py
python3 verify.py
~~~

The first command compares the numeral transcriptions in [numbers.json](numbers.json) with the literal constants in the Lean sources. The second checks all file hashes against the manifest, reconstructs the twelve transitions from the [literal table](src/@table_file@), compares the result with the list, regenerates four exact-duration proofs with [time_port.py](time_port.py), checks their hashes, and compiles all local imports in a fresh temporary directory. It checks the displayed theorem dependencies against propext, Classical.choice and Quot.sound. Look for PASS on the final line. To check the sources alone, use `python3 verify.py --sources-only`. This may take considerable time and memory. The archive includes no compiled modules. Keep its sources together because several module names refer to machine-specific data.

## What the proof checks

The theorem `Check295.Scale@line@.timed_digits` in [Clock@line@.lean](src/score/Clock@line@.lean) asserts `Recorded` at the explicit time `@timer@.exactTime`. Unfold `Recorded` and `AtScore` in [Exact@line@.lean](src/score/Exact@line@.lean) to see the first-halt property, the actual terminal configuration, the count of ones, its size and its endpoint digits in a single statement.

Write N for [hitLevel](src/@level_file@) and F for the Fibonacci sequence starting at 0, 1. The clock is @steps@ initial moves plus `elapsed (fib (N+4)) @seed@`. The [clock definition](src/@clock_file@) uses [fees for individual queue operations](src/gtime/Bill.lean). Their exact durations are tied back to the original tape by [the time transfer](src/gtime/Time.lean).

The exact integer score is `scoreAt @seed@ N` in [Value295.lean](src/score/Value295.lean). Each completed queue operation emits at least one entry. The [ledger](src/score/Ledger295.lean) bounds the number of emitted entries by F(N+4), so both total recursive expressions have enough steps. The [tape count](src/score/Score295.lean) applies to the entire terminal tape.

Expanding either integer is impractical. The binary length of the score is exactly the total production weight plus @offset@. Arithmetic proofs give the first [@prefix@ bits](src/@high_file@) and the last [3,072 bits](src/@low_file@). In numbers.json, the two second lengths count the digits in the digit count, in binary and decimal respectively. The leading hexadecimal value encodes exactly the indicated number of binary digits. The trailing hexadecimal strings are residues padded with zeros to their specified widths. These digit claims concern the score.

See [NOTICE](NOTICE) and [LICENSE](LICENSE) for source attribution and the Apache License 2.0.
