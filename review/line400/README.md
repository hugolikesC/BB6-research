# Line 400 never halts

The six-state table on [row 400 of the 29 November 2026 list](https://wiki.bbchallenge.org/wiki/Holdouts_lists) is

~~~text
1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA
~~~

Use Python 3.9 or later and the standard Lean 4.19.0 distribution. Run `python3 verify.py` here with assertions enabled. The LEAN environment variable can point to an absolute path to the executable. The checker confirms the list hash, extracts all twelve actions from the integer-tape semantics and checks the three modules in a fresh directory. It also checks the printed theorem dependencies. No compiled proof objects are provided.

* [Safe400.lean](Safe400.lean) proves local rules from the two-sided tape dynamics and exhibits the blank start.
* [Potential400.lean](Potential400.lean) gives the integer valuation of the return words and a closed recurrence with positive elapsed time. The theorem `D400.nonhalting` holds for every natural step count.
* [Audit400.lean](Audit400.lean) uses a tape indexed by the integers with initial head position zero. The theorem `Audit400.classification` joins the literal machine string to nonhalting in those semantics. H is the absorbing halt. The stop is completed as 1RZ. The trajectory never attempts it, so the result also holds for other final writes and directions.

See [the argument](Classification400.md) for the mathematics. This package concerns the one table alone and makes no claim of publication priority.
