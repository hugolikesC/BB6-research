# Two six-state machines on an integer tape

[Full proof and scope](RESULT.md) · [Verification log](lean-check.txt) · [Raw tests](raw.json) · [Arithmetic tests](arithmetic.json)

This audit counts the transition into Z and the ones remaining on the entire tape. The two [literal tables](Literal.lean#L46) start on a blank tape in state A at position 0.

| Machine | What the proofs establish |
|---|---|
| [mxdys’s champion](https://wiki.bbchallenge.org/wiki/1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE) · `1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE` | [Exact first halt, population and head](Witness.lean#L160), and the [exact interval of cells read](Reach.lean#L178). |
| [Antihydra](https://bbchallenge.org/antihydra) · `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | [Halting criterion at seed 8](HydraOrbit.lean#L163), and the [time, head and population at a first failure](HydraOrbit.lean#L118) for all four ways to complete F0. |

**Open question.** The proof leaves undecided whether Antihydra halts. If it ever ties or exceeds the champion’s runtime, [its population must strictly exceed the champion’s](CompareScores.lean#L106), even with a final write of zero. No upper bound on BB(6) follows from these two cases.

## Verify

From this directory, with Lean 4.19.0, Python 3.10+ and a C++17 compiler, run

```sh
./check.sh standalone
```

This checks the finite examples and the 14 independent Lean modules. It also works with just a copy of this directory. The finite examples alone can be run with `./check.sh finite`, and the independent proofs alone with `./build.sh standalone`.

In the full research checkout, run `./check.sh` to include the [agreement proofs](Agreement.lean#L25) and cross-check three Python calculations of the champion’s last 100 digits. See the [reproduction notes](RESULT.md#reproduction) for dependencies, optional data and the distinction between experiments and proofs.
