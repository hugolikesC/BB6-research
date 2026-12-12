# Checking the reader and the low bits of the clocks

The two [halting machines](../family/README.md) reach very different times. There are two questions here. A fast unweighted reader must predict the next position, height and pending tests. To evaluate the clock it must also account for the order of the updates and how the age of each queue entry affects their cost.

## Skipping long runs of pairs

[Even pairs](../../teams/J/EvenChart.lean) have a direct formula once a synchronizing prefix has elapsed. [Odd pairs](../../teams/J/OddChart.lean) use a decreasing rank and then a cycle. [The mathematical argument](../../teams/J/RESULT.md) explains where the comparison guards matter. The [assembled proposal](../../teams/J/JumpLow.lean) can return a skip of zero when a guard fails. A normal step is then required. The [line 125 specialization](Accept125.lean) uses all six previously verified bands to remove the complete-window premise. A proposed skip takes at most the requested count, and the cursor after it agrees with the ordinary map for exactly that count. In particular if the entire request succeeds the cursor is the requested iterate.

From the root run the following commands with Python 3.10 or later and Lean 4.19.0 on PATH.

~~~sh
python3 -B teams/J/replay_check.py
python3 -B review/jump/verify.py
~~~

The [differential check](comparison.txt) uses the checked-in proof packages as a source of endpoint records. It matched 1,030 leaves and 102,195 batches for 125, and 196 leaves and 6,241 batches for 295. In these data each run of pairs used at most four iterations of the dispatcher. There is no universal four-iteration claim.

The [Lean output](lean.txt) records the new theorem check with the locally built imports. The second command above rebuilds just the source dependencies for this specialization, using the original [line 125 package](../../certificates/BB6-125-proof.zip) and the five new Lean files under teams/J. It compiles them in a new folder. The integer comparison for line 295 is separate from the kernel check for line 125.

## Computing time modulo eight

The low bits distinguish the clocks even when neither can be written out in full. The [derivation](../../proof125/score/CLOCK8.md) retains the parity of the queue's first moment, so a change to the first half of a segment can affect the cost of the second. Testing all 32 actions on this bit and the time residue also checks the composition law. A [Euclidean algorithm](../../proof125/score/rotation8.py) orders the updates for long rotations.

~~~sh
python3 -B proof125/score/test_clock8.py
python3 -B proof125/score/clock8.py 295
python3 -B proof125/score/clock8.py 125
~~~

[The independent rerun](residues.txt) found $T_{125}\equiv3\pmod8$ and $T_{295}\equiv6\pmod8$. These are computer-assisted arithmetic results. The exact clock expressions have their own Lean proofs. No kernel check of the modulo-eight evaluations is claimed.

