# Exact gate and score for line 125

Use this directory with the line 125 Lean path. In particular, both
`writer.Interface` and `Geo295` have different contents from the modules
for line 295. The script `./score/build.sh`, run from `proof125`, chooses
the appropriate roots and the shared compiler lock.

## Dependencies

The exact score proof uses the raw queue and six basic score modules from
`proof295`, its `variants.Link`, and the common theorem `gscore.Trace`
from `teams/G`. The remaining replay dependencies are specific to line
125. These include its `writer.Anchor`, `warm.Reader295`, `jumps.AllBands295`,
`Compare295`, and `blocks.Beginning`. The latter imports `blocks.Compact`,
which checks the 344 logical blocks in 43 bundles.

The two shared files `Prefix295.lean` and `Enclose295.lean` are compiled
again with the line 125 imports. All other modules in the score build
come from this directory. The build uses Lean 4.19 and Std.

## Exact cursor

`Data125.lean` names three candidate integers. They are the terminal reader
level, the post-anchor exponent immediately before the decisive item, and
the total number of represented marks emitted after the anchor. The last
count includes the decisive item and the singleton that follows it.

`FlowBits125.lean` proves an identity for each step of the retained-front
producer. For a flow starting at level \(n\) with retained length \(L\),
ending at level \(n'\) with retained length \(L'\), emitting \(m\) marks
with total bit weight \(w\), the identity is

\[
                  2w+n'+L=3m+L'+n.
\]

The projected control removes one old entry on a take and increases the
level on an advance. Both of these rows emit one bit in one mark. In all
other rows the count and bit weight satisfy \(2w=3m\). This remains true
for any number of compressed pairs.

The checked endpoints have \((n,L)=(18,8615)\) and \((n',L')=(18614,1)\).
Consequently the entire bit sum is fixed by the mark count. The last two
marks have widths 3 and 1, so the exponent at the decisive entry equals
\(w-4\). This justifies removing exactly four bits even though production
continues to the end of its last row.

`Cut125.lean` checks the last fifty producer rows with the final two
singleton batches separated. It replays every earlier batch in this
block and checks the full cursor, including its integer phase. To combine
this check with the preceding 343 blocks, `Gate125.lean` reuses the tree
of appends in `blocks.Compact`. Only the branch ending in the last block
needs the stronger composition theorem `Piece.ending`.

## From the cursor to the tape

`Read125.lean` uses the direct scan at level 4 and the accelerated scan
from level 48,586. It adapts the endpoint proofs from `teams/G/gscore`.
An absorbing earlier halt or error cannot replay to the required live
cursor. The cumulative bit sum fixes the exponent and the exact phase
then fixes the level. At delay one, the decisive item reaches the test
at its original value. The theorem `queue_at_hit` retains both the
original consumed prefix and the actual unread suffix, including all
entries emitted as the queue continues after the accelerated producer
has stopped.

The ratio calculations are described in the [shared score notes](../../proof295/score/README.md).
`Numeric125.lean` applies them to this orbit, then reflects the terminal
tape back to the literal table of line 125. Every symmetric window counts
the same number of ones after reflection. The final action for the
unspecified transition of this table is 1LZ, corresponding to 1RZ in
the reflected computation.

`Assemble125.lean` combines the initial queue representation, the flow,
the exact gate and the numerical estimates. The final theorem
`Check295.Scale125.score125` in `Gate125.lean` gives the first halt of the
literal machine, its actual terminal score \(k\), the inequality
\(2^{2^{10^{3890}}}<k\le T\), and the exact second binary length
\(e+30714\). The integer \(e\) is `Check295.Scale125.hitExponent`.

## Regeneration

`python3 -B emit125.py` reproduces the candidate integers from the
independent numerical transcript. `python3 -B emit_gate.py` rebuilds the
composition tree from `blocks.Compact`. The Lean files contain all the
checks and require neither script to compile.
