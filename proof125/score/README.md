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

The shared files `Prefix295.lean`, `Enclose295.lean` and `Decimal295.lean` are compiled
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

## The leading 20,439 binary digits

Let \(C\) be `hitCount`, including both unread entries. The terminal
history split has \(K=C+20482\) consumed originals. Write \(D\) for
their sum and \(N\) for `hitLevel`. The full producer weight \(w\),
including production after the last accelerated read, satisfies

\[
  2w+N+4K+37+3D=3F_{N+4}.
\]

`WarmFacts125.lean` uses the 10,252 warm steps to show that the checkpoint
queue has length 20,476 and the warm weight is 30,708. Its cancellation
argument extracts the rest of the actual producer path from the history
split. The checkpoint sum \(q\) comes from `writer.Anchor`.

For the numerical error control, the position-weighted sum of a list is
the result of starting at zero and updating \(a\) to \(2a+v\) for each
value \(v\). Write \(H=2^{|Q|}\) and
\(X=B_{n+1}+x\) at any queue state. The charge in `gscore.Aging` is

\[
  A=H(X+|Q|+100)+2a.
\]

Let \(M\) be an upper bound on the final register of the warm segment.
The quantity \(U=8H+32(\sum Q+4M)\) grows by at most the per-row
factor \(2^{\text{row weight}}\). Each row also satisfies
\(A'\le 2^{\text{row weight}}(A+U)\). After \(m\) emissions and
weight \(i\), this gives

\[
   A\le 2^i\bigl(A_0+U_0(2m-i)\bigr).
\]

Here \(2m-i\) is an upper bound on the number of rows and equals that
count throughout the warm segment. The endpoint register is 26,559,
the seed charge is 2,218 and the seed's \(U\) is 3,402,592. These
integers suffice to prove the required error bound without evaluating the
full live queue's position-weighted sum.

Applying `gscore.Discount` to the remaining weight \(j=w-30708\) gives

\[
      16\cdot2^j(q-2^{10274})\le\sigma
       \le16\cdot2^j(q+2^{10274}).
\]

Consequently the binary length of the score is exactly \(w+11\). The
20,439 most significant digits are the binary representation of
\(\lfloor q/2^{10276}\rfloor\). Their hexadecimal encoding is in
[leading125.hex](leading125.hex). `Leading125.lean` checks both
rounding boundaries and that the prefix itself has exactly 20,439 bits.

## Combined certificate

`./score/build.sh --all` from `proof125` includes `gscore.Discount` as
an additional prerequisite. `Details125.lean` combines the first halt
and tape score with the exact binary length, leading digits, second binary
length and second decimal length. `Result125.lean` supplies the exact
trajectory. The two second lengths appear in [scales.json](scales.json).
See the [mixed-base checks](../../proof295/score/README.md) for the
arithmetic certificate and independent Python verification.
