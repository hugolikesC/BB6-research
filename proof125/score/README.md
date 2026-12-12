# Exact gate and score for line 125

Use this directory with the line 125 Lean path. In particular, both
`writer.Interface` and `Geo295` have different contents from the modules
for line 295. The script `./score/build.sh`, run from `proof125`, chooses
the appropriate roots and the shared compiler lock.

## Dependencies

The exact score proof uses the raw queue and seven basic score modules from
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

## Recovering the consumed sum and the low bits

The marker count \(C\) includes two unread outputs of the last four-output
row. The earlier complete packets describe 55,461 compressed producer
steps after the warm interval. This exact row count
can be reproduced with `low125.py`. The Lean equality uses the mark count
and a decreasing measure in `Formula125.lean`. It does not require a
numerical assumption about the number of packets.

For each step, `gscore.SumPlan` gives a packet that computes the new
live sum by a power of two, an affine expression and division by 49.
A packet also specifies the total value of its newly issued entries.
Call the sum of these issued values \(D_1\), and call the final live
sum before the four-output row \(q_0\). That row contributes
\(3q_0-B_{18614}-1\) to the consumed prefix. The sum through the warm
interval, including the four original entries, is \(q+6059\). Thus

\[
 D=q+6059+D_1+3q_0-B_{18614}-1.
\]

In `Formula125.lean`, `packetSum` stops after \(C-4\) complete packet
outputs and then adds the two entries needed from the next row.
`BeforePairs.value` identifies this compressed calculation with the
consumed sum of the actual halting run by determinism of the queue
rows. Inserting this expression for \(D\) in the formula for \(w\)
gives the binary length without storing an expanded queue.

The low bits admit a much shorter calculation. The first 47 rows of the
last block are replayed in `Both125.lean`.
The remaining rows consist of a long run of ordinary pairs at level
18,613, an advance, and the final four-output row at level 18,614.
Write \(a=B_{18612}\), \(b=B_{18613}\) and
\(M=2^{3072}\). The pair count is at least 1,024. Each pair multiplies
the quantity

\[
 49\sum Q + 7(2b+a+3x-4)+6
\]

by eight, where \(x\) is the register before the pair. The running
quantity after all the pairs is therefore zero modulo \(M\).
Applying the advance and the potential identity then gives

\[
 \begin{aligned}
 49q_0+21b+14a &\equiv 9\pmod M,\\
 4q_0+b &= D+K+8626,\\
 49D+49(K+8626)+35b+56a &\equiv36\pmod M .
 \end{aligned}
\]

In particular the last equation recovers \(D\bmod M\) using only the
count and two labels. Every original entry consumed by the gate is at
most \(2q_0\). Using the ratios and \(3F_{N+4}\le8F_{N+2}\), this
bound forces another run of at least 1,024 ordinary pairs immediately
before the gate's last advance. `LowTail125.lean` applies the invariant
from `gscore.Tail` to that run. Substituting the resulting residue in
the tape count yields

\[
 49\sigma+49D+98K+336F_{N+2}+322F_{N+1}
    \equiv2048+49(N+(N\bmod2))\pmod M .
\]

The remaining Fibonacci residues use fast doubling after reduction of
the index modulo \(3\cdot2^{3071}\), proved in `Period125.lean`. Since
49 has an inverse modulo \(M\), these congruences determine 3,072 low
score bits and 3,071 low bits of \(w\). The residues are recorded in
[low125.json](low125.json).

Run `python3 -B low125.py` from this directory to check both the short
formula and a replay of all packets retaining the live and issued sums
modulo \(M\). The `--write` option regenerates `LowCheck125.lean` and
`low125.json`. The script `emit_gate.py` also generates `Both125.lean`.
After the main score build use `./score/build_low.sh` from `proof125`,
with `gscore.Trace`, `gscore.Aging`, `gscore.Discount`, `gscore.Unique`
and `gscore.Residues` already built in `teams/G`. The script isolates
the two shared sources that depend on the chosen writer, recompiling
`gscore.SumPlan` and `gscore.Tail` against line 125 in a separate
module root.

## The two exact integers

The theorem `Check295.Scale125.exact_ones125` in `Exact125.lean`
identifies the actual score with `scoreAt seed125 hitLevel` from the
[shared recursion](../../proof295/score/Value295.lean). The number of
emissions is at most \(F_{N+4}\), and every completed queue step produces
at least one emission. This finite bound suffices for the recursion that
recovers the final queue.

Running `./score/build_low.sh --clock` after the main and low-bit builds
adds a clock for the literal mirrored table. First run
`python3 -B check_lean.py --timed-only clock` from `teams/G` to build the
[`gtime` modules](../../teams/G/gtime) through `gtime.Charges`. The
script recompiles `gtime.Time` against the line 125 producer and proofs.

The initial three-entry queue is reached after 52,581 transitions.
Its first advance takes 130,301 transitions. `Clock125.lean` checks this
advance directly because the subsequent proofs use at least four queue
entries. Thus the first halt occurs at exactly

\[
  182882+\operatorname{elapsed}(F_{N+4}, \text{seed125}).
\]

The elapsed time includes the final move into state Z. The theorem
`Check295.Scale125.timed_digits` states the exact time, exact score,
both ends of the score, its binary length and the two second lengths
for this one computation. Both expressions are finite. Evaluating them
in full would be impractical.
