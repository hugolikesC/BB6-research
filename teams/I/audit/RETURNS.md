# Return powers and raw path certificates

I reviewed the restart and arity version of [returns.cpp](../returns.cpp), the concatenation writer in [path.hpp](../path.hpp) and the separate [path1 checker](../check_path.py). I found no incorrect accepted shortcut in the cases below. The checker can certify a prefix directly from its instruction sequence even if the return heuristic is discarded.

## Why reuse preserves the literal run

The running history is the ordered list of the most recent $h$ instruction numbers, packed into four-bit units. The range is $1\le h\le16$, so the low unit always contains the latest instruction. Its target determines the current state. The 16-unit setting uses a full 64-bit mask. The warm-up collects candidates only after $h$ actual instructions. The selected history is reached on the actual tape, with its current state recorded. If the warm-up search times out, the fallback uses its actual final history. There is no assumption that a selected history will ever recur.

**Claim.** At a chosen live history and state, a complete level-$k$ block executes exactly $r^k$ positive returns to that history, where $2\le r\le8$ is the arity. Its stored tape domain consists of all cells read, relative to the entry head. Its state and history at exit equal those at entry.

At level zero the program executes at least one raw action and continues to the first return, stop, clock limit or timeout. Completion requires a live return. Coincidence of the clock limit with a live return is harmless. Higher levels concatenate $r$ smaller complete blocks, checking that the next child may start. An incomplete last child keeps the result incomplete. Early termination or a new search preserves the already executed prefix, and an incomplete power is never installed as a return.

At each level the preimage comparison covers the entire read interval of the candidate. Since moves are by one, every cell between two reads is itself read. Each such read is determined by the preimage or an earlier write. Induction on time gives the same instructions, writes, intermediate histories, clock, displacement and terminal history. The target of the final instruction restores the same state. A hit can therefore leave both the history and the state variables untouched. Cells outside that domain are unchanged. This also proves the claim for reused children of a larger block.

The branching tree chooses a candidate. A lookup error that returns a different record cannot change the result unless all preimage bits, the level and the duration check agree. Any disagreement causes a miss. A restart discards the history-specific trees and keeps the physical tape, state, head and accumulated prefix. Each invocation of the outer loop makes positive progress. A complete top-level call would cost at least $r^{60}\ge 2^{60}$ steps before adding warm-up cost, so the finite query reaches its clock limit, halt, timeout or resource cutoff first.

## Direct proof by composition

For a nonempty word of raw actions, let $I$ be its interval of read cells, measured from its initial head. Let $U$ give the first value read at each cell and $V$ give the last value written. A path summary contains $I,U,V$ and its entry state, exit state, duration, displacement and set of instruction numbers. Its claim is universal over all outside tape data.

A leaf for slot $2q+b$ requires only read bit $b$ at zero and uses the actual table action. The path encoding adds one to the slot for its identifier. A join of two summaries $A,B$ first checks that the exit state of $A$ is the entry state of $B$. Since no leaf has entry state Z, an early halt cannot be followed by more instructions. Translate $I_B,U_B,V_B$ by the displacement of $A$. Compare $V_A$ with $U_B$ on the intersection of the two intervals.

* Agreement is necessary. The final writes of the first child determine the second child's initial tape on every shared read.
* Agreement is sufficient. On the union of the intervals prescribe $U_A$ wherever available and $U_B$ elsewhere. The first child runs and establishes all requirements of the second. The resulting tape has $V_B$ on the translated second interval and $V_A$ on the remainder of the first.
* The union is contiguous. The second child's first read is either within the first child's read interval or at its neighboring landing cell. Durations and displacements add, and the instruction masks combine by union.

This proves the summary by induction on increasing node IDs. The bit-vector checker shifts both children to their common left edge before these operations. The sparse validation test below replays individual slots instead. The root must require a blank tape, the stated seed and either the whole budget or a counted final halt by that time. The fresh landing is included in the reported extrema even when it lies outside the read domain. Any landing outside that domain remains blank. Only a zero budget permits the empty path.

The writer appends one raw instruction by joining earlier equal-length pending groups to its left. Occupied lengths are the set bits of the processed count. Reading these from shortest to longest and consistently prepending the older group restores chronological order. Power concatenation likewise puts the earlier path first. A hash collision can evict an ordered pair, but reuse requires equality of both child identifiers. All emitted references are to earlier nodes or literal slots.

## Bounds and fixes checked

* A stored block reads only offsets from $-1024$ through $1023$. A call begins at a head of absolute value at most $2^{20}$. The buffer has 1,024 spare cells on each side. Reading the saved domain, copying it and comparing the candidate's split cells remain within allocation, including calls exactly at a margin. A hit checks the new absolute position before the next call. The direct interpreter checks the bound before reading. Relative positions and concatenated displacements fit signed 32-bit storage. The total elapsed clock is bounded by $2^{60}$ and the saturated power counter multiplies by at most eight in unsigned 64 bits.
* I reproduced a capacity mismatch in the first checker. Both one-way writers `1RA1RA` and `1LA1LA` gave valid 21-line certificates at 65,537 steps that exceeded the earlier 65,536-cell default. Both now pass under the larger default. The width bound is checked before construction of wide masks, and the separate aggregate cost bound prevents unlimited accumulation of wide summaries. A resource rejection is inconclusive. The default aggregate bound can reject a large valid program even if its number of nodes fits the writer.
* The writer now increments the literal clock after the proof append succeeds, avoiding an extra tick on an aborted append. The record count is cumulative across restarts although current tree storage is reset. This can limit later reuse without permitting an incorrect result. A LIMIT output is never an endpoint certificate.
* As with the other standalone checker, the transcript's identifier is a label. An application linking an answer to a specific snapshot must check the named table, seed and budget as well.

## Checks

From `teams/I`, run

~~~sh
mkdir -p .work
nice -n 16 ../../build-cxx returns.cpp -o .work/returns
nice -n 16 python3 -B audit/paths.py .work/returns
~~~

[The audit script](paths.py) enumerates every compatible raw word of one to three instructions on five selected transition tables. It tries every ordered pair of such words on its table, comparing the bit-vector join with direct symbolic execution using dictionaries of first reads and last writes. There were 1,399 accepted and 9,095 rejected combinations, with exact agreement.

The short simulator test expands each emitted internal node on 68 queries, including settings with arities 2, 3, 5 and 8. It replayed 9,995 nodes covering 2,781,868 raw instructions when counted separately, compared all 68 complete tapes and observed 2,573 restarts and 8,711 steps from cache hits. Separate tests checked both wide writers, both orientations of a two-cell oscillator at $2^{60}$ and arities 2, 3 and 8. The checker rejected 23 malformed certificates and three examples violating deliberately narrowed resource bounds. These finite checks support the manual review. No run in this audit decides any future behavior of a holdout.

## Second verifier by cancellation of stack prefixes

[stacks.py](stacks.py) implements another verification argument for entries of [the return ledger](../returns.tsv), independent of the integer-mask checker and its driver. It takes the selected table and recipe, regenerates the path, checks its digest and obtains the entire tape by composing finite byte strings.

At entry put the cut immediately to the left of the head, so the head reads the first symbol of the right stack. Both stacks are nearest first. A nonempty path consumes prefix words $(L,R)$ and leaves $(U,V)$ with both underlying tails fixed. Always $R\ne\epsilon$. The exit cut puts the head on the side of the last move. A right move places the newly written bit on the left stack, and a left move places it on the right stack. This determines every primitive signature.

Before composing $A$ followed by $B$, check the control states. If $A$ exits left, write $R_B=bW$ and use $(b L_B,W)$ as the second input at this cut. This reindexes the same head cell on the left stack instead of the right and leaves the second output unchanged. Now compose on each side separately. For prefix rewrites $x\mapsto u$ followed by $y\mapsto v$:

* If $u=yz$, the composed rewrite is $x\mapsto vz$.
* If $y=uz$, it is $xz\mapsto v$.
* In every other case the two prefixes require unequal bits before the shorter one ends, so composition fails.

Each case follows by appending the same arbitrary suffix on that side. This proves the composition rules simultaneously for both sides and then for a whole program by induction on its record order. The demanded prefixes record exactly the union of reads. Their lengths satisfy $|L|+|R|=|U|+|V|$ because each primitive reads and writes one cell and cancellation preserves the net change.

With a blank input all of $L$ and $R$ must be zero. In coordinates from the initial head the read interval is $[-|L|, |R|-1]$, with output $\operatorname{reverse}(U)V$ in physical order. Its final head is $|U|-|L|$ after a right move, or one less after a left move. If this adds a fresh landing to the visited interval, the verifier inserts the corresponding blank. It checks the state, mask, clock, head, extremes, population and entire tape against the ledger. No displacement stored by the primary checker enters this calculation.

~~~sh
nice -n 16 python3 -B audit/stacks.py .work/returns
~~~

The default cases are lines 223, 395 and 478. I verified all three through $2^{60}$ transitions each, covering 27,341 concatenations and 1,021 cells of final visited intervals. Pass `--lines` followed by one or more recorded line numbers to select different rows or `--all` for the entire ledger.
