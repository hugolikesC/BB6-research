# Audit of overlapping interval exits

I checked [arches.cpp](../arches.cpp) and [halo.cpp](../halo.cpp), including the table-change predicate in [machine.hpp](../machine.hpp). I found no incorrect accepted transition or array-index counterexample in this review. The argument concerns the finite prefixes computed by these programs.

## Contract and composition

A cut at $c$ and radius $w$ cells define the interval $[c-w,c+w)$ and the entering head $c-1$ or $c$. The exit operation interprets instructions until the first of an outside move, a halt and the clock limit. It counts every transition through that event, records the final head in its extrema and never reads a cell outside the interval. The move attaining the outer endpoint writes the cell being departed. Outside cells are unchanged.

For an inner call with cut offset $a$, the resulting head and both extrema are shifted by $a$. The parent uses the returned tape, including any cells that overlap the next child. Each call consumes a positive integer duration. Nested calls use strictly smaller radii. Induction on radius, then on remaining time, proves exact composition, with the direct interpreter as base. A terminal call at a cut is never followed by another child. Both programs install an entry only for a genuine outside move. An outside move into Z is terminal on reuse too.

### The three child cuts in arches

Write $w=2h$. In parent coordinates the central child initially reads at $-1$ or $0$. Its possible nonterminal exits are $-h-1$ and $h$, entering children centered at $-h$ and $h$ respectively. The left child exits at $-2h-1$ or $0$, and the right child at $-1$ or $2h$. This exhausts all possible transfers and includes $h=1$. The child ending at $0$ enters the central interval at its right initial cell. The one ending at $-1$ enters at the left initial cell.

In the centered case the child words are the high half of the left word and the low half of the right word. The two far halves are untouched. For an offset child the low and high halves of one word suffice. When the radius is at most 64 all relative cell positions including exits are in $[-65,64]$. The ordinary nonzero shifts in this split use at most 32 bits. The literal base uses bit indices at most 63. The 64-bit all-ones mask is handled separately.

### The variable-radius cut in halo

A tape letter consists of $b$ bits, $2\le b\le6$. The parent contains $k$ letters on each side. In a still-active parent of radius $k>1$ an entering head has one of the forms $p=ab$ and $p=ab-1$ for integer $|a|<k$. At the first call $a=0$. The C++ expression

~~~cpp
(p >= 0 ? p+1 : p) / b
~~~

recovers $a$ in both cases by truncation toward zero. The lower bound $b\ge2$ is necessary for this formula. At zero offset the program chooses $1\le r<k$. At nonzero offset it chooses $r=k-|a|$ or $r=\min(|a|, k-|a|)$. Each child lies inside the parent and has a smaller positive radius. The child exits to $(a-r)b-1$ or $(a+r)b$. If $a-r=-k$ or $a+r=k$, the corresponding cell is outside the parent. Every other transfer again has the stated form with absolute offset smaller than $k$. This closes the induction and excludes both zero-radius calls and recursive writes into the parent's own memo layer.

There are at most 256 nested radii, $w=kb\le1536$, and all positions fit signed 16-bit storage. The largest quotient used for sizing a layer starts with $2^{15}k^2$, which can reach $2^{31}$. Its first operand is explicitly 64-bit. The one-letter index uses at most $12\cdot2^{2b}$ entries. The remaining layers use a hash range bounded by the allocated slot count. Aliases are checked against the current slot's control, read dependencies, actual exit direction and every required letter.

## Exactness of partial matches

A right exit reads no left cell below the recorded minimum $m$. In arches the required left bits have indices $w+m$ through $w-1$. For a left exit with maximum $M$ the required right bits have indices $0$ through $M$. The fully traversed half is compared without trimming. Unchecked bits of the other half are copied from the current tape. A fresh visit therefore reads the same instruction sequence by induction on its positive duration. No unchecked bit can be overwritten, since each write first reads that cell.

In halo the same interval is rounded outward to whole letters. For a right exit, $0\le w+m\le w$ gives the first required letter $\lfloor(w+m)/b\rfloor$. For a left exit, $w-1\le w+M<2w$ gives the exclusive upper index $\lfloor(w+M)/b\rfloor+1$. The final head outside the interval is excluded from the byte span. Aliases may still point to a reused slot, so the current key bytes and the current exit are authoritative. Loss of a candidate through collision or eviction only changes the amount of work.

The rule mask is the union over the entire saved local path. Each participating rule must have been unchanged since the entry generation. Local cycle skipping requires an identical state, head and complete interval at two different times. An exact repeated path contributes no new extrema or mask bits. The halo snapshot is saved before the first comparison on each layer, including the delayed comparison after 32 child transfers.

## Limits and reset

The top cut advances by one radius at a time. Thus each new arches pair shares one word with the previous pair, and any new word is at the contiguous end of its vector. The initial words are on distinct vectors. Reading a final head just beyond allocated words returns zero. In halo each top interval keeps one extra letter of margin on both physical boundaries for the final head. Its touched range is expanded before recursion and cleared before the next query, even after a work cutoff. An incompletely written memo slot has generation zero and cannot be reused.

Both command lines validate width, recursion parameters, budget, states and rule syntax. The stream consists of whitespace-delimited tokens. The numeric and tape bounds concern computations after parsing. They do not bound the allocation for arbitrarily large input tokens before validation. Tests and benchmarks use ordinary bounded research inputs.

## Checks

Run from `teams/I` with Python 3.9+ and a C++17 compiler.

~~~sh
mkdir -p .work
nice -n 16 ../../build-cxx arches.cpp -o .work/arches
nice -n 16 ../../build-cxx halo.cpp -o .work/halo
nice -n 16 python3 -B audit/edges.py .work/arches .work/halo
~~~

[The test](edges.py) checked 1,304,320 outgoing arcs, all 64 mask widths, 688 complete endpoint comparisons across eight simulator configurations, 28 malformed inputs and a fresh query after each simulator exhausted a work cap. The endpoints include one-step stops, two mirrored two-cell oscillators at $2^{60}$, budgets on either side of cut crossings and starts in A and F from seven snapshot tables. The local executables recorded 2,318 partial matches and 20,892 raw steps reused across different tables. These are workload counters rather than proof assumptions. The arches executable used for this first test predates the additional work-progress field on a LIMIT row. The test checks only the LIMIT marker on that row.
