# Three low bits of two exact halting times

The arithmetic replay gives the following values, including the final
step into state Z. The moment is measured on the queue *before* the gate.

| Line | Time modulo eight | Moment modulo two | Rotation queries |
|---|---:|---:|---:|
| 295 | 6 | 1 | 125 |
| 125 | 3 | 1 | 166 |

The exact clock and the two halting computations have Lean proofs.
The additional evaluation of these residues uses integer Python code
and the argument below. There is no Lean claim about the time modulo
eight here.

From this directory run

```
python3 -B test_clock8.py
python3 -B clock8.py 295
python3 -B clock8.py 125
```

Add `-v` for progress or `--alternate` for 40 extra logarithm bits and a
60-pair window. The default replay compares all the counts in
[clock8.json](clock8.json). The alternative compares the two terminal
residues. Both use Python 3.9 or newer with assertions enabled and no
third-party packages. The integer labels for the two machines come
from [the family replay](../../review/family/README.md).

## Charging real queue steps

Use the oldest-first live queue of the
[row derivation](../../teams/G/BRIDGE.md), and write \(q,l,m\) for
its sum, length, and sum weighted by age. The newest item has age zero.
Let \(a=B_{n-1}, b=B_n\) with \(B_n=F_{n+3}-2\). The coefficients of
the seven raw duration polynomials are in
[clock_check.py](../../teams/G/clock_check.py). The tests compare every
coefficient with the unreduced costs, including the exceptional middle
branches. The elapsed time starts at 53,561 for line 295 and 52,581 for
line 125. In the second case the first advance adds 130,301 steps to
reach the four-entry state used in the Lean proof.

The row charges only require \(q\bmod8,l\bmod2,m\bmod2\). All
coefficients involving \(l\) are multiples of four. Only an advance
changes the parity of \(l\), so \(l\equiv n+1\pmod2\) on 295 and
\(l\equiv n\pmod2\) on 125. The Fibonacci and climb labels repeat
modulo eight after 24 levels. The replay verifies a return of their
four initial residues and uses the deterministic recurrence.

A new item adds the old sum to the moment. Removing the oldest item
\(v\) subtracts \((l-1)v\). Applying these two rules and the temporary
front changes gives the following full-row increments modulo two.

| Action | Change in moment |
|---|---|
| Advance | \(q\) |
| Take | \(q-lv\) |
| Ordinary pair | \(3q+b+x-3\) |
| Small test | \(l+1+q+b\) |
| Middle test | \(l+1+q\) |
| Large test | \(l+q\) |

The gate charges its cost without any further moment update. The
coefficient of the old moment in a fee equals four modulo eight, except
for a large nonterminal test where it is zero. Every segment therefore
acts on a moment bit and a time residue by

\[
   (m,T)\mapsto(m\mathbin{\mathrm{xor}}p,\ T+d+4hm\bmod8).
\]

There are 32 such actions. Composing the actions in chronological order
adds a cross term \(4p_1h_2\) to the constant fee. Ignoring that term or
commuting the factors can change the answer. The implementation checks
all compositions and that every eighth power is the identity.

## Reconstructing one read

A reader event starts just before its inherited tests, with level
parameter \(n\), delay \(t\), and an original entry \(v\). The test
levels are \(n-t+1,\ldots,n\). Finish each test's ordinary pairs and any
intermediate advance before the take at level \(n\). After that take,
apply the \(k\) advances to the crossing, finish the ordinary pairs
there, and make one more advance if the new delay is positive. The
last advance leaves the next test pending. This convention charges
each row exactly once. The terminal case here has one pending test
and goes straight to the gate.

An ordinary pair updates

\[
      x'=x+2,\qquad q'=8q+2b+a+3x-4.
\]

After the first pair \(q\equiv2b+a+3x-10\pmod8\) in terms of the
new register. From there, four further pairs restore the register and
sum residues and give the identity action. This is checked for all
24 level classes, both length parities, all sums and all registers.
The count \(P=\lfloor(b+2-x)/2\rfloor\) is known modulo four from
the register and width modulo eight. For \(P>0\), use
\(1+((P-1)\bmod4)\) pairs instead.

The warm prefix uses exact levels, values, thresholds and pair counts.
The first accelerated event checks its initial sum separately.
Thereafter the [separation argument](../../review/family/README.md)
applies. Its gap to a crossing exceeds 32, including all additive
corrections. At the crossing level \(j=n+k\), if \(x_0\) is the
arrival register, then

\[
  B_j+2-x_0=\sum_{i=n+1}^j(B_i+1)-(v+t)-1.
\]

Consequently at least one ordinary pair occurs. A pending test also
has a positive pair count, since it starts at register two or four at
a level above 7,500. The most recent crossing ends at level \(n-t\)
and register \(B_{n-t}+1+[t>0]\) before the possible extra advance.
Thus the next initial sum follows from \((n,t)\) alone.

For a mark of width \(b'\), put \(d=2^{b'}-1\) and use \(M,S,D_d,Y\)
from the family replay. The zero-based test number \(i<t\) is small
if \(Y\ge D_d+(t+1-i)M\), middle if that fails and
\(Y\ge D_d+(t-1-i)M\), and large otherwise. These compare the original
entry with the two Fibonacci labels two levels apart. The separate
gate test is done first. The same separation covers all comparisons.
The start, crossing, delay and entry residue then determine the entire
action of a successful event.

## Charging long intervals

The producer maintains its own sum. After its first ordinary pair,
the two residues in a pair are \(v,6-v\) modulo eight, and the first
residue advances by four each pair. This follows by substituting the
stabilized sum into both output equations. For pair starts above or
at \(9M\), both crossings have offset one and every inherited test is
small. The second entry starts at least at \(10M-2S\). Find a cycle in
the level modulo 24, delay, parity and first entry. Record the minimum
phase over the cycle and its net drift. Skip whole copies only while
that minimum stays above or at \(9M\). The action of the cycle is
raised to the number of copies.

For pairs of even values with \(Y<5M\), the routine `window` partitions
all possible phases into integer intervals. It compares the nine
lifts \(z+iM\), \(0\le z<M\), \(0\le i<9\), adjusting the level by
\(i\). Each higher decision boundary clips the right endpoint of
the current interval. The offsets stay fixed throughout the resulting
cell and the final phase has slope one. Every lift gives the same
level, delay and phase after 40 pairs. Every lift below \(5M\) stays
below \(9M\) at pair starts and returns below \(5M\) each 20 pairs.
This controls all sliding windows along the actual walk. Delay at
the start of a window is immaterial for the control once the parity
parameter is known.

The first 40 actual pairs are charged directly. Each subsequent
group of two pairs can use the preceding 40 pairs to reconstruct
its starting state. The clipped cells include all cuts for the four
new entries, including their pending test types. The extra two
pairs return the first entry residue to its initial value. With
\(p=(1+\lfloor n/3\rfloor-t)\bmod2\), a constant on these even
entries, the control residue is \(n+3p\bmod6\). The phase coordinate

\[
       u=(Y-nM)\bmod(24M)
\]

rotates by \(-6S\) per group. Indeed the change in \(nM\) cancels the
corresponding change in \(Y\). Given \(u=hM+z\), a possible starting
level of the window is congruent to \(-h+i\bmod24\) at lift \(i\).
This reconstructs the correct template and the exact level residue
after synchronization. The eight columns of the partition cover
both possible parities and the four even initial residues. Each
column carries ordered actions.

## Euclidean evaluation of ordered products

For an integer rotation \(x\mapsto x+a\bmod N\), reflect the
coordinates by \(x\mapsto N-1-x\) when \(a>N/2\). This changes the
step to \(N-a\) while preserving chronological order. The case of
zero step uses a single power.

Start a complete block at \(u\in[0,a)\). Its entries are
\(u,u+a,\ldots<N\), the next block starting at
\(u-N\bmod a\). Each cut \(c\) of the current partition changes
only entry \(\lfloor c/a\rfloor\), at coordinate \(c\bmod a\).
Include \(N\) itself as a cut replacing an expired entry by the
identity. Sorting the changes gives all complete-block products
and all prefix products. Large quotients use run lengths between
change sites.

A query beginning within a block uses the inverse of the preceding
prefix on the left. Its endpoint contributes a prefix on the right.
If there are \(w>0\) wraps, include the first complete block and
recurse on exactly \(w-1\) further blocks, now modulo \(a\) with step
\(-N\bmod a\). With no wrap, the two prefixes alone give the result.
The modulus strictly decreases. The recursion retains both endpoint
positions, the length and the wrap count. For \(N=qa+r\), every
complete block has length \(q+[u<r]\). When \(r>0\), a wrap of the
induced rotation occurs exactly on the shorter blocks. Subtracting
the true inner length from the maximum possible inner length
therefore gives the new wrap count. For \(r=0\) all lengths are
equal and the count is zero. Reflection complements the count.

The tests compare 2,880 such products with direct walks, including
sparse quotients and both orientations. They also compare 6,426
individual row actions against unreduced summaries, 576 complete
events against direct row choices and matrix powers, and 98,574
pairs against direct reader walks. These are checks of the
implementation. The interval coverage and integer replay are what
let the calculation include the interiors of the huge skips.
