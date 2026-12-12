# Independent arithmetic audit of line 295

**The queue reaches the predicted prehalting branch.** I reproduced the
same 251-digit zero-based emission index and reader level as
[Team G](../../teams/G/RESULT.md), using independent integer code, a different
anchor, base-2 cutoffs, a modular separation certificate using one rational
approximant, and a different synchronization calculation. I read the
discovery scripts before implementing this audit, so this is a separate
verification of their prediction, not a blind rediscovery.

The machine is
`1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`. This note verifies the
arithmetic after the word-run reduction. Its inputs are the transitions
of `predictBounceNonZ` and `predictBounceZ` in Part4 of the
[DeepMind word-run reduction](https://github.com/google-deepmind/cryptids/tree/main/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH).
The conversion from the literal machine to those rules, including the terminal
branch, is a separate proof obligation. I used the provided Part4 copy, whose
`tm` is a reflected and renamed twin. I have not used its table as the
literal machine table. No timing result is asserted here.

## Kernel-checked comparison

The independent proof in [proof.md](proof.md) derives the cutoffs, all
exceptional-strip margins and their gate implication without using real
numbers. [Compare295.lean](Compare295.lean) exports
`Check295.comparison : Check295.Comparison`. Lean 4.19 checked it using
`propext`, `Classical.choice` and `Quot.sound`. This is a universal
theorem about queue entries with a certified margin. It can be used with
the [writer](../../teams/G/writer/Interface.lean) and
[reader](../../proof295/jumps/Lift295.lean) regardless of the Python
trace. See [the replay instructions](proof.md#replay).

The [raw machine transfer](../../proof295/Transfer295.lean) is a
separate part of the project. The arithmetic theorem on its own
does not produce a blank-tape halting proof or a runtime.

## Reproduction

Run with Python 3 and assertions enabled, from this directory.

```sh
python3 independent295.py > replay.json
diff -u audit.json replay.json
```

[The verifier](independent295.py) is self-contained and imports no
discovery scripts. [The output](audit.json) gives the complete integers.
The production anchor is at 3,072 emissions, has bit length 4,604, and
corresponds to reader level 7,558, delay 2. Exponents in this audit count
from this anchor, so they differ by 1,536 from Team G's exponents, which
start after 2,048 emissions. The final branch has delay 1 and a base-2
logarithmic margin strictly between 0.18 and 0.19, even allowing all
rounding errors.

## Reduced dynamics and indexing

Use Fibonacci numbers with \(F_0=0,F_1=1\). Put
\(B_i=F_{i+3}-2\), \(J_i=F_{i+5}-i\). The code calls the principal family
\(S(n,x)\), where \(S(1,x)\) means `.S1` and \(S(n,x)\) for \(n\ge2\)
means `.S (n-2)`. Reverse the Part4 list, putting the oldest queue item
first. At startup \((n,x)=(1,4)\) and the queue is \((4,4,12,26)\). At any
step let \(a,b,c,z=B_{n-1},B_n,B_{n+1},B_{n+2}\) and \(Q\) denote the
current sum.

* When \(x\ge b+2\), append \(Q+x-1\) and go to \((n+1,x-b-1)\).
* When \(x=b+1\), pop the oldest value \(v\), append \(Q+z\) using
  the old sum, and go to \((n,v+c+1-a)=(n,v+b+3)\). The first Part4
  bounce puts \(Q+z-1\) at the newest position, and the intervening Z
  bounce adds the last unit. For \(n=2\) this is Z1 with \(a=1\).
* When \(2\le x\le b\), append \(3Q+b+x-3\) and go to
  \((n-1,x+a+3)\). The up branch then appends \(Q'+x+a+2\) with
  the new sum and goes to \((n,x+2)\).
* At \(x=1\), use the following cases only, with \(v\) now the oldest
  unconsumed value. All other cases are excluded below.
  * For \(v<b\), append \(3Q+b-2v-2\), increase the oldest value by 1,
    and go to \((n-1,a+3)\), then up to \((n,2)\).
  * For \(v\ge b+2\), append \(Q\), temporarily withdraw \(v\), and
    reach M1 with \(m=v-b\). If \(m\le c\), append
    \(3Q'+c+m-3\) with the current sum, restore \(v+1\) at the oldest
    end, and go to \((n,2)\). This is \(b+2\le v\le z-2\).
  * Otherwise require \(m\ge c+2\), append \(Q'+m-1\), and reach M2
    with \(l=m-c-1=v-z+1\). At \(v\ge2z\) one has \(l\ge z+1\), the
    terminal branch. For \(z+1\le v\le2z-2\), append
    \(7Q''+3z+b+3l-9\) using the current sum, restore \(z+l=v+1\)
    at the oldest end, and go to \((n-1,a+5)\), then up to \((n,4)\).

In the verified producer segment all necessary queue entries remain among
the four original entries and the explicitly computed 3,072 outputs.
There are only 561 genuine pops before generation of the decisive output.
The temporary withdrawal from the oldest end in M1 is restored in every
nonterminal visit. At a fixed \(n\) a down-up pair increases \(x\) by 2.
Its new sum has parity \(x+a\). Every subsequent such pair at this level
has this same sum parity and both outputs have parity \(a+b-1\).
The remaining pair count is \(1+\lfloor(b-x)/2\rfloor\) when \(x\le b\).
These identities explain the only batched operation in `producer()`.

After the decisive output has been emitted, later appends cannot change
any earlier entry. The reader may therefore keep advancing until it meets
that output. The reader tests the oldest item only, using the just-proved
cases. The queue cannot empty when using these cases, since genuine pops
always have an accompanying append. The initial up step and one down-up
pair bring the computation to the first consumption, at \(n=2,x=4\).

## A reader that does not need the remaining sum

Before processing a queued value \(v\), use \(n\) for its projected
consumption level, and \(t\in\{0,1,2\}\) for the number of special
\(x=1\) tests preceding consumption. The tests occur at
\(r=n-t+1+j\) with value \(v+j\), for \(0\le j<t\).
Indeed each nonterminal special visit increases the oldest entry by one and
returns to an even \(x\in\{2,4\}\). For \(r\ge3\), \(B_r\ge6\), so
down-up pairs reach \(B_r+1\) when \(B_r\) is odd. Otherwise they reach
\(B_r+2\) and go up to another special test at level \(r+1\).
The Fibonacci parity sequence implies \(B_r\) is even just at multiples
of 3, precluding a third test.

If these tests are safe, the pop and next up step reach
\((n+1,v+t+2)\). Take the least \(m>n\) with
\(J_m>J_n+v+t\), which exists by Fibonacci growth. Since
\(J_i-J_{i-1}=B_i+1\), the up steps reach the level \(m\) with
\[
 u=J_m-J_n-v-t\in[1,B_m+1],\qquad x=B_m+3-u .
\]
Before \(m\) the up branch is mandatory. If \(u\) is even, the next
consumption is at \(m\), without a special test. If \(u\) is odd, the
pairs reach \(B_m+2\) and there is a special test at \(m+1\).
This includes the boundary \(u=1\), with zero intervening pairs.

Define \(p=(J_n-t)\bmod2\), and set \(p'=p\mathbin{\mathrm{xor}}(v\bmod2)\).
The parity of \(J_i\) on residues \(0,\ldots,5\pmod6\) is
\((1,1,1,0,0,0)\). Hence for \(k=m-n\) and \(R=(n+3p)\bmod6\),
\[
 t'=(1,1,2,0,0,0)_{(R+k+3(v\bmod 2))\bmod6},\quad n'=m+t'.
\]
The same table checks \(p'=(J_{n'}-t')\bmod2\). The explicit first
3,076 reader events in `exact_read()` use the direct carry, check all
special boundaries, and separately check these threshold and delay identities.

## Error separation for the large part

Write \(H=2^{850}\) for a convenient size bound, \(q\) for the anchor sum,
and \(Q_* = q2^e\). Each successive output has form \(v=dQ+b'\) for
\(d\in\{1,3,7\}\). The exponent increases by
\(l_d=\log_2(d+1)\), an integer. The new sum is
\((d+1)Q+b'+b''\), where \(b''\) accommodates changes at the oldest end.
The code checks singleton offsets and old-end changes against \(H\), and
checks \(4B_n+100<H\) for the pair batches, which bounds all their
offsets. Thus \(|b'|<H\), \(|b'+b''|<4H\). Dividing each sum by its
power of two and summing a geometric series shows
\[
 |Q/2^e-q|<4H,\qquad |v-dQ_*|<32H\,2^e .
\]
Because \(q\ge2^{4400}\), the latter error is less than
\(2^{-3500}Q_*\), also ensuring positivity.

Let \(\phi=(1+\sqrt5)/2\). Use the integer scale \(P=2^{2240}\) and
write \(M,D_d,A,L_q\) for the floors of \(P\log_2\) of
\(\phi,d,\sqrt5,q\), respectively. Set \(C=L_q+A-5M\) and
\(Y=nM-C-eP\). The code computes the logarithms by outward-rounded
squaring of mantissas, testing that both endpoints give the same next bit.
The two endpoints of a rational interval around \(\phi\) give the same
final integer. Consequently
\[
 Y/P = \log_2\frac{\phi^{n+5}}{\sqrt5Q_*}+O((n+7)/P)
\]
with absolute implied constant 1. For \(n+100<H\), even allowing the
extra fixed multiples of \(M,D_d,A\) below, the error in logarithmic
comparisons is less than \(2^{-1380}\).

To rule out all near ties simultaneously, `prove_margin()` finds
integers \(U,V\) by the Euclidean algorithm, then checks them directly.
Let \(\delta(X)\) be the distance to \(P\mathbb Z\). For every
\(K\in\{C+D_d,C+D_d-A:d=1,3,7\}\) it verifies
\[
 \frac{\delta(VK)-H|VM-UP|}{V} > P\,2^{-960}.
\]
For \(|j|<H\) the left side is at most \(\delta(jM-K)\), by the triangle
inequality and \(\delta(Vx)\le V\delta(x)\). This protects every comparison
below, since integer shifts of \(M\) can be absorbed into \(j\), and multiples
of \(P\) do not affect the distance.

By the Fibonacci identity
\(F_i=(\phi^i-(-1/\phi)^i)/\sqrt5\), which satisfies the two initial
values and recurrence, the tests for \(m=n+k\), \(1\le k\le5\), compare
\(\phi^{n+5}(\phi^k-1)/\sqrt5\) with \(dQ_*\) up to absolute error
less than \(2^{-3500}Q_*+10\), including \(t\) and the linear terms.
For \(k=1,2,3,4\), the values of \(\phi^k-1\) are
\(1/\phi,\phi,2\phi,\sqrt5\phi^2\). Thus the successive nonnegative
cutoffs for \(Y\) are

| \(d\) | Cutoffs in descending order |
|---:|---|
| 1 | \(M\) |
| 3 | \(D_3+M, D_3-M\) |
| 7 | \(D_7+M, D_7-M, D_7-M-P, D_7-2M-A\) |

The first acceptable \(k\) equals one plus the count of cutoffs above
\(Y\). The omitted next cutoff is strictly negative with a fixed margin,
since \(\phi^2-1>1,\phi^3-1>3,\phi^5-1>7\).
The update adds \((k+t')M-l_d P\) to \(Y\). Each listed lower cutoff,
including 0 for the last case, satisfies \(\text{lower}+kM\ge l_dP\),
so \(Y\ge tM\) holds by induction, starting with the explicit anchor.

For each preceding special test the comparisons are with
\(B_r,B_{r+2},2B_{r+2}\), with adjacent exceptional values excluded.
Their leading Fibonacci approximations relative to \(Q_*\) have base-2
logs given by \(Y/P\) plus \((r-n-2)\log_2\phi\),
\((r-n)\log_2\phi\), or \(1+(r-n)\log_2\phi\). These are all covered
by the same separation check. A log gap of at least \(2^{-961}\) from a
quantity of size at least \(Q_*\) gives an absolute gap exceeding
\(2^{-964}Q_*\), since \(1-2^{-s}\ge s/4\) for \(0\le s\le1\).
All additive corrections above and the few neighboring exceptional integers
are therefore harmless. Since the first special threshold is the smallest
and every comparison has that margin, the terminal branch occurs exactly
when
\[
 t>0\qquad\text{and}\qquad Y-tM<D_d-M-P .
\]
Only \(d=7\) can satisfy this, by the lower bound on \(Y\). These arguments
apply to the finite arithmetic trace, which ends with \(n+100<H\).
All actual reader levels increase, so the same bound applies inside every
skipped interval without presupposing a machine outcome.

## Verification of skipped events

A repeated ordinary pair uses multipliers 3 and 1 and equal parity, so
\(p\) is unchanged over a pair. Neither entry can halt. The map on
\((R,Y)\) is independent of the previous delay.

* If \(Y\ge5M\) at pair entry, both choices have \(k=1\), because
  \(5M>D_3+M\) and \(6M-2P>M\). A residue cycle of length \(j\) raising
  the level by \(h\) translates \(Y\) by \(hM-3jP\). The largest entry
  requirement within that cycle is explicitly computed. Checking both
  extremal entries of an arithmetic progression ensures every repeated
  cycle has valid branch choices. The final delay is taken from the cycle.
* For an even pair repeated while \(0\le Y<5M\), write \(Y=iM+f\)
  with \(0\le f<M\). On each of the five possible lifts \(i\), and each
  of six reduced residues \(R-i\pmod6\), the program splits the full range
  of integer \(f\) at every cutoff, propagating translated subintervals.
  After 20 pairs the exact lists coincide for all five lifts with the same
  reduced residue, **including the final delay**. The images lie in
  \([0,5M)\). Thus this property can be used repeatedly in groups of 20.
  To skip a multiple of 20 pairs, the program reserves the final 20.
  The true state before those last 20 is in the indicated range. The new
  exponent fixes \(f=(-C-eP)\bmod M\) and
  \(R-i=(\lceil(C+eP)/M\rceil+3p)\bmod6\). Replacing the unknown lift
  by zero and evaluating the reserved 20 pairs recovers the exact final
  \((R,Y,t)\). As \(Y=nM-C-eP\) it recovers \(n\) as well.

The counter check in the output verifies that the skipped pairs and explicit
steps add up to the full output index. No bound on the number of iterations
is used as evidence of nonhalting. Failure of any check terminates the
verifier without a positive certificate.
