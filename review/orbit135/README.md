# Independent arithmetic review for the candidate gate of line 135

The machine is `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`.
This review concerns [the phase argument](../../proof295/variants/phase135/ANALYSIS.md).
Applying my independent terminal code to the
[reported phase](../../proof295/variants/phase135/evaluation.log)
forces a halt by the indicated test, allowing an earlier halt. The
[second calculation](SECOND.md) describes a separate route to the
large phase. The prefix and terminal checks on this page use only
small integers compared with either full computation.

## Reproduce the checks

Use Python 3.9 or later with assertions enabled in this directory.

```sh
python3 -B audit.py --compare
python3 -B audit.py --compare 0x2dc1ebf412c4d52eecb891b4b248a6444
python3 -B check_agm.py
```

[The first log](audit.log) and [the second log](agm.log) record the
results. Omitting `--compare` removes all imports from the proof under
review. To evaluate the terminal window for a separately certified
hexadecimal phase, run `python3 -B audit.py 0x...` with the value
of `phase128`. Its input is the residue in units of \(2^{-128}\)
on a circle of circumference six, with error at most two units.

The checks begin with the four-entry seed at level 1 and register 5.
The [startup](../../proof295/variants/Link.lean) connects it to the
machine. The real question after that startup is whether the reader
can safely reach, and then pass, the test on the new multiplier-seven
entry. An earlier halt also suffices for a positive halting result.

## Independent prefix and exponent checks

[The checker](audit.py) uses exact integers for the 3,072 warm outputs.
The ordinary producer prefix starts with \((3,6,12,28)\). Its first
taken value is tested from \((4,2)\) in the pending-test notation.
The warm reader verifies all 3,968 tests explicitly and recovers
\((7132,2)\). For the stage after that, the checker uses the modulus
\[
 M=2^{257}(2^{251}-9).
\]
The ordinary pair acts on \((q,x,1)\) by the matrix
\[
 \begin{pmatrix}
  8&3&2B_n+B_{n-1}-4\\
  0&1&2\\
  0&0&1
 \end{pmatrix}.
\]
Here \(B_n=F_{n+3}-2\), and \(q\) is the physical sum. Binary
matrix powers give the new sum and register. The change of the
physical sum over such a block is the change of the sum of unmodified
outputs. At short rows the checker updates the two sums separately.
All removed values are from known early entries. No cutoff depends on
a truncated large value. This recovers the sum \(D\) of the first
\(K=272334777\) values modulo \(M\), the front-adjusted difference
\(D-q=6802196\) modulo \(M\), and the same generation level 38,
register 11,222,699 and relative exponent 408,497,534 as in the
straight-line program. The comparison mode checked the full warm
queue and the residue of \(D\) against that program. Equality modulo
\(M\) alone does not prove equality of giant integers.

The prefix reader here uses a different fixed-point calculation.
For a positive ratio at least one, normalize it to \([1,2)\) and
square its binary mantissa repeatedly. Each step rounds down at
scale \(2^{768}\), halves when necessary and records that halving
as a bit. The resulting 320-bit scaled logarithm is a lower bound,
since every rounding decreases the logarithm and the final
normalized mantissa is at least one. Applying this to a reciprocal
times a power of two gives an upper bound. The verifier checks the
quotient floors at 256 bits, using an integer square root to enclose
\(\phi\). Thus all logarithms used in the prefix are certified
to within one unit of \(2^{-256}\). Their arguments are
\(2,3,7,q_*^2 5\) for the warm sum \(q_*\), and the logarithm
base is \(\phi\).

At each uncompressed read the checker compares the phase directly
to the three test thresholds. It updates the bit from the current
level and pending delay. It skips a group only on a cycle of
\((n\bmod6,t)\) with phase at least 9 at the start of every pair.
This suffices for the two forced first crossings and strictly small
test inputs. A first half decreases the phase by at most
\(2\log_\phi 2-1<2\). Along cycle repetitions the record of
all phases is translated by a constant, so only the lowest cycle
needs checking. The checker used 406 direct reads and skipped
272,331,296 individual entries. No explicit tested distance from
a nontrivial cut was as small as 0.0176. A 256-bit scale error over
these fewer than a billion steps and the physical bounds in the
phase argument are both below \(2^{-96}\), the checker's working
margin.

The independent result is the same three further large tests,
with zero-based input indices including the four seed entries.

| Input index | Producing level |
|---:|---:|
| 272334763 | 588414656 |
| 272334769 | 588414669 |
| 272334777 | 588414686 |

Let \(R=588414686, F=F_{R+4}\). Before the third of these large
tests, the register is 1 and no increment has been made to its input.
Summing \(B_r+1\) over \(1\le r<R\) gives \(F-5-(R-1)\).
Each take adds its actual front plus two. The front sum is \(D\)
plus one for each successful test, and the tests also raised the
register by one each, with two extra units on each return to 4.
For \(A\) pair rows, \(S\) tests and \(J\) returns to 4 this gives
\[
 2(K+A+S+J)=F-D-9-(R-1).
\]
The absolute exponent is \(E=R-1+K+3(A+S+J)\). Consequently
\[
 2E=3(F-D-9)-(R-1)-4K.
\]
Independently, fast Fibonacci doubling modulo \(M\) and the matrix
calculation above give
\[
 (E-4599)\bmod 2^{256}
 =\mathtt{80067db9d210c806fdc53f1660f73b7fe76df365d4de61bcd294ca657cfc9e60}_{16}.
\]

## Boundary cases and damping

I compared the extra branch signatures in the pinned
[Part 2](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH/Part2.lean)
and [Part 3](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH/Part3.lean)
with the [local sweeps](../../proof295/Front295.lean). This was a
source-level review of the additional signatures. It did not invoke
the original repository's Lean environment. At test level \(r\) put
\(b=B_r,c=B_{r+1},z=B_{r+2}\), so \(z=b+c+2\).
The oldest item is last in the reversed list. The Z sweep isolates
that last item and the Z return restores it.

* At \(v=b\) the S equality branch places \(w+b+1\) last.
  Its Z return restores at 2.
* At \(v=z-1\), M1 receives \(c+1\), hence the M1 equality
  branch places \(w+z\) last. The M2Z return is one level down at
  \(B_{r-1}+5\), and the up step leaves 4.
* At \(v=b+1\) the first intermediate argument is 1. The low
  return restores the old stream as \(v,w+1\). The higher one
  uses the argument \(w-c\), so its middle case also restores
  \(v,w+1\). Its high case halts. The cases \(w=c,c+1,c+z\)
  cannot occur at the required large levels by the ratio check below.
* At \(v=z\) the second intermediate argument is 1. The new
  unmodified front is larger than \(z\), so the M2 halting rule
  applies. At \(v=2z-1\) the argument is \(z\) and the M2 equality
  return restores \(2z\) at the front.

In every successful exceptional case the exit register is even and
small. The pending-test count is governed by width parity as in an
ordinary return. For a merge after \(j\) prior tests, the new front
is \(V+j+w+1\). With \(t-j-1\) remaining increments this gives
the correct combined term \(V+w+t\). In the shift case, one fewer
unit is present on the current input and one more on the next input.
Their changes to the boundary bit cancel. A perturbation can modify
the intervening level, so the bit calculation applies at the end of
the group.

The checker independently separates both \(\alpha=(d+1)d'/d\)
and \(1+\alpha\) by more than \(10^{-3}\) from
\(\phi^j,2\phi^j\), \(1\le j\le17\), for all six possible
adjacencies. It uses a rational enclosure of width \(10^{-12}\)
for \(\phi\). Hence the perturbation of the second entry cannot
trigger another exceptional strip. The only lower power needed in
the merged case is \(\phi^{-1}<1\), whereas the merged ratio
exceeds two. These inequalities have ample room for the at most
unit shifts and the stated physical error.

For high even runs the checker verifies all six residues and both
parities. After four single items the six-step return advances
exactly twelve levels. The verified transient and the remaining
partial cycle together add at most nine over the mean of two levels
per item. In the low regime the last short group leaves phase
below 24. Thus the allowance 64 absorbs both a partial pair and the
bounded high excess. For odd runs the elementary bound of six levels
per pair suffices. Using \(4.320<3\log_\phi 2<4.322\) gives the
two slopes in the phase argument.

The last two pair counts are computed after inputs \(K-2,K-1\).
The direct reader confirms that the jump from \(R-5\) to \(R-2\)
has no intermediate pair run at \(R-3\), an important omission in
the odd-level total. The checked upper bounds for the two input
ratios to \(F\) are 0.260 and 0.346. The bounds
\(F_R/F<0.146, F_{R-1}/F<0.091, F_{R+2}/F>0.381\) follow
from the same rational comparisons and Binet's formula. They imply
the stated pair-count lower bounds. The difference
\[
  0.32\cdot0.123-1.68\cdot0.091/4=0.00114
\]
is positive, allowing the fixed number of terminal pairs to be
left unconsumed and all errors linear in \(R\) to be absorbed.
This verifies the need for the second even block and checks the
sign of the damping claim.

## Terminal shift and independent phase tests

Here \(R\equiv2\pmod6\). At level \(R-1\) the final pair
leaves \(x=B_{R-1}+2\), and the physical sum has parity
\(x+B_{R-2}\), which is odd. The up output is therefore odd
and the sum after it is even. The sum \(D\) is even too. Thus
the bit just before the preparations is zero, and it was one
throughout the terminal even pairs. The two preparations both
preserve zero since \(B_R\) is odd. The target exponent \(E\)
**includes** that final up and excludes the preparations.
The 320 even pairs start at exponent \(E-961\). The seven
itself is at \(E+2\).

The independent terminal routine uses representatives of the full
phase, with no preliminary reduction of the position modulo six.
It enumerates entering pairs \((n,t)\) compatible with the bit and
the interval \(t\le y\le64\), checks all pending tests explicitly
and uses the ordinary crossing inequalities. It also checks the four
items before the cut against the exceptional strips. Every checked
phase must coalesce to a unique final pair, with all comparisons
strictly outside the error tolerance. Twenty artificial inputs,
including both sides of all eight interval endpoints at a displacement
of five billionths, agreed with the updated phase prediction.
[The actual replay](actual.log) checks all 95 possible entering states
at the reported phase. The minimum distance from a comparison cut
exceeds 0.002068321771 after accounting for errors. The states
coalesce with one test pending and signed gate distance less than
−0.715201182556. Thus this particular phase forces a halt by the
target test. The earlier tests may already have halted the machine.

## Audit of the large logarithm bounds

The change of variable \(u=(x-ab/x)/2\) in the integral of the
phase argument has derivative \((1+ab/x^2)/2\), and runs from
minus infinity to plus infinity. The transformed integrand acquires
a factor of two, canceled by symmetry. This verifies the stated
arithmetic-geometric mean identity. In \(J(t)\) the substitution
\(x\mapsto1/(tx)\) interchanges the integrals on either side of
\(1/\sqrt t\). The loss from dropping the second radical is at
most \(t^2\int_0^{1/\sqrt t}x\,dx=t/2\). The asinh correction
is between zero and \(t/2\), so the absolute error from
\(\log(4/t)\) is indeed at most \(t/2\).

For the integer iteration, the use of the half-exponent rounded up
and the odd-exponent factor under the square root is exact before
rounding. Removing the remaining exponent when it becomes one
commutes with rounding down. The minimum-bit checks imply a relative
rounding loss at most \(2^{40}/S\) per round. Homogeneity bounds
the total relative error by the sum of those losses. With at most
150 rounds and two terminal grid units, the bound
\(160\cdot 2^{40}/S\) in the phase argument suffices. The relative
gap between the means exceeds \(1/(3m)>2^{-31}\). Their difference
therefore loses at most 32 bits of relative precision. The resulting
error estimate before binary long division is conservative.

[check_agm.py](check_agm.py) compares the scaled iteration against
a separate outward-rounded logarithm series for seven precisions
between 1,000 and 4,096 bits. The series uses
\(\log r=2\sum_{k\ge0}z^{2k+1}/(2k+1)\) for
\(z=(r-1)/(r+1)\le1/3\). Its unscaled tail after \(m\) terms
is less than \(3^{-2m}\). All seven quotient floors matched, and
the sixteen-chunk divisions agreed with direct integer division.
The quotient floor need not agree in general. The full verifier
only requires a difference below two units, followed by a second
floor after multiplication by \(E-4599\).

These checks support the mathematical reduction and the terminal
comparison. [The local word-run verification](../../proof295/variants/Exceptional135.lean)
and [the second integer computation](SECOND.md) have separate scopes.
The entire proof has not been formalized.
