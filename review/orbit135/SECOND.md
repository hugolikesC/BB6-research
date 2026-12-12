# A second integer evaluation of the phase for snapshot line 135

The [first evaluation](../../proof295/variants/phase135/ANALYSIS.md)
uses a sparse list of 86 actions for the exponent, a ratio of two
arithmetic-geometric means with downward rounding and a long division
before multiplying by the exponent. This [separate C program](independent.c)
starts with the four original queue entries. It uses a different
argument of the second mean, rounds upward, then multiplies and takes
a remainder **before** dividing. No file produced by the first
calculation is an input to this program. Both programs use the GMP
integer library and the same underlying mathematical reduction.

## Inputs and target

Write \(\phi=(1+\sqrt 5)/2\), \(K=272334777\), \(R=588414686\).
The [prefix review](README.md) derives
\[
 e=\frac{3(F_{R+4}-D-9)-(R-1)-4K}{2}-4599,
\]
where \(D\) is the sum of the first \(K\) original, unincremented
entries, including the four seeds. The comparison needs the point
\[
              h=(e\log_\phi 2)\bmod 6
\]
on the circle of circumference six to within two units of
\(2^{-128}\). A terminal calculation then tests every possible
incoming state at that precision. It allows the machine to halt
earlier.

## Reproduction

The code uses C11, POSIX, GMP with 64-bit limbs, and assertions.
Build from this directory. On macOS set SDKROOT to the output of
xcrun --show-sdk-path if the compiler requires it. Use the local
include and library paths for GMP when necessary.

```sh
cc -O3 -std=c11 -Wall -Wextra independent.c -lgmp -o independent
python3 -B check_independent.py
./independent --exponent
./independent --full > alternate.log
python3 -B compare_full.py alternate.log
```

The [small regression test](check_independent.py) uses a separate
directed logarithm series from [check_agm.py](check_agm.py).
It checks eight precisions from 1024 to 4096 bits, including cases
where the auxiliary power of two changes, and uses mock exponents
to test the remainder calculation. The
[small transcript](independent-tests.log) records the results.
The exponent-only mode takes the real exponent through the full
integer calculation without running either mean.

The full mode is computationally expensive. It is single-threaded,
has a hard ceiling of 566,000,000 bytes of live GMP allocations, and
uses one approximately 51 MB temporary file. At regular progress
points it checks peak process memory and pauses on a high host load.
For this review the same C function was built as a loadable module
and called once from a low-priority process with the two integer
arguments 408502784 and 2. The command-line version above passes
exactly those arguments.

## Original sum and exponent

The register starts at 5, the level at 1, and the queue at
\((3,6,12,28)\), with sum 49. The function original_sum implements
the [ordinary queue rows](../../proof295/reader/Queue295.lean) directly.
It stores the initial 32 original entries as unsigned integers and
updates the pending increments there. All 16 takes and the tests
before the cutoff use those entries. The [separate replay](audit.py)
also gives their unmodified sum as 57,061,002,134,682, below \(2^{46}\).
The formula intermediates for storing them fit in 64 bits. Later
small quantities use levels at most 38, widths through level 40,
indices below \(2^{29}\), and the same early fronts.

Every test in this generation prefix is small, an inequality checked
against the current front. A test increases the live sum by one in
addition to its outputs, so the difference of the original sum and
the live sum decreases by one. A take increases the difference by the
actual removed front. This difference is 6,802,196 at the cutoff.

For a block of \(k\) pairs at level \(n\), starting at register \(x\),
one pair takes the physical sum \(q\) to \(8q+c\) with
\(c=2B_n+3x+B_{n-1}-4\) and adds two to \(x\). Thus the offsets
are \(c,c+6,\ldots,c+6(k-1)\). Use
\[
 S=\frac{8^k-1}{7},\quad
 T=\frac{S-k}{7},\qquad q_{\rm next}=8^k q+cS+6T.
\]
Here \(S=\sum_{j<k}8^{k-1-j}\) and
\(T=\sum_{j<k}j8^{k-1-j}\), so both divisions are exact.
The program uses no block skips until the 3072-output checkpoint,
then stops exactly at \(K\). It checks generation level 38, register
11,222,699 and absolute exponent 408,502,133 at that point.

The Fibonacci calculation maintains \(F_j,F_{j+1}\) while appending
the binary digits of \(R+4\) to \(j\), starting at zero. The formulas
are \(F_{2j}=F_j(2F_{j+1}-F_j)\) and
\(F_{2j+1}=F_j^2+F_{j+1}^2\). The program verifies evenness before
the final division in the formula for \(e\). It checks \(e>0\)
and binary length 408,502,139. The diagnostic residues of \(D,F,e\)
use \(2^{257}(2^{251}-9)\). These residues compare separate methods
for computing the exponent, while the actual calculation uses the
full integers.

## A different ratio of means

Put
\[
 n=408502784,\qquad s=n+192,\qquad S=2^s,\qquad
 m=2^{29},\qquad t=2^{-m}.
\]
For the test mode, \(m\) is the least power of two at least \(n+256\).
Let \(M(a,b)\) denote the arithmetic-geometric mean.
The integral argument in
[Section 7 of the first evaluation](../../proof295/variants/phase135/ANALYSIS.md)
gives
\[
 J(u)=\frac{\pi}{2M(1,u)},\qquad
 |J(u)-\ln(4/u)|\le u/2\quad(0<u<1).
\]
A verification of the substitutions and error bound is included
in the [prefix review](README.md).

Take \(a=M(1,t)\), \(b=M(1,\phi t)\), \(X=J(t)\), \(Y=J(\phi t)\).
Thus \(b>a\) and
\[
 L_*=\frac{b}{(m+2)(b-a)}
      =\frac{X}{(m+2)(X-Y)}.
\]
Now \(|X-(m+2)\ln2|\le t/2\) and
\(|X-Y-\ln\phi|<2t\). Since \(\ln\phi,X-Y>1/3\)
and \(\ln2<1\),
\[
      |L_*-\log_\phi2|<20t<2^{-n-200}.
\]

### Strict upward rounding

Use integers \(A,B\) and a power \(h\) which is zero or a power of
two. Their represented values are \(A/S\) and \(B/(S2^h)\).
Initially \(A=S,h=m\). Take \(B=S\) for the base mean and
\[
                 B=\left\lfloor
                    (S+\lfloor\sqrt{5S^2}\rfloor)/2
                   \right\rfloor+1
\]
for the second mean. The latter exceeds \(\phi S\) by less than one.
For each iteration take the **old** values in both updates
\[
 A'=\left\lfloor(A+\lfloor B/2^h\rfloor)/2\right\rfloor+1,\qquad
 B'=\left\lfloor\sqrt{AB/2^{h\bmod2}}\right\rfloor+1,\qquad
 h'=\lfloor h/2\rfloor .
\]
The integer division before taking a square root does not alter the
floored result. The only odd auxiliary exponent is 1. The two
updates exceed the exact arithmetic and geometric operations on the
represented numbers by at most one unit of their respective new grids.

Every stored integer has at least \(s-39\) bits. At every rounding,
the value immediately before rounding, in its own grid units, is
therefore at least \(2^{s-40}-1\). Each local relative overestimate
is at most \(2^{41-s}\). Monotonicity and homogeneity imply after at
most 120 updates including the initial rounding as an extra operation
that both values are at least the true iterates and at most a factor
\[
        (1+2^{41-s})^{121}<1+2^{49-s}
\]
above them. The last strict bound follows by the geometric series
majorant with ratio \(121\cdot2^{41-s}\).

At termination \(h=0\) and \(0\le A-B\le8\). The true limiting
mean is between the two true iterates. Returning \(B/S\) incurs
relative error at most \(2^{49-s}=2^{-n-143}\). In fact its ratio
to the true mean lies between \(B/A\ge1-8\cdot2^{40-s}\) and
\(1+2^{49-s}\).

### Sensitivity and circular error

Here \(X<m+2\), so
\[
     \frac{b-a}{b}=\frac{X-Y}{X}>
          \frac1{3(m+2)}>2^{-31}.
\]
Thus the error relative to \(b-a\) in the difference of the two
returned values is at most \(2^{32}\cdot 2^{-n-143}\). Since
\(0<L_*<3\), replacing both means by their returned values
changes the ratio by less than \(2^{-n-108}\).

Let \(A_0,B_0\) be the two returned integers respectively and
\(D_0=(m+2)(B_0-A_0)>0\). Combining the estimates gives
\[
                |B_0/D_0-\log_\phi 2|<2^{-n-107}.
\]
Multiplication by \(e<2^{408502139}\) still leaves an error below
\(2^{-752}\) for the full-size run. Compute
\[
     r=(e B_0)\bmod(6D_0),\qquad
     p=\left\lfloor\frac{2^{192}r}{D_0}\right\rfloor,\qquad
     v=\lfloor p/2^{64}\rfloor .
\]
Working modulo \(6D_0\) before the division gives exactly the
remainder required for the circle modulo six. The implementation reads
the nonnegative product in consecutive groups of 64-bit limbs, from
most significant to least. Appending a group of \(k\) limbs multiplies
the running remainder by \(2^{64k}\) and adds that group's value,
after which it reduces again. In test mode direct reduction of the
whole product independently checks this implementation.

Consequently the circular distance of \(v/2^{128}\) from the true
phase is at most \(2^{-128}+2^{-752}<2\cdot2^{-128}\).
This is the input tolerance of the independent terminal routine
in [audit.py](audit.py).
