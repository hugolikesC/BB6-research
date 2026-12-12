# Identical repeating prefixes in two halting machines

For snapshot lines **125** and **295**, let \(T\) be the exact blank-tape time, including the halt transition. Let \(N\) count ones at halt, with the missing action writing one. Use the [common verifier's](../../review/family/README.md) parameters \(q_*,e\) separately on each line, and put \(Q=q_*2^e\).

**Result.** Both machines satisfy \(6T<25N^2\). On both, the fractional parts of \(6T/N\) and \(3T/N\) agree respectively with the binary expansions of \(149/196\) and \(149/392\) for at least \(\lfloor Q/100\rfloor\) binary places. In particular the fractional part of \(6T/N\) starts with two ones followed by repetitions of the 21-digit block

~~~text
000010100111001011110
~~~

This finite prefix is astronomically long. For \(3T/N\) the same digits have one zero prepended. The proof gives a definite number of matching places, leaving open the later digits.

The result uses the [ordinary row clock](../../teams/G/CLOCK.md), the [common verifier](../../review/family/README.md) and the general [last-block calculation](LAST_BLOCK.md). **No result about line 135 is required.** The check [common_ratio.py](common_ratio.py) takes the two family receipts as input. Run the preceding family verification first to recompute those receipts, then run **python3 -B common_ratio.py** from this directory.

## 1. A long final block on each line

Both final entries are the third outputs of large producer tests. Their preceding originals are the second outputs of those tests and have multiplier 1. Given the ideal queue scale \(Q\) immediately before the final output, the preceding output has ideal size \(Q/2\). The family proof puts its true value below \(0.501Q\). The same proof gives delay 1 at the terminal test, and
\[
              1.375Q<F_{n+4}<1.911Q
\]
for the final reader level \(n\). This interval covers both rows of the family table.

With \(B_r=F_{r+3}-2\), the last crossing is at level \(n-1\). The entering register is the preceding original plus its inherited delay and 2, less any intervening widths. It is therefore below \(0.501Q+4\). The crossing width \(F_{n+2}-1\) exceeds \(0.524Q-2\) since \(\phi^2<2.62\) and \(1.375/2.62>0.524\). Thus more than \(Q/100\) consecutive pairs occur immediately before the last up. Writing \(a=B_{n-1}, b=B_n\), this up starts at \(x=a+2\), since it ends with register 1.

Set \(M=2^{e+\lambda(q_*)+40}\), where \(\lambda\) is binary length. In particular \(Q\le M2^{-40}\), and \(k>9\log_2 M\) for the final pair count \(k\), as is already clear from the size of \(e\). The family verifier starts at level 1. Its four-entry seed on 295 has sum 46 at time 53,561, and the three-entry seed on 125 has sum 42 at time 52,581. Every old front used through this gate is bounded by \(8Q\) by the same original-entry estimates, since the terminal multiplier is 7 and all earlier ideal inputs are smaller. The register after a take is the corresponding width plus the front and two. All widths and both neighboring Fibonacci cutoffs are below \(4Q\). The number of up rows is \(n-1\), and the number of pairs is bounded by \(F_{n+4}\) from summing register displacements. More precisely, with \(I\) takes, \(D\) the sum of consumed originals, \(x_0\) the initial register and \(\ell_0\) the initial queue length, the terminal length and number \(P\) of pair rows satisfy
\[
       2P\le F_{n+4}-D-x_0-4-(n-1)-2I,\qquad
       \ell=\ell_0+F_{n+4}-D-x_0-4-2I.
\]
For the first equation, the positive test count and the number of returns at 4 have been discarded. The second equation counts two additional entries per successful test and per return at 4, which exactly cancels those discarded terms. It follows as well that \(\ell\equiv\ell_0+n-1\bmod 2\), since every completed row except an up changes length by an even number. Queue lengths are nondecreasing. These facts bound all lengths, row counts, inputs and registers by \(M\), and give \(|N-16X|<M\) by the score formula. Every complete row increases the sum or leaves it fixed. The affine offset of a complete row is below \(2^{18}M\) by the individual output bounds of the quadratic estimate. The climb recurrence gives the same bound \(4096M^3\) on both climb durations as in [the clock estimate](../../teams/G/COST.md). These are all the size hypotheses for the [last-block calculation](LAST_BLOCK.md). The small changes to the initial sum and time are absorbed by the displayed error there.

## 2. The identical fractional expansions

Put \(X\) for the final live queue sum and \(Z=N-16X\). The ordinary score formula gives \(Z=\ell-3b+a+n+(n\bmod2)+21\). With
\[
           J=56000a+204400b+135838 ,
\]
the last-block result proves
\[
 \left|\frac{6T}{N}
       -\left(25N-50Z-\frac{J}{392}\right)\right|
                        <\frac{2^{-k}}{392}.
\]
Since \(19600Z+J>0\) by substitution, \(6T<25N^2\) follows.

For a residue modulo 784 both Fibonacci coefficients in \(J\) are divisible by 56, so the Fibonacci values modulo 14 suffice. Their period divides 48, as checked by \(F_{48},F_{49}\bmod14\). The two family receipts give the following table.

| Line | \(n\bmod48\) | \(J\bmod784\) | \(N\bmod2\) |
|---:|---:|---:|---:|
| 125 | 31 | 94 | 1 |
| 295 | 40 | 94 | 1 |

The last column uses \(N\equiv\ell_0+n+a+b\bmod2\). Thus the fractional part of the rational approximation to \(6T/N\) is \(298/392=149/196\), and its integer part is even. Halving gives \(149/392\) for the fractional part of the approximation to \(3T/N\). Neither denominator divides a power of two. At every binary shift through \(k\) places, the error is strictly smaller than the minimum possible distance of the shifted approximation to an integer. Consequently all these binary places agree. The [last-block calculation](LAST_BLOCK.md) proves period 21 after removing the powers of two. Binary long division verifies the digits above.

## 3. Consequence for the square ratio on line 295

Use \(P\) in the notation of [the Lean ratio result](../../teams/G/RATIO.md), distinct from the earlier temporary pair count. Its bound is \(2^P|6T-25N^2|<N^2\). Combined with the strict sign just proved, for **all** integers \(1\le m\le2^P\) this implies
\[
                 \left\lfloor mT/N^2\right\rfloor
                       =\left\lfloor(25m-1)/6\right\rfloor .
\]
Indeed \(25m-1<6mT/N^2<25m\). This includes multiples of six. The implication is the content of the conditional Lean lemma **QuotientDigits.floor_below**. The sign used here is a paper consequence of the exact clock.
