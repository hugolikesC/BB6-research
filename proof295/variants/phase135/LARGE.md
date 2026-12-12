# An unconditional long prefix for snapshot line 135

The literal machine [with the D start after reflection](../Link.lean) executes **strictly more than**
\[
                             2^{\,2^{\,10^{251}}}
\]
raw transitions on a blank tape before it could halt. The proof exhibits a physical checkpoint with more than this many 1s. It neither assumes nor proves an eventual halt.

The [uniform extension](SUPER.md) strengthens the exponent by excluding all exceptional equalities through a later finite prefix.

From this directory run `python3 -B large_prefix.py` with assertions enabled. [The script](large_prefix.py) checks an initial arithmetic certificate and compares its summary to [the transcript](large_prefix.json). It uses Python integer arithmetic and the earlier [line 295 checker](../../../teams/G/verify.py). The separate large AGM computation in [the phase analysis](ANALYSIS.md) has no role here.

## The finite input to the reader

Sections 1–3 of [the phase analysis](ANALYSIS.md) give the raw reduction, original queue, exact initial reader and a compressed writer. Use the same 3,072-output anchor with physical sum \(q_*\) and absolute exponent 4,599. Continue the writer through all of level 1,200. The inputs to these writer rows use just 561 permanent takes among the already known entries. The script checks the maximum offset, exponent and all required indices against \(2^{840}\). Thus the [2,048-bit logarithm bounds and separation](../../../teams/G/bounds.py) apply to each ordinary comparison as in [the original proof](../../../teams/G/RESULT.md).

The code checks every multiplier-seven output separately. All 12 pass. The intervening homogeneous runs use the same verified finite cycles and interval synchronization as in the line 295 argument. The reader advances through every output of this writer, in addition to the four initial entries. It ends at \((n,t,p)\) with \(t=2,p=1\). Each pending zero-test gap is strict and the exceptional strips are avoided. As a result the actual machine reaches a checkpoint of level \(N=n-1\), register 1, before testing the next original entry. There is no need to know the value of this next entry. Each nonterminal row so far has preserved the length of the real queue or increased it, and the known prefix was always followed by whatever additional entries the machine generated.

## Exact scale of that checkpoint

Let \(I\) be the number of original entries consumed, including the four seeds, and \(D\) their sum before increments. Write \(e\) for the writer's cumulative exponent relative to the anchor, \(Q=q_*2^e\), \(F=F_{N+4}\), and \(E\) for the absolute exponent of the much longer trajectory up to this reader checkpoint. The original writer has removed only 561 entries and at most two residual increments are present. Thus \(D<2Q\) by the sum-error bound, since those removed entries all come from the initial explicit queue and \(e>2^{800}\). The reader finishes with \(y=n-C-eL>1000\). By Binet's formula,
\[
                    \log_\phi(F/Q)=y-2+\varepsilon,
                 \qquad |\varepsilon|<1.
\]
In particular \(D/F<2^{-600}\). As in section 2 of the phase analysis, the register displacement gives
\[
                 2E=3(F-D-9)-(N-1)-4I.
\]
Here there has been no successful test on the next entry, since the checkpoint precedes the first of the two pending tests.

Let \(q_N\) be the live sum at this physical checkpoint. The normalized bound
\[
                   |q_N 2^{4599-E}-q_*|<2^{42}
\]
follows by splitting the errors once more at the level-588,414,686 checkpoint of the phase analysis. The earlier part has sum error below \(2^{41}\). At that split the exponent relative to the anchor already exceeds \(2^{408502138}\). Every later Fibonacci term is bounded by \(2^{2^{850}}\), using \(n<2^{840}\). All consumed entries including increments come from the original finite writer and are smaller still. The same row formulas bound each later offset by \(2^{2^{851}}\). Their normalized geometric sum is less than one.

Write \(M\) for the actual number of 1s at this checkpoint and \(\lambda\) for binary length. There are \(3q_N\) marks in the queue P blocks. The other marks total less than \(2^{2^{851}}\), by the output count \(F-D-9-I\), the fixed register and the tail recursion. The explicit anchor satisfies \(1.621<q_*2^{-4604}<1.622\). Consequently
\[
               \lambda(M)=E+8,\qquad
     (1-2^{-500})\tfrac32F < E+8 < \tfrac32F.
\]
The last inequalities use \(N,I<2^{840}\) while \(F>2^{2^{800}-2}\).

Finally the script brackets the base-two logarithm of \(3F/2\). It takes the quotient and remainder of the scaled approximation
\[
     \frac{(N+4)P-\lfloor P\log_\phi\sqrt5\rfloor
        +\lfloor P\log_\phi3\rfloor-\lfloor PL\rfloor}{\lfloor PL\rfloor},
       \quad P=2^{2048}.
\]
The fractional part of this proxy is between 0.505 and 0.506. The log rounding changes the quotient by less than \(2^{-1100}\), since \(N<2^{840}\) and \(L>1\). Binet's correction is smaller still. In particular, the same integer part holds for \(\log_2(E+8)\). Hence \(\lambda(\lambda(M))\) equals the 252-digit integer `binary_length_of_binary_length_of_marks` in [the transcript](large_prefix.json). That integer exceeds \(10^{251}+1\). A transition adds at most one 1 from a blank start, proving the claimed duration.

This argument only bounds the finite prefix. The separate [phase calculation](ANALYSIS.md) proves eventual halting, and the [uniform extension](SUPER.md) gives a substantially larger lower bound.
