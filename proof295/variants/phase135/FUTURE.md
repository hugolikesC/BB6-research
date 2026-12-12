# Later multiplier-seven outputs on line 135

[The first-pass argument](ANALYSIS.md) determines later producer events without first solving the much longer read of those outputs. To reproduce the next ten events beyond the twelve already covered in [the short check](LARGE.md), run

```sh
python3 -B later.py
```

The listed index counts from zero in the original stream, including the four seeds. It identifies the front whose successful large test **produced** a multiplier-seven output. Its level is the physical level of that test. These are neither raw transition counts nor levels at which the new output will eventually be read.

| Original index | Producer level | Incoming delay | Bits in \(E-4599\) |
|---:|---:|---:|---:|
| 272334763 | 588414656 | 1 | 408502118 |
| 272334769 | 588414669 | 2 | 408502127 |
| 272334777 | 588414686 | 1 | 408502139 |
| 272334783 | 588414699 | 2 | 408502148 |
| 367407382957 | 793831463610 | 2 | 551111074398 |
| 367407382965 | 793831463627 | 1 | 551111074410 |
| 367407382971 | 793831463640 | 2 | 551111074419 |
| 505373947557248 | 1091926180848770 | 1 | 758060921335823 |
| 505373947557254 | 1091926180848783 | 2 | 758060921335832 |
| 1407678290831370993 | 3041472136426674478 | 1 | 2111517436247056427 |

[The verifier](later.py) uses the original 3,072-output reference. Extending the initial writer through level 90 consumes just 43 entries and produces all required inputs. The largest offset has 65 bits. Input exponents and reader levels are below \(2^{840}\), so the simultaneous logarithm separation of [the common proof](../../../teams/G/RESULT.md) still applies. The reader scans the three ordinary multipliers by the rules of [the phase analysis](ANALYSIS.md), checking that only 1 and 3 are needed here. For each explicitly read item it checks all pending tests and the level of every large row. Each of the ten rows occurs on the first pending test.

The only skipped runs have a certified first crossing on **both** halves of every pair. This rules out large rows anywhere inside them, as in section 1 of the phase analysis. In particular, no synchronization step is allowed to hide earlier large tests. The count identity before the tenth entry is
\[
 3076 + 649 + 2\cdot703839145415683634
   =1407678290831370993 .
\]
These terms count the exact initial entries, the individual further advances and the entries in repeated pairs. The script checks the first pending test of the next entry at that index directly. Because it succeeds on the first test, the other pending tests, if any, concern the same front with an increment, as usual.

The nearest group of four is tightly spaced. The gap between the fourth and fifth producer levels is 793,243,048,911. Computing the fifth event's raw Fibonacci term \(F_{793831463614}\) in the direct phase strategy would already use over 500 billion bits, by \(F_n\ge\phi^{n-2}\) and \(\phi^3>4\). This is a cost of that particular representation. The sparse producer description still fits in a short proof.


## Exponent widths

The last column is the bit length of the absolute output exponent at that test minus the initial offset 4,599. For each row the test is the first on its input, so section 2 of [the phase analysis](ANALYSIS.md) gives the same displacement identity with \(R,K\) replaced by that row's level and original index. Write \(e\) for the input exponent relative to \(q_*\) and set \(U=2^{4604+e}\). With \(y=n-C-eL\), the normalized magnitude satisfies
\[
 \left|
 \frac{E-4599}{U}
   -\frac32\,\frac{q_*}{2^{4604}}\left(\phi^{y-t}-1\right)
 \right| < 0.0001.
\]
Indeed \(F_{R+4}=q_*2^e\phi^{y-t}\) up to less than one, while \(D=q_*2^e\) up to the writer offsets normalized back to the reference and the sum of the removed entries. Each individual offset of the initial writer has at most 65 bits. Only 43 entries are removed, all from its explicit start. The normalized sum error is less than \(2^{100}\), against an anchor of 4,605 bits. The linear terms in the displacement identity are negligible since \(R,K<2^{80}\) and \(e>400000000\).

The verifier uses \(1.621<q_*/2^{4604}<1.622\). It brackets \(y-t\) by the scaled proxy's thousandth floor with one extra thousandth of tolerance on either side. Comparing integer powers using \(1.618033<\phi<1.618034\) then places the full normalized interval strictly between two successive powers of two. This yields the bit length independently of any multi-hundred-million-bit expansion.

