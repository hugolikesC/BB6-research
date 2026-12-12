# Matching digits from two different starts

The two clocks on [lines 125 and 295](../family/README.md) measure ordinary tape transitions up to and including first halt. Write $T$ for one of those clocks, and $N$ for the number of ones at that halt when the missing instruction writes one.

Both starts satisfy $6T<25N^2$. For both, the first $\lfloor Q/100\rfloor$ fractional bits of $6T/N$ agree with those of $149/196$. The scale $Q$ is determined separately for each machine by the [terminal producer test](../../proof295/variants/COMMON_RATIO.md). The matching bits begin as follows.

~~~text
11 000010100111001011110 000010100111001011110 ...
~~~

The same statement for $3T/N$ uses $149/392$, which inserts a zero at the front. The ellipsis covers only a **finite** range. The calculation does not claim periodicity forever.

## What each check establishes

* The [last-block argument](../../proof295/variants/LAST_BLOCK.md) is an ordinary mathematical proof. It bounds the error remaining after the quadratic and linear terms of the row clock are removed. Its assumptions and its use on [these two starts](../../proof295/variants/COMMON_RATIO.md) can be checked separately.
* The [endpoint arithmetic](../../proof295/variants/common_ratio.py) checks the final levels modulo 48, the score parities, and the fractional blocks from both [family receipts](../family/README.md). The [finite tests](../../proof295/variants/phase135/second.py) try 351 artificial final blocks. Optional [literal tape code](../../proof295/variants/phase135/raw_clock.c) checks another start on the same graph through 46,444,647 steps. See [recorded output](arithmetic.txt).
* For line 295 a [Lean theorem](../../teams/G/RATIO.md) gives a two-sided error bound for the related quantity $T/N^2$. The strict sign used for multiples of six follows separately from the paper argument above. No proof of the first stopping gate on line 135 is used here.

## Reproduction from the repository root

Run the [family check](../family/README.md) first to reproduce the underlying receipts. These checks themselves use only Python 3.10 or later with assertions enabled.

~~~sh
python3 -B proof295/variants/common_ratio.py
python3 -B proof295/variants/phase135/second.py
~~~

For the extra start on line 135 use a C compiler.

~~~sh
mkdir -p .tools
cc -O2 proof295/variants/phase135/raw_clock.c -o .tools/raw_clock
python3 -B proof295/variants/phase135/second.py .tools/raw_clock
~~~

For the formal error estimate and conditional floor identity on line 295, use Lean 4.19.0 and run `python3 -B teams/G/check_lean.py ratio`. This command checks different claims from the endpoint digit tests above.
