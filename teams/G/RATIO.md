# Quotient digits for line 295

Let `T = exactTime` count raw transitions through first halt and let
`Z = exactScore` count marked cells at that halt. Set
`r = hitExponent`, `w = totalPower` and `P = w + 9 − 12(r + 4620)`.

The theorem `Check295.Exact.clock_quotient295` in [Ratio.lean](gtime/Ratio.lean)
records the same raw run as `Check295.Scale295.precise295` and proves

* `2^(r+4604) ≤ P < 2^(r+4605)`.
* `0 < |6T − 25 Z²| < Z² / 2^P` with rational division.
* If `T / Z² = a / b` with positive integer denominator, then `b > 2^P`.
* For every integer `1 ≤ m ≤ 2^P` with `6 ∤ m`,
  `floor(mT / Z²) = floor(25m / 6)`.
* The integer part of `T / Z²` is 4. Its first fractional decimal digit is 1
  and all digits from place 2 through `floor(301P / 1000)` are 6.
  This covers at least `2^(r+4602)` decimal places.
  The binary prefixes agree with `25/6` through place `P`.

The finite prefix alone leaves open the sign of `6T − 25 Z²`. The
[separate first-order estimate](FIRST_ORDER.md) proves `6T < 25 Z²` on paper.
Using the conditional lemma `QuotientDigits.floor_below` this gives `floor(mT / Z²) = floor((25m − 1) / 6)` for
every `1 ≤ m ≤ 2^P`, including multiples of six.

## Proof

The terminal weighted ledger and the interval bounds in
[Ratios295.lean](../../proof295/score/Ratios295.lean) place the bit count `P` in the stated
interval. The group's [TimeRatio295.lean](../../proof295/score/TimeRatio295.lean) already bounds
`2^P |6T − 25 Z²|` by `Z²`. The low score certificate in
[LowScore.lean](gscore/LowScore.lean) makes `Z` odd. Consequently the difference is
nonzero, and the scaled quantity is even while `Z²` is odd. The upper
bound is therefore strict. If `bT = aZ²` and `1 ≤ b ≤ 2^P`, the nonzero
integer `6a − 25b` would have absolute value below one. This rules out
every such denominator. For each allowed `m`, the remainder of
`25m` modulo 6 belongs to 1 through 5, so displacing `25m/6` by strictly
less than a sixth preserves its floor. Powers of two and ten satisfy the
remainder condition. The kernel checks `10^301 ≤ 2^1000` to convert
precision across bases, and `25·10^d ≡ 40 (mod 60)` for every `d ≥ 2`
gives the repeated sixes.

## Rerun

Run from `teams/G` using
Lean 4.19.0 and Std. The following command selects this module and all
its imports through the existing serial proof builder.

```sh
python3 -B check_lean.py ratio
```

The axiom reports cover `ratio_capacity295`, `QuotientDigits.floor_below`
and `clock_quotient295`. The build uses the existing proof sources in
`proof295` and `review/orbit295`.
