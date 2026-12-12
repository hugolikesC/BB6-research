# 112 checked six-state prefixes

Run `python3 -B review/prefixes/verify.py` from the extracted directory using Python 3.10 or newer with assertions enabled. No network access, compiler, third-party library or search program is used. Each case starts from the blank tape in A. The verifier uses the literal table on the corresponding row of sources/515.txt.

Twenty-four histories use ordered joins of primitive steps. Eighty-eight histories use interpolation across repeated sweeps. All rows reach precisely 1,152,921,504,606,846,976 ordinary transitions without entering the halt state. A separate paired-carry replay checks every marked position for lines 67 and 237 at the same clock and extends the two histories through 2^96 transitions from blank. The certificates say nothing about behavior after the respective clocks.

For the mathematical argument and search code see the public repository at [BB6-research](https://github.com/hugolikesC/BB6-research/tree/main/review/prefixes). The separate optional flags in the sweep driver are intended for the full repository.
