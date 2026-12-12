# Exact simulation over repeated sweeps

The C++ simulator has computed the first 2^60 transitions on at least 87 distinct entries of the [515 machine snapshot](../../sources/515.txt) from their own blank starts. A second implementation checked the compressed final tapes, using one literal interpreter per table and a separate integer interpolation argument. This is a finite-prefix result only. No halt or nonhalting result is claimed.

A compact example is line 431, `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`. From blank A after 1,152,921,504,606,846,976 transitions, the state is E, the head is at −2,572,909,140, the visited interval is [−2,919,085,923, 23], the population is 1,679,465,109 and the rule mask is 2047. Fourteen recurrence applications suffice in the width-12 execution.

From this directory, in the original checkout, run

~~~sh
mkdir -p .work
nice -n 16 ../../build-cxx strips.cpp -o .work/strips
echo '431 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- A 1152921504606846976' |
  nice -n 16 .work/strips 12 100000 sample 2 audit 2>.work/431.proof
nice -n 16 python3 -B verify.py .work/431.proof
~~~

The verifier takes only the proof transcript. It derives each macro from the transition table, checks both endpoints of each finite repetition range and compares the entire output sequence of runs.
