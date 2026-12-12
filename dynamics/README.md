# Antihydra from the transition table

**The proposed odd-run formula in the brief is false already at the starting seed.** The correct acceleration subtracts 1 before removing powers of 2, then adds 1 afterward. The [Lean file](Antihydra.lean) proves the counterexample, the corrected paired runs, the exact Turing machine reduction, and both directions of its halting criterion. It leaves the sign of the balance over the infinite orbit of 8 open. A separate [finite-window theorem](fourier.md) concerns ensembles of seeds.

The transition table and the target arithmetic reduction are documented by the [Busy Beaver Challenge](https://bbchallenge.org/antihydra) and its [Antihydra wiki page](https://wiki.bbchallenge.org/wiki/Antihydra). The following derivation and code check this reduction from single-cell rules. For the undefined F0 entry we take 1RZ, counting that final transition. Any halting action has the same runtime.

## Conventions and local proof

| State | 0 | 1 |
|---|---|---|
| A | 1RB | 1RA |
| B | 0LC | 1LE |
| C | 1LD | 1LC |
| D | 1LA | 0LB |
| E | 1LF | 1RE |
| F | 1RZ | 0RA |

Both tape ends are infinite strings of zeros. Write \(P(a,b,t)\) for

\[
 1^a\;0\;1^b\;[E0]\;1^t .
\]

All parameters here are nonnegative integers. The brackets show the state and the scanned symbol. Relative descriptions ignore the absolute translation. From blank, the successive states and coordinates at times 0 through 11 are
\[
(A,0),(B,1),(C,0),(C,-1),(D,-2),(A,-3),(B,-2),
(E,-3),(E,-2),(E,-1),(E,0),(E,1).
\]
At time 11 the ones are exactly at \(-3,-2,-1,0\), giving \(P(0,4,0)\).

Use a cut between two tape cells. Write \(U\;q{>}\;V\) for state \(q\) scanning the first cell of \(V\), and \(U\;{<}q\;V\) for it scanning the last cell of \(U\). In this text both words are written from left to right. The Lean representation stores the left half in reverse order. States A and E cross any run of \(j\) ones to the right in exactly \(j\) transitions, while C crosses them to the left. Each preserves the run, by induction on \(j\).

For an arbitrary left context \(U\), with trailing blank cells on the right, the following table lists exact successive configurations. The transition count in each row is measured from the preceding row.

| Transitions | Configuration |
|---:|---|
| 0 | \(U11\;E{>}\;0\,1^t\) |
| 2 | \(U10\;A{>}\;1^{t+1}\) |
| \(t+1\) | \(U10\,1^{t+1}\;A{>}\;0\) |
| 2 | \(U10\,1^{t+2}\;{<}C\;0\) |
| \(t+2\) | \(U10\;{<}C\;1^{t+2}\) |
| 2 | \(U\;{<}B\;0\,1^{t+3}\) |

The total is \(2t+9\). There are three relevant continuations.

* If \(U\) ends in 11, B1, E1, E1 return the head to the separating 0. Thus \(P(a,b+4,t)\to P(a,b+2,t+3)\) in \(2t+12\) steps, moving the head left by two.
* For \(P(a,3,t)\), \(U=1^a01\). B1, E0 bring the machine to \(1^a\;{<}F\;110\,1^{t+3}\). If \(a=0\) it halts after one additional transition. If \(a>0\), the six transitions F1, A1, A1, A0, B1, E1 give \(1^{a-1}0111\;E{>}\;1^{t+3}\). A final E sweep produces \(P(a-1,t+6,0)\). The total successful cost is \(3t+20\), with head shift \(t+2\).
* For \(P(a,2,t)\), \(U=1^a0\). B0 gives \(1^a\;{<}C\;00\,1^{t+3}\). C sweeps the \(a\) ones to the left. C0, D0, A0, B1, E1 give \(1\;E{>}\;1^{a+2}00\,1^{t+3}\). An E sweep of \(a+2\) ones followed by E0, F1, A1, A0, B1, E1 gives \(1^{a+2}011\;E{>}\;1^{t+3}\). After \(t+3\) more steps the result is \(P(a+2,t+5,0)\). The total cost is \(3t+2a+26\) with shift \(t+2\).

In each successful rule F is used only on a 1. In the failed rule F first reads a 0 at the specified prehalting configuration. The sweeping rules have no halting transitions.

## Complete rounds

Starting at \(P(a,b,0)\) with \(b\ge2\), set \(k=\lfloor(b-2)/2\rfloor\). The first continuation applies exactly \(k\) times at \(t=0,3,\ldots,3(k-1)\), costing \(3k^2+9k\) transitions altogether. The remaining \(b\) parameter is either 2 or 3 and the remaining \(t\) is \(3k\). Adding the appropriate tail gives the following table, including the \(k=0\) boundary cases.

| Input | Output | Transitions | Head shift |
|---|---|---:|---:|
| \(b=2k+2\) | \(P(a+2,3k+5,0)\) | \(3k^2+18k+2a+26\) | \(k+2\) |
| \(b=2k+3,\ a>0\) | \(P(a-1,3k+6,0)\) | \(3k^2+18k+20\) | \(k+2\) |
| \(b=2k+3,\ a=0\) | Z | \(3k^2+15k+12\) | \(-2k-4\) |

The final head shift uses the choice 1RZ. Immediately before that action, F scans a 0 at displacement \(-2k-5\) with right word \(110\,1^{3k+3}\). Thus a failure at parameter \(k\) would leave exactly \(3k+6\) ones for this choice of halting action. These displacements follow from the cut positions in the tables, including \(-2\) per initial strip.

Put \(x=b+4\). Both successful branches give \(x'=\lfloor3x/2\rfloor\) with the same parity test as \(b\). Since \(x_0=8\) and \(x'\ge x\), there is no missing small case. Let \(B_0=0\), and update \(B\) by \(+2\) on an even \(x\), by \(-1\) on an odd \(x\). Thus \(B_n=2E(n)-O(n)\). Induction up to failure identifies the successive configurations as \(P(B_n,x_n-4,0)\), at time 11 plus all preceding round costs. A first negative credit occurs exactly on the halting branch. If all credits are nonnegative, all these nonhalting checkpoints occur, with unbounded times. Absorption of halt rules out an earlier halt. This proves both directions.

## Correct valuation compression

For any positive even \(x\ge2\), write \(r=v_2(x)\). The first \(r\) values are even and are followed by \(y=3^r(x/2^r)\), odd. For odd \(v\), the exact identity is
\[
 H(v)-1=3(v-1)/2.
\]
Consequently the next \(s=v_2(y-1)\) values are odd and are followed by the even value
\[
 z=3^s((y-1)/2^s)+1.
\]
Here \(y\ge3\), so \(s\) is defined and positive. Each assertion follows by removing exactly one factor of 2 per iteration from the corresponding centered value. During this pair of runs the balance rises by \(2r\), then falls by \(s\). All its values are nonnegative if and only if both endpoints are nonnegative. From initial credit \(a\ge0\), failure in this pair occurs exactly when \(s>a+2r\), on the \((a+2r+1)\)-st odd test. At seed 8 the first pair is \(8,12,18,27\), returning at 40 with credit 5. Using \(v_2(27+1)=2\) would predict another odd value at 40 and return at 62, whereas the actual next value is 60.

## Verification and limits

From this directory, using Lean 4.19.0 with its standard library, and Python 3.9 or later with assertions enabled, run

```sh
lean Antihydra.lean
python3 verify_reduction.py > reproduced.json
diff -u reduction_results.json reproduced.json
python3 check_horizon.py
python3 -B check_overlap.py
python3 -B check_fourier.py
python3 -B check_blocks.py
python3 -B check_scales.py
```

The Lean check here succeeded. [lean-check.txt](lean-check.txt) gives the exact axiom report. The proof uses two infinite stacks around a moving cut, so absolute displacements and final tape counts above are separately derived and tested. The kernel checks the table, startup, round times and configurations in relative coordinates, the first halt time conditional on a failing prefix, the exact reduction, and the paired-run lemma under the displayed odd-factor decompositions. It does not prove the inequality along the whole infinite orbit or the separate Subspace Theorem argument in [horizon.md](horizon.md).

[verify_reduction.py](verify_reduction.py) uses a set of absolute one-coordinates. It checked 910 complete or prehalting rounds, 4,420 individual strips and 35 final actions, and compared 50,000 run pairs with direct arithmetic. An early draft of the head displacement in the Python expectation was off by one in the even case. The \(a=0,b=2\) test caught this and the corrected formula above passed the full range.

For a separate finite prefix check, the divide-and-conquer implementation follows the [block splitting method attributed to Greg Kuperberg](https://wiki.bbchallenge.org/wiki/Antihydra#Code). For \(v=2^jq+u\) with \(0\le u<2^j\), the first \(j\) parities agree with those from \(u\), and \(H^j(v)=3^jq+H^j(u)\) by induction. Concatenating blocks adds their balances and takes the minimum of the first prefix minimum and the first total plus the second prefix minimum. These operations exactly preserve the tests. After \(2^{20}\) arithmetic steps the credit was 522,584 and the minimum including time zero was 0. This verifies a small reproducible prefix, far below the much larger simulation reported on the wiki. [reduction_results.json](reduction_results.json) contains the exact checksums and first checkpoints.


### Further results

[Superlinear factor complexity](blocks.md) concerns the single orbit
of 8 continued arithmetically regardless of balance. Its number of
distinct length-\(k\) parity strings, divided by \(k\), tends to
infinity. For each fixed \(C>1\), among the first \(N=\lceil Ck\rceil\)
bits there are at least \(\min(N-k+1,(\log_3 2-o(1))N)\) different
length-\(k\) strings. The proof bounds the number of positions covered
by repeated substrings by using the Subspace Theorem at several
absolute values. It applies to every unbounded integer orbit satisfying
\(q x_{j+1}=p x_j+a_j\) for coprime \(p>q\ge 2\) and bounded integer
errors \(a_j\), with the corresponding coefficient \(\log_p q\).
The [finite checks](blocks.log) cover interval selection and weight
identities. Neither high factor complexity nor these finite checks
give a guarantee for the sign of the balance.

[An explicit count of exceptional scales](scales.md) yields a
quantitative factor bound outside a sparse set of length bands, uniform
over many translated windows. For all sufficiently large \(n\) every
length-\(n\) window beginning within the first \(\sqrt n\) positions
of the orbit of 8 needs at least \(g(n)\log_2 n\) literal or copy
phrases, with \(g(n)\to\infty\) as specified there. A copy must
start from an earlier position in that window and may overlap.
[Exact checks](scales.log) cover prefix-weight identities and constants.

[Fourier projections](fourier.md) improve the typical-seed horizon
from [2.645](overlap.md) to 2.942 times the initial bit scale.
The proof uses two separate projections to estimate the number of
seeds sharing a later parity word. [The rational certificate](fourier.log)
checks the final numerical bounds. [Rotation tests](rotations.md)
exclude bounded-gap safety invariants allowing two arbitrary irrational
slopes and finitely many slopes of finite irrationality measure.
[The extension](arbitrary.md) treats any finite list of irrational slopes
when periodic predicates have at most exponential periods in the credit.
These proofs use a published form of the Subspace Theorem and are separate
from the machine-checked reduction. None determines safety at seed 8.

[Digit automata and rotations](digit.md) treat simultaneous digit
tests in the presence of periodic and rotation tests. The
[polynomial phase theorem](mixed.md) now permits a polynomial mixing
multiple algebraic phases, including phases of higher powers of the
counter. It bounds the upper density of visits to any safe set of
this form by \(\log(3/2)/\log 3\) and excludes bounded gaps.
Its proof is independent of the finite prefix computation.

[The universal potential obstruction](potentials.md) treats a different
class of candidate proofs, including sums of digit scores and continuous
functions of normalized digit statistics in several simultaneous bases.
It rules out a universal potential inequality even for adaptively chosen
groups of complete even and odd runs. The number of violating inputs
up to \(X\) is \(X^{1-o(1)}\) in the stated setting. The result concerns
a family of inputs, not specifically the seed 8. Run
`python3 -B check_potentials.py` for [finite checks](potentials.log).

[The zero-density theorem](clusters.md) sharpens the visiting bound
for individual algebraic rotations tested by separate polynomials,
even if the polynomial lists and residue conditions depend on the
credit. No rational independence of all the slopes is required.
When all slopes belong to a single real quadratic field, the proof
is elementary and bounds the number of visits through time N by a
constant times the square of log N for polynomially bounded credit.
