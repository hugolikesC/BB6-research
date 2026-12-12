# E · Antihydra at seed 8

[Original problem](https://bbchallenge.org/antihydra) · [Run the checks](verify.py)

**Line 33** of the [29 November 2026 snapshot of 515 tables](https://wiki.bbchallenge.org/wiki/Holdouts_lists) is
`1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`.
I obtain deterministic digit restrictions and certificate exclusions for
the continued arithmetic orbit of 8. **The sign of the credit at every
prefix remains unresolved.** Leave this table on the holdout list.
No bound on the latest halt of all machines or value of \(\Sigma(6)\)
is claimed.

## Directly about seed 8

Let \(x_0=8,\ x_{t+1}=\lfloor3x_t/2\rfloor,\ e_t=x_t\bmod2\).
Write \(E(N),O(N)\) for the counts of 0 and 1 among \(e_0,\ldots,e_{N-1}\),
and \(J(N)\) for the number of changes between adjacent bits.

* **Both digits and both types of adjacent behavior occur often.**
  The [digit proof, (18)–(25)](digits.md) gives
  \[
   \liminf_{N\to\infty}
   \frac{\min(E(N),O(N),J(N),N-1-J(N))}
        {\log_2 N\,\log_2\log_2 N}\ge 1/5 .
  \]
  It supplies an explicit finite bound, a spacing condition within
  dyadic intervals and versions uniform over lags and periodic
  approximations. The proof groups the nonzero errors of a signed
  recurrence into clusters. The first empty bin separates their
  3-adic valuations. The quantitative Subspace Theorem bounds the
  number of containing subspaces, and a uniquely minimal term in
  a determinant bounds the number of widely separated scales in
  each one. The finite constants are large.
* **Repeated pieces have bounded coverage.** The [copy proof,
  Theorems 1 and 2](proof.md) shows that a bounded number of backward
  copies, complemented copies or constant stretches in the first
  \(L\) bits cover at most \((1-\log_3 2+o(1))L\) target positions
  in total, even with overlap. For every fixed \(\delta>0\), uniformly
  in \(L\ge n\ge\delta L\), the number of different length-\(n\) words
  there, identifying complements, is at least
  \[
    \min\{L-n+1,(\log_3 2-o(1))L\}.
  \]
  Thus the infinite word has \(p^\pm(n)/n\to\infty\). This excludes
  descriptions with only linearly many factors even on a subsequence,
  and [all morphic representations with exponential output growth](aligned.md).
  It also bounds visited residues modulo \(2^n\) with \(u\) and
  \(1-u\) identified. The arithmetic argument charges each literal
  once by taking many shifted copies of one small 2-adic form. A
  real pivot argument controls the cost at the displaced columns.
  [The quantitative supplement](quantitative.md) bounds separated
  exceptional orders and gives a growing multiplier in (17) off a
  set of orders of logarithmic density zero. It supplies no cutoff
  after which all exceptions are gone.
* **Effective superlinear complexity.** [Theorem E](effective.md)
  gives an independent terminating search. For each \(K\) it produces
  \(H_0,n_0\) such that \(p^\pm_{H_0 n}(n)>K n\) for all \(n\ge n_0\).
  A graph with few branching vertices yields finitely many rational
  labels, including two endpoint contributions for a run of short
  cycles. Shifting exponents and counting dimensions gives incompatible
  rank requirements at the real and 2-adic places. The ratio of two
  eventual dimension polynomials would have to converge to the
  irrational number \(1-\log_3 2\). The argument uses no Subspace
  Theorem. The exhaustive search is specified mathematically.
  Only the component tests and small cases are implemented.
* **A finite exclusion with elementary arithmetic.** For every \(n\ge3\)
  at least three distinct words occur among the first five aligned
  length-\(n\) blocks. At \(n=2\) the third type first appears in block
  7. [Theorem A](aligned.md) also works for five blocks shifted to
  any time \(t\) satisfying \(x_{t+3n}\le2^{2n}\), for \(n\ge1\).
  The [Lean proof](Aligned8.lean) compares two different integer
  quotients that the hypothesized repeats force to agree modulo
  \(2^n\). Both quotients lie strictly between 0 and \(2^n\).
  A second proof constructs a degree-two polynomial for each schedule.
  [Theorem B](aligned.md) gives a terminating search for a finite
  bound at any fixed dictionary size. Only the explicit two-label
  case has been implemented.
* **Digits inside the counter.** [Theorem C](counter.md) gives a
  computable width in every integer base. For example in binary, for
  each \(t\ge1\) and \(33\le p\le 3+t\log_2(3/2)\), every three-bit
  word appears somewhere in positions \([p-25,p)\) across the rows
  \(x_t,\ldots,x_{t+\lceil t\log_2(3/2)\rceil+22}\). Position 0 is
  the low bit. This example has an exact interval certificate.
  For general words a closed-set theorem supplies the finite test.
  Avoiding a target forces the nearest integers to a scaled counter
  to follow exact multiplication by \(3/2\), which eventually violates
  divisibility. This is a statement about the digits of the states.
  It leaves open the distribution of successive parity tests.
* **A power bound for occurrence counts.** In base \(B=2^a3^d\),
  \(a,d\ge0,\ a+d>0\), any fixed word occurs at least
  \(c_{B,w} N^{\log_2 3}\) times inside the unpadded expansions of
  any \(N\) consecutive states for all sufficiently large \(N\).
  Positions in the same row count separately. For each binary
  three-bit word the [explicit bound (43)](packing.md) in the first
  \(N\) rows is \(\lfloor N/48\rfloor^{\log_2 3}/6348\) whenever
  \(\lfloor N/48\rfloor\ge 2^{24}\). The proof groups near-integer
  multiples of a real number into triangles. Eggleston's bound on
  the dimension of a residual set forces many cells outside those
  triangles. The finite test above sends these cells to word
  occurrences with bounded multiplicity.
* **A general count in other bases.** [Theorem B1](bands.md)
  works in the leading \(N\) digits of \(N\) consecutive states.
  In any base sharing a prime with 6 the occurrence count is
  \(\Omega_{B,w}(N^{1+1/(8192\lceil\log_2 B\rceil)})\).
  In every base coprime to 6 the lower bound is
  \(\Omega_{B,w}(N\exp(\sqrt{\log(5/4)\log N}))\), with natural
  logarithms. The proof sweeps through intervals of nearest
  integers row by row. Nonzero slopes force gaps, which require
  many additional intervals or many active cells.

## Excluded safety certificates

For every safe relation on \((a,x)\), no fixed-credit slice can contain
a whole 2-adic ball in its closure. [Theorem S and Lemma S1](certificates.md)
prove the first two restrictions below.

1. In an odd base, no infinite context-free language of canonical
   \(x\)-digits can belong to a fixed safe slice. A context-free
   relation on aligned digits of credit and counter has
   \(\operatorname{len}(x)=O(\operatorname{len}(a))\), so can cover
   only finitely many times from 8 with \(0\le a\le2t\). The proof
   pumps only above the credit digits and shows that any infinite
   set of integer outputs of an odd-determinant integer matrix
   recurrence has a 2-adic ball in its closure.
2. In any base a safe regular relation can cover at most
   \(O(N^{1-\delta})\) of those times in **any** \(N\)-term interval
   for some \(\delta>0\). A common forbidden high word limits leading
   prefixes. Approximation to the logarithmic rotation then counts
   possible hits. An elementary logarithmic saving also follows.
3. [Theorem R](asynchronous.md) treats **asynchronous** finite-state
   relations. The tapes can pause separately and the auxiliary
   word may name credit by any fixed function. With \(O(\log(t+2))\)
   auxiliary symbols these cannot cover the seed at checkpoints
   of bounded spacing. In binary the sum of required lengths plus
   one, each capped at \(N\), is \(\Omega(N^{\log_2 3})\) over any
   \(N\) consecutive states. A digit word missing from all paths
   silent on the auxiliary tape charges every occurrence in the
   counter to a bounded number of auxiliary symbols. The preceding
   sweep argument gives a power bound on required auxiliary lengths
   for every even base. In odd bases they grow at least linearly
   in the time, even on individual hits.
4. [Theorem F](filters.md) permits several independently paced
   graphs with a common counter base, plus other tests. These
   include arbitrary fixed-name congruences on length and value,
   a short protected leading part and open conditions on polynomial
   phases with bounded credit for that name. Without the phases,
   a binary certificate may even assign credit up to a constant
   depending on the name plus \(\alpha\log_2 x\) for any
   \(\alpha<1\). The proof extends the project's digit insertion
   method to several paths. In odd bases it uses Kneser's theorem
   to control the lengths of inserted loops. A separate lemma
   forces simultaneous digit words at every bounded future offset.

The relations need not be inductive. The context-free digit result
in item 1 requires an odd base for \(x\). Item 3 assumes that every
pair accepted by the graph is safe. Item 4 requires safety after
all filters and states the precise neighborhood assumption on
the witnesses it counts.

## Machine connection and remaining gap

[The local Lean reduction](../../dynamics/Antihydra.lean) reaches
\(P(0,4,0)\) at step 11 and uses \(x=b+4\). We count the final
transition and take F0 as 1RZ. The theorem `Antihydra.halt_iff`
identifies halting with a negative credit
\[
 D_N=2E(N)-O(N)=3E(N)-N.
\]
For an even \(x\), let \(r=v_2(x),\ y=3^r x/2^r\). The odd length
is **\(s=v_2(y-1)\)**, followed by \(1+3^s(y-1)/2^s\), since
\(H(y)-1=3(y-1)/2\) for odd \(y\). The first pair is
\(8,12,18,27\) returning at \(40\) with credit 5.
At 27 the plus sign gives 2 while the odd run has length 1.
A pair fails precisely when \(s>D_{\rm in}+2r\).

One must still show \(E(N)\ge N/3\) for **every** \(N\), or exhibit
a violating prefix. The digit bound is sublinear. High factor
complexity does not force the required frequencies. In fact
[§1 of the certificate proof](certificates.md) constructs another
integer seed matching any given surviving prefix of 8 and failing
on the next \(D_N+1\) odd tests. For example 152 matches the first
four tests and goes negative at 10. The construction leaves seed 8
itself unchanged.

## Reproduction

From `BB6-research/teams/E` use Python 3.10 or later with its
standard library and Lean 4.19.0 with Std. Run

```sh
python3 -B verify.py
```

[The runner](verify.py) executes one job at a time and compares each
JSON report exactly. Use `python3 -B verify.py --python-only` for just
the arithmetic. [The Lean driver](check_lean.sh) builds private copies
in this folder via `../../lean-serial` if executable, or directly
with `-j1` otherwise. It needs `../../dynamics/Antihydra.lean`.
Set `LEAN_BINARY` to a Lean 4.19.0 executable or put that version
of `lean` on the path. If `../../sources/515.txt` is available,
the first script checks the snapshot length and table identity.
Without that optional file it warns and skips only that lookup.

| Checked material | Files and results |
|---|---|
| Telescoping, ordinary and complemented residue tests, strict one-copy bound | [Seed8.lean](Seed8.lean) and [axioms](lean-output.txt). Only `propext`, `Classical.choice` and `Quot.sound` appear. |
| Shifted and unshifted five-block theorems for every eligible width, delay at width 2 | [Aligned8.lean](Aligned8.lean) and [axioms](lean-output.txt). |
| Direct vs paired iteration, projection, overlaps, recursive signed parsing | [check.py](check.py) and [output](test-output.json). 65,536 bits, credit 32,711, minimum 2 over positive times. First orders with all factors distinct are 31 ordinarily and 32 modulo complement in that prefix. |
| Centered parsing, rank, ties and zero suffix cases | [check_quantitative.py](check_quantitative.py) and [output](quantitative-output.json). 1,320 parsed examples. |
| Cluster bounds, signs, determinant minima, lags and periodic comparisons | [check_digits.py](check_digits.py) and [output](digits-output.json). 24,558 masks, 690 lookahead covers, 60 determinant tests. |
| All 32 two-label schedules, 384 synthetic states, actual block widths 1 through 256 | [check_aligned.py](check_aligned.py) and [output](aligned-output.json). |
| All eight closed interval certificates, 184,320 rounded steps and 10,496 actual windows | [check_counter.py](check_counter.py) and [output](counter-output.json). |
| Bad lifts, six matrix examples, pumped identities and leading-word counts | [check_certificates.py](check_certificates.py) and [output](certificate-output.json). A second seed matching 65,536 tests fails at 98,248 by the exact lift calculation. |
| Graph decomposition, periodic endpoints on cuts, joint heights, shift spaces and both rank cases | [check_effective.py](check_effective.py) and [output](effective-output.json). 1,861 words and 3,319 cuts. |
| Triangle counts and geometry including threshold ties and a clipped final piece, orbit maps and trigram witnesses | [check_packing.py](check_packing.py) and [output](packing-output.json). 260,960 strip cells, 92,388 inputs with binary witnesses and 3,864 map checks in six bases. |
| Silent paths, variable-credit refinements, predecessor carries and translated clocks | [check_asynchronous.py](check_asynchronous.py) and [output](asynchronous-output.json). All 4,096 two-state binary graphs with empty moves, 89,040 carry checks and 94,054 reset steps. |
| Interval shapes, active cells and the count of consecutive pairs in a sweep | [check_bands.py](check_bands.py) and [output](bands-output.json). 98 strips in 14 bases and five large-scale samples. |
| Congruence-preserving insertions, odd-base loop sumsets and simultaneous words | [check_filters.py](check_filters.py) and [output](filters-output.json). 672 losing insertions, 32 modular sumsets and 3,120 digit tests. |

Only the stated Lean portions are kernel-checked. The asymptotic
arguments are written proofs. The finite scripts test identities,
certificates and potential failure cases. They cannot validate an
infinite quantifier by sampling.

## Scope of the literature check on 12 December 2026

The [original problem](https://bbchallenge.org/antihydra) and
[wiki](https://wiki.bbchallenge.org/wiki/Antihydra) identify this table.
The [dated list](https://wiki.bbchallenge.org/wiki/Holdouts_lists)
is a snapshot. I checked the public PR listings against local copies
through BusyCoq #151 and DeepMind #102. The matching BusyCoq item was
[PR 1](https://github.com/ccz181078/busycoq/pull/1), with
[the reduction at the checked snapshot](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/AntiHydra.v).
The [pinned DeepMind Lean file](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_HHH0RA.lean)
also gives a halting equivalence. I did not find a decision in these
checks. This review does not establish priority.

* For the ceiling orbit starting at 7, the parities complement ours.
  [Stephan, Theorem C](https://arxiv.org/pdf/2609.19007#page=4)
  gives an alternative involving its growth constant. [The steering
  word](https://arxiv.org/abs/2607.11648) uses nearest integers to
  powers. The copy proof here needs no arithmetic assumption on the
  growth constant. It borrows the multiple-shift idea from
  [rStation Collatz paper 173, §8](https://rstation.ai/problems/collatz/papers/173/v1).
  [Normality](https://arxiv.org/abs/2510.11723) is not assumed.
* Prior work already treats
  [automatic parity streams](https://sciscape.io/p/1bae626a812680e77f538dc806067dd3f2f60df1d81a91ae404ce6f34520229f),
  [aligned digit automata](https://sciscape.io/p/b650d4b09a758821d98dec97b93a493556ed451a48101d5eab588b3b1263adc6)
  and [context-free raw tape languages](https://sciscape.io/p/90992439fe136a418bde3ace170e684efc569ca51b625aff76f6bcada126ed75).
  The present arguments concern arbitrary backward-copy schedules,
  visit counts and context-free **positional** encodings in odd bases.
  I used these reports to check overlap. None is a premise here.
* The exact external theorem statements used are linked where applied
  in the proofs. No seed ensemble, statistical horizon estimate or
  unproved effective Subspace Theorem is used.
