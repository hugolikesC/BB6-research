# Six-state Busy Beaver investigation

**Integrated research checkpoint · 12 December 2026**  
[Project overview](README.md) · [Machine ledger](frontier/ledger.csv) · [All graph groups](frontier/graphs.csv) · [295 proof archive](certificates/BB6-295-proof.zip) · [400 proof archive](certificates/BB6-400-proof.zip) · [Summaries](summaries/README.md)

## 1. Result

**Machines 125, 135 and 295 halt. Machine 400 never halts.** All four are from the November 515-machine snapshot. For 400 a [separate clean verification](review/clean400.log) checked both the recurrence and the final theorem on an integer-indexed tape. Our [joint proof](review/family/README.md) gives the transition tables, the initial tape words, two independently calculated terminal events and the sizes of the final scores. The machines have different blank starts on the same transition graph. An equivalent version of 295 also halts with one fewer 1 on its tape. **Lean 4.19 has accepted the complete blank-tape theorem for 295**, including its long arithmetic computation. See [Solved295.lean](proof295/Solved295.lean) and the [kernel output](review/Solved295.log). Lean has also verified the [complete first-halt proof for 125](proof125/Solved125.lean), as shown in the [kernel log](review/Solved125.log). For 135 the [computer-assisted halting proof](proof295/variants/phase135/ANALYSIS.md) combines a paper argument, Lean-checked local rules and a 408-million-bit calculation. The terminal window has a separate check. A second, independent calculation of the large phase is pending.

**Neither $S(6)$ nor $\Sigma(6)$ has been determined.** We found no evidence that any of these halting cases improves the record. The exact time and score of the known record holder have been independently reconstructed and checked in Lean. We have no useful finite proven upper bound for the entire six-state class. Antihydra is also still open.

The [public snapshot](https://wiki.bbchallenge.org/wiki/Holdouts_lists) dates from 29 November. The [DeepMind source](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH.lean) already supplies a reduction for 295. A [second file](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH.lean) covers 125. [BusyCoq TM226](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/Eqv_v3.v#L4651-L4667) already supplies the equivalence. We found no direct verdict for these identifiers in the examined sources. That search cannot establish publication priority or rule out a result in a discussion or under another identifier.

## 2. Exact value or bounds

Use $B(0)=1$, $B(h+1)=2^{B(h)}$, $D(0)=1$, $D(h+1)=10^{D(h)}$. For the [June 2025 mxdys machine](https://wiki.bbchallenge.org/wiki/BB(6)) let $T$ be its time and $N$ its score. Then
$$
S(6)\ge T,\qquad \Sigma(6)\ge N,\qquad
D(D(D(8)))<B(H)<N<T<B(H+1).
$$
Here $H=12+n_1+n_2$ with the phase counters below. A further checked inequality is $B(B(B(10)))<B(H)$ and $B(H+1)\le B(B(B(11)))$. The two upper comparisons describe only this witness. The record table is
~~~text
1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE
~~~

Define $g(b)=2^b-1$ and $K(b)=6g(b)^2+54g(b)-12b$. Start with
$(\ell,n,p,s,t)=(3,7,3,6,27965)$. Run phases 0, 1 and 2. Let $n_i$ denote $n$ at the start of phase $i$. In each phase initialize $h_0=3s+2$, $b_0=g(s)$ and iterate
$$
h_{j+1}=h_j+3b_j+5,\qquad b_{j+1}=g(b_j)\quad (0\le j<n).
$$
Add $\sum_{j<n}(75+4h_j+3b_j+K(b_j))-12p$ to $t$ and put $a=\lfloor h_n/3\rfloor$, $b=b_n$. In the first two phases add $12\ell+12a+3b+97+K(b)$ to $t$ and simultaneously replace
$$
(\ell,n,p,s)\leftarrow(\ell+a+2,(2^{\ell+2}-1)2^a-1,\ell+a+1,b).
$$
In the last phase take $T=t+12\ell+12a+60$ and $N=\ell+a+3b+16$. This finite expression includes the transition into Z. See the [derivation](champion/PROOF.md) and the [kernel build](review/champion-full.log).

## 3. Original contributions in this investigation

* Team D found a closed arithmetic invariant for [the shift-overflow counter on line 400](teams/D/Classification400.md). The independent tape encoding verifies the exact table and quantifies over all step counts.
* Team G found the decisive halt by splitting a Fibonacci queue into its production and consumption, certifying exactly which long stretches can be skipped. [The first proof](teams/G/RESULT.md) and [the separate arithmetic review](review/orbit295/README.md) use distinct anchors, logarithm enclosures, uniform separation arguments and synchronization checks.
* After identifying the common unpointed graph we adapted the method to 125. An [alternate certificate](proof295/variants/PROOF.md) and a [joint verifier](review/family/replay.py) use different exact prefixes. They agree after a one-entry change of origin. The halt occurs at the 24th special multiplier-7 output for 125 and the tenth for 295.
* We obtained a local comparison of the two machines' times and final tapes. We reconstructed the known champion with exact time weights, tight tower brackets and [low binary residues](champion/ChampionBits.lean). These are results about the exhibited machines.
* An [exact repeated-sweep simulator](teams/I/strips.cpp) reached $2^{60}$ steps on 88 distinct rows, with [a second implementation checking the complete compressed tapes](review/strips/README.md). An [ordinary interpreter comparison](review/strips/literal.txt) covers shorter runs. These are finite lower bounds on the time to a possible halt.
* We derived a [timed sweep and counter reduction](experiment/e1/README.md) for three starts. The saved run certifies a finite prefix longer than $10^{115}$ steps for each.
* We obtained obstructions to common proof strategies on two related two-counter machines. For Antihydra we obtained an ensemble bound using the Subspace Theorem, with a [separate review](teams/A/RESULT.md) and proposed extension. The distinction between many seeds and seed 8 is essential.

These descriptions identify work done here relative to the cited inputs. They do not assert that no one else has obtained the same mathematical results.

## 4. Theorems and proofs

### The machine on line 400 never halts

The only possible stop is E reading zero. The [word proof](teams/D/Classification400.md) assigns an integer $A(W)$ to a suffix $W$ built from digits, separators and a terminal word. A regular carry increases $A$ by exactly one. At a separator of order $k$ it invokes $2^k$ carries farther along the tape. Taking the integer part after division by $2^k$ cancels that amplification. Shifted digits require a separate marked-word valuation.

At an ordinary checkpoint with $h\ge1$, put $b=2^{h-1}$. The invariant includes $b-1\le A(W)<3b$, plus a restriction on leading digits of zero-valued words. The [local rules](teams/D/Safe400.lean) establish the initial checkpoint and the finite transformations. The [recurrence](teams/D/Potential400.lean) proves that the full invariant is restored by a positive finite number of raw transitions. Thus for every proposed halting time there is a later live checkpoint. A halt is absorbing, giving a contradiction. The [integer-tape proof](teams/D/Audit400.lean) verifies each of the twelve actions and the initial head at zero. The [source package](certificates/BB6-400-proof.zip) can be extracted and checked with Python and Lean 4.19.

### The machine on line 295 halts

The exact proof consists of the following linked parts. The machine model is a blank, two-sided binary tape with a final counted move. We complete the unspecified halt by 1RZ on 295. On 125 we choose 1LZ so it reflects to 1RZ.

1. [Physical tape to queue](proof295/RAW.md) and [explicit rules](teams/G/BRIDGE.md). At step 53,561 the level is 1, the register is 4 and the queue, oldest first, is $[4,4,12,26]$. [Queue295.lean](proof295/reader/Queue295.lean) is the exact arithmetic specification. Its up, take, pair, small, mid and large rows have finite raw realizations. The gate at level $n$ with register 1 and oldest value $v\ge2(F_{n+5}-2)$ first reaches C reading 1 with 1 immediately to the right. The machine then takes C1 and F1. No path to a later live state can cross a halt.
2. [The reader](proof295/reader/Read295.lean) consumes entries in order. A fixed writer prefix suffices because later appends cannot change earlier values. Let $J_n=F_{n+5}-n$. After consuming an original value $v$ with $t$ prior increments at level $n$, take the first $m>n$ with $J_m>J_n+v+t$. The new delay is zero for an even difference, otherwise one plus the indicator of $m\equiv2\bmod3$. The next consumption level, conditional on surviving its tests, is $m$ plus that delay. The proof uses $J_i-J_{i-1}=F_{i+3}-1$ and the register's increments of two.
3. [The numerical proof](teams/G/RESULT.md) accounts for every event up to the decisive one. The producer needs only 561 old entries. A long homogeneous section has multipliers 3 and 1 alternately, with known parity. Each new sum is a power of two times the previous sum plus a bounded correction. Scaling by the cumulative power of two turns the errors into a geometric sum. An integer separation calculation proves that these errors change no threshold decisions, including all five excluded boundary cases. Two finite arguments justify all skips, one for repeated residue cycles and one for synchronization on a bounded interval.
4. [Independent verification](review/orbit295/README.md) uses a 3,072-output anchor instead of 2,048, interval squaring instead of a log series, one rational approximant instead of floor sums, and a 20-pair synchronization test instead of 32. Both runs locate the same 251-digit [zero-based emission index and reader level](review/orbit295/audit.json). The tenth multiplier-7 output, generated at level 1199, meets the gate with delay one. These large indices count queue events or levels. Neither is the number of transitions.
5. [Local equivalence](review/twin295/Twin.lean). The two programs agree except at C1 and F0. When C reads 1 followed by 0, the first machine writes two ones then A erases both. The second writes two zeros directly. They rejoin in A after four and two transitions, respectively. When C reads 1 followed by 1 they both halt two moves later. The second leaves one fewer 1. Since F has no other predecessor, this covers every difference. If the shorter run takes $m$ steps, the first takes $m+2k$, where $k$ is the number of the four-step blocks, and $2k+2\le m$.

The [full score theorem](proof295/score/Result295.lean) sharpens the lower bound to $2^{2^{10^{250}}}<\sigma_{295}\le T_{295}$ and certifies both the second binary and second decimal lengths of the final population. For example, if $d$ is the number of decimal digits of the final population, the number of digits of $d$ is the 251-digit integer in [the arithmetic receipt](proof295/score/scales.json). This stronger result was checked in the shared Lean build. It postdates the portable proof package.

The [large-score theorem](proof295/Large295.lean) also certifies $644\cdot 2^{10^{250}}\le\sigma_{295}\le T_{295}$. Each row increases the sum within a two-row window by at least the amount in the [growth lemma](proof295/score/Growth295.lean). Each step can add at most one mark. The [two first halts](review/twin295/Final.lean) and the [large-score theorem](review/Large295.log) are unconditional. The [source-only archive](certificates/BB6-295-proof.zip) contains the proof, verifier, two numerical checks, literal input list and [instructions](review/readme295.md). Its [SHA-256 file](certificates/BB6-295-proof.zip.sha256) allows an independent check of the download.

### A second halting machine and two exact score identities

Reflect line 125 and relabel ABCDEF as CDEABF. The transition graph becomes that of 295. The transformed machine begins in C. At step 52,581 it is at level 1 with register 8 and queue $[4,12,26]$. An up row yields level 2 with register 6 and appends 49. An independent [literal simulation to time 182,882](proof295/variants/prepare.py) gives precisely this four-entry word. The next read starts at level 4 with delay 1. The [joint proof](review/family/README.md) certifies the exact comparisons and every omitted window. The critical output is produced at level 18,614. Its eventual reader level has 3,891 digits. This is a queue level, a different quantity from the raw transition count.

Let $F_0=0,F_1=1$, $B_i=F_{i+3}-2$, and $\tau_0=3,\tau_1=7,\tau_{i+2}=B_{i+2}+4+\tau_i$. At the final gate write $n$ for the level, $q$ for the live sum and $L$ for the live queue length. Counting the terminal words gives
$$
\sigma=16q-4B_n+L+17+\tau_n .
$$
The [derivation and finite expression](review/twin295/magnitude.md) and the [two-start extension](review/family/README.md) give exact binary lengths of the binary lengths. For $\lambda(k)=1+\lfloor\log_2 k\rfloor$ and the exponents $e$ measured in the two linked JSON files, these are $e_{125}+30714$ and $e_{295}+4605$. Both scores are below the champion's. Indeed both $e$ have fewer than 4,000 decimal digits, so the scores are below $2^{2^{10^{4001}}}$.

### Two exact clocks on the physical tape

Let $n$ be the terminal reader level and use $F_0=0,F_1=1$. Write $Q_{295}$ for the queue after 53,561 moves and $Q_{125}$ for the four-entry queue after 182,882 moves. The [charge recursion](teams/G/gtime/Bill.lean) adds the transition cost of each successful queue row and includes the final halting branch. The ledger gives a finite upper bound on the number of rows, yielding
$$
T_{295}=53561+\operatorname{elapsed}(F_{n_{295}+4},Q_{295}),\qquad
T_{125}=182882+\operatorname{elapsed}(F_{n_{125}+4},Q_{125}).
$$
Here the two $n$ values are different. Each is determined by its own checked reader. The [295 theorem](teams/G/gtime/Exact.lean) and [125 theorem](proof125/score/Clock125.lean) identify the first halt and [the joint 295 theorem](proof295/score/Clock295.lean) attaches the final population to the same event. These are finite symbolic expressions. Evaluating the recursions literally at full scale is infeasible. See [the clock derivation](teams/G/CLOCK.md) for the matrix acceleration and the generated Lean modules. Fresh source-only rebuilds of the extended results are being checked separately from the first-halt archives.

The [residue calculation](proof125/score/CLOCK8.md) gives $T_{125}\equiv3\pmod8$ and $T_{295}\equiv6\pmod8$, including the last move. It tracks the first moment of the live queue modulo two and composes updates in order. The [rerun](review/jump/residues.txt) and [ordered-product tests](proof125/score/test_clock8.py) use exact integers. The residue values are separate from the Lean clock expressions. A [verified reader shortcut](review/jump/README.md) preserves the complete cursor on accepted jumps and matched all 1,226 recorded endpoints in the two packages.

A [second-order calculation](review/ratio/README.md) gives $6T<25N^2$ for both starts. The first $\lfloor Q/100\rfloor$ fractional binary places of $6T/N$ equal those of $149/196$ and those of $3T/N$ equal those of $149/392$. Each start has its own [scale $Q$](proof295/variants/COMMON_RATIO.md). The calculation uses the final run of pairs to control a signed correction to the leading quadratic clock. The argument is on paper. A [Lean result](teams/G/RATIO.md) separately bounds the magnitude of the error for line 295.

### A third halting start on line 135

The [third start](proof295/variants/Link.lean) runs for more than $2^{2^{2^{1048576}}}$ transitions. The [longer prefix proof](proof295/variants/phase135/SUPER.md) excludes all dangerous equality strips on a finite range using integer bounds for two logarithmic distances. Its [certificate](proof295/variants/phase135/super_prefix.json) builds on the earlier $2^{2^{10^{251}}}$ bound. The [proof](proof295/variants/phase135/LARGE.md) checks the 12 early multiplier-seven events and bounds the number of marks already present at a specified queue checkpoint. The [integer replay](proof295/variants/phase135/large_prefix.py) uses no information from the later high-precision test. The halting proof uses an additional argument. At the gate generated at level 588,414,686, either the run has halted earlier or every possible incoming value considered below leads to a halt. This proves eventual halting without specifying the earliest gate.

1. The special [word rules](proof295/variants/Exceptional135.lean) handle near equalities by allowing two original entries to be processed together. They restore the parity calculation at a group boundary, or give a genuine earlier halt. The [proof](proof295/variants/phase135/ANALYSIS.md) treats the merged crossings and bounds the displacement even in these cases.
2. A long sequence of even-parity pairs reduces the uncertainty in the reader level. The final two runs contain more than $0.123F$ pairs for $F=F_{588414690}$. The growth estimate for earlier adverse runs is smaller than the guaranteed contraction because $1.68\cdot0.091/4<0.32\cdot0.123$. This confines the incoming displacement to the interval $[0,64]$.
3. The exact exponent has 408,502,139 bits. Two scaled arithmetic-geometric means, each taking 54 iterations, bound the logarithm at 408,502,400-bit working precision. The [full transcript](proof295/variants/phase135/evaluation.log) reports the phase in units of $2^{-128}$ as 0x2dc1ebf412c4d52eecb891b4b248a6444. The [window replay](proof295/variants/phase135/phase_report.py) checks 64 admissible representatives through 643 items. All converge to delay one with signed gate margin below $-0.715201$.
4. A [second implementation](review/orbit135/README.md) allowed 95 incoming possibilities. Its [result](review/orbit135/actual.log) gives the same delay and a strictly negative margin. These two replays use the same high-precision phase input. The proof is separate from the complete Lean checks for 125, 295 and 400.

### Antihydra and other proofs

The [literal reduction](dynamics/README.md) establishes halt iff $D(j)<0$ for some $j$, with $x_0=8$, $x_{i+1}=\lfloor3x_i/2\rfloor$ and $D(j)=2E(j)-O(j)$. The initial path reads $8,12,18,27,40$. An initially proposed odd-run expression predicts two odds at 27, whereas the next value is already even. For odd $y>1$, $f(y)-1=3(y-1)/2$, so $s=v_2(y-1)$ and $z=3^s(y-1)/2^s+1$. The even run of length $r=v_2(x)$ yields $y=3^rx/2^r$. The balance changes by $2r-s$. The odd part at the end of each division proves maximality. See [Lean](dynamics/Antihydra.lean) for the startup and all residue cases.

The [single-orbit argument](dynamics/blocks.md) applies to the arithmetic sequence starting at 8, continued regardless of the machine's balance. Let $P(k)$ count different strings of $k$ consecutive parities. Then $P(k)/k$ tends to infinity. In fact, for any fixed $A>0$ and all sufficiently large $k$, more than $Ak$ such strings occur within the first $\lceil 4(A+1)k\rceil$ symbols. The proof uses the Subspace Theorem to limit how much of a prefix can be copied from earlier positions. A [quantitative extension](dynamics/scales.md) counts exceptional scales and gives bounds for shifted starts. These are mathematical arguments subject to review. The [Lean file](dynamics/Antihydra.lean) verifies the machine reduction separately. A high pattern count by itself supplies no lower bound on $D(j)$ at every step.

For $m=\lfloor\log_2 X\rfloor$, the [window proof](dynamics/horizon.md) bounds the number of seeds in $[1,X]$ having negative balance at any $m<j\le2.34m$ by $O(X^{1-10^{-7}})$. It explicitly depends on an external Subspace Theorem. [Team A's extension](teams/A/window.md) reaches $2.58m$ and is recorded for further review. A [further counting argument](dynamics/fourier.md) reaches $2.942m$ with a separate [rational check](dynamics/check_fourier.py). None of these estimates controls the individual seed forever.

For lines 446 and 468, the [reduction and obstruction](deciders/ternary/obstruction.md) and [polynomial phase argument](cones/phase.md) describe why safe semilinear sets and a larger class of tests cannot cover infinite paths at bounded gaps. This limits a method, leaving the fate of each start unresolved. Full proofs are in the linked appendices.

## 5. Machine classification

| Table | Result here | Evidence |
|---|---|---|
| 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD1LZ | Halts, snapshot line 125 | [Lean proof](proof125/Solved125.lean) and [source archive](certificates/BB6-125-proof.zip) |
| 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC1LZ | Halts, snapshot line 135 | [Computer-assisted proof](proof295/variants/phase135/ANALYSIS.md) |
| 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA1RZ | Halts, snapshot line 295 | [Lean first halt](proof295/Solved295.lean) |
| 1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA1RZ | Halts, equivalent table | [Lean comparison](review/twin295/Final.lean) |
| 1RB0LC_1RC0RA_1LD1LA_1RE1LD_1RZ1RF_0RD1RA | Never halts, snapshot line 400 | [Integer-tape proof](teams/D/Audit400.lean) |
| 1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE | Known halter, exact $T,N$ reconstructed | [Exact theorem](champion/Champion.lean) |

The four numbered contributions concern four distinct snapshot rows. The equivalent table for 295 is counted only once. Changing the write or direction of the last stop does not change halting or time.

## 6. Computational artifacts

The [speedup index](speedups/README.md) links all implemented acceleration methods and includes a combined replay for the simulators and terminal arithmetic checks.

The [reference simulator and ledger](frontier/README.md) record 10 million direct transitions on each of 515 rows. All were still running. Cross-referencing exact IDs gives 34 public outcome claims through [BusyCoq request 155](https://github.com/ccz181078/busycoq/pull/155) and leaves 481 without an indexed direct claim, including 125, 135, 295 and 400 before this work. The ledger preserves those external statuses and adds a separate local verdict. Of the 481 rows, 477 have neither kind of verdict in this ledger. External claims are not accepted by name alone.

For grouping only, [a second index](frontier/graphs.csv) forgets the start state. The [algorithm](frontier/graphs.py) assigns canonical states by traversing successors in bit order, tries each possible start and both orientations, and retains entire six-state traversals. Every input has at least one. The lexicographically first encoding is invariant under relabelling and reflection. Conversely equality of encodings gives a bijection, checked on all 12 actions for every row. We get 334 graphs with multiplicities 223 singles, 57 pairs, 40 triples, 12 quadruples and 2 quintuples. The resulting start state is retained as an explicit column. Each distinct start requires its own verdict.

### Reusing local tape computations

We implemented two [interval simulators](tiles/README.md). The bounded version uses exact cached results for subwords of 8, 16, 32 and 64 cells. It executed 637,796 transitions literally while accounting for 5,150,000,000 transitions across all 515 starts. This count excludes the work of 114,929,861 calls to evaluate intervals at the 64-cell setting. At each of the four widths a [separate comparison](tiles/verification.txt) checked every cell in the final visited ranges, totaling 2,315,080 positions per width. A second implementation interns recursively paired words and can skip larger repeating regions. It reached its default memory or work limit on 190 of the 515 starts. All these experiments concern finite prefixes.

[The long-prefix verifier](review/prefixes/README.md) checks 112 different tables at $2^{60}$ transitions. Of those, 88 admit [repeated sweeps](review/strips/README.md) and a further 24 have [short programs](review/prefixes/paths.tsv) consisting of 372,441 ordered joins of literal instructions in total. A [second calculation](teams/S/infer/README.md) agrees on every marked position for lines 67 and 237 and reaches $2^{96}$ transitions for both. The [standalone archive](certificates/BB6-112-prefixes.zip) replays all three methods. These finite trajectories leave the eventual outcomes open.

### Whole-sweep simulation on lines 136, 472 and 481

[The transition proof](bell136/README.md) gives 12 exhaustive raw rules and nine derived word rules. The [C++ accelerator](bell136/fast.cpp) transfers entire sequences of unequal blocks and charges their exact time by length and sum. On a complete round trip it can remove $3m$ unit tokens in one action of cost $m(12S+19)+12m(m-1)$. The [Lean batch proof](bell136/Round136.lean) verifies the clock for every positive label list, every batch length and arbitrary unobserved tape tails. Three direct comparisons at 20,000 turns matched all tape cells and the head, state and transition count. A million turns per machine then yielded finite runs of 483,458,779,369 steps on 136, 479,994,402,890 on 472 and 484,028,151,245 on 481. All three remain unclassified.

### Enumeration and reproduction

The [weighted enumeration](coverage/README.md) covers all $25^{12}$ runtime tables and $28^{12}$ literal tables through depth 12. Combined with graph reachability, the verified five-state result and the one-stop reduction it leaves 1,075,243,006,656 labelled-up-to-symmetry candidates for a possible improvement. This early filter has no proven correspondence to the public list of 515.

Run these checks from this folder. Use Python 3.9 or later with assertions enabled, C++17 and Lean 4.19.0 with Std. Detailed rerun commands are in the linked appendices.

~~~sh
mkdir -p .tools
./build-cxx frontier/run.cpp -o .tools/run
python3 frontier/check.py
python3 frontier/graphs.py
python3 bell136/basis.py
./build-cxx bell136/fast.cpp -o .tools/fast136
./build-cxx bell136/literal.cpp -o .tools/literal136
python3 bell136/validate.py
python3 bell136/benchmark.py
(cd proof295/variants/phase135 && python3 -B large_prefix.py)
python3 coverage/audit.py
python3 teams/G/verify.py
python3 review/orbit295/independent295.py
python3 proof295/variants/verify125.py
(cd review/family && python3 replay.py 125 > replay125.json && diff -u 125.json replay125.json)
(cd review/family && python3 replay.py 295 > replay295.json && diff -u 295.json replay295.json)
python3 review/family/crosscheck.py
python3 review/champion_audit.py
python3 review/line400/package.py
python3 review/test_archive.py 295
python3 review/test_archive.py 125
(cd proof295/variants/phase135 && python3 -B phase_report.py evaluation.log)
~~~

## 7. Formal verification

A [fresh Lean build](review/champion-total.log) verified all 15 modules, including exactResult, towerBounds, bitResidues, the alternative starts and absolutePosition. The exponent-size warnings on bitResidues are expected. The proof manipulates the symbolic power rather than expanding its digits. The printed dependencies are Lean's standard propositional extensionality, classical choice and quotient soundness.

For line 295 the full [first-halt proof](proof295/Solved295.lean) takes no mathematical premises. The model, startup and conditional path were rebuilt in a [fresh 22-module run](review/rebuild295.log). The [writer](teams/G/writer/Certificate.lean) verifies 3,421 compressed producer rows. The [warm reader](proof295/warm/Reader295.lean) verifies the first 3,076 entries. The [comparison theorem](review/orbit295/Compare295.lean) and [196 linked replay sections](proof295/jumps/Full295.lean) verify the rest. The integrated theorem and the arithmetic witness have only the three standard dependencies in the [axiom log](review/Solved295.log). The [clean archive replay](review/clean295.log) passed all 96 modules including the numerical calculation and the additional score and equivalence conclusions.

For 400, the [rebuild](review/clean400.log) matched the table against the frozen list, extracted and compiled its three Lean sources in a clean directory, and checked the reported dependencies of both nonhalting theorems.

For 125 and 135 the [separate startup proof](proof295/variants/Link.lean) transfers the two reflected histories to their literal blank starts. For 125 all 43 packed modules and the 28 old-input batches passed, as did the final join. For 135 the ordinary six-row reader is insufficient on its own. The proof above includes exceptional branches and uses a separate mathematical argument.

## 8. Adversarial review

* Synthetic marker cases caught a surplus token in the original 136-family code. The corrected branch requires a further token and leaves it unchanged. It was unused in all three reported million-turn runs. [Regression details](bell136/README.md) include a separate set of artificial tapes.
* The proposed Antihydra sign failed at the first odd block. The corrected sign is proved in Lean.
* Synchronizing only a level and a logarithmic coordinate can leave the final delay ambiguous. Team G now reserves another explicit pair. The second method directly checks the delay. I reran both versions and compared their final integers.
* The [direct two-table simulator](review/twin295/direct.cpp) checked 115 cases including the actual blank startup and synthetic tests near the branch boundaries. It compared entire tapes after 3,086,124,634 transitions in the first table and 2,962,566,588 in the second **across those tests**. [Results](review/twin295/samples.csv) include eight synthetic halts. A 500-million-step test cap was insufficient for two large synthetic examples. A rerun with a three-billion per-test cap completed.
* The two 125 calculations begin one output apart and use 18,000 and 20,481 exact outputs, respectively. [The cross-check](review/family/crosscheck.py) reconciles their indices, scales and the 3,891-digit level.
* [Team H](teams/H/RESULT.md) checked champion and Antihydra semantics against an integer-indexed tape. [Team A](teams/A/RESULT.md) reviewed the counting and obstruction arguments. Further team findings remain separate until reviewed.

## 9. Remaining obstructions

A proof of maximality must show that every relevant completed table halts no later than $T$ or runs forever. The independent enumeration does not yet certify the intervening public reductions. For each remaining halter we need a time comparison and, separately, a score comparison. No global inequality controls the Antihydra seed. For the two-counter starts the target is $y-x\in\{0,1\}$. For the sweep machines the target is a scanner-aligned 00001. Simulating them longer cannot on its own exclude those events forever.

## 10. Continuation checkpoint

Start with the [project overview](README.md), [snapshot evidence](sources/evidence.json), [two arithmetic replays](review/orbit295/README.md) and [queue interface](proof295/reader/Queue295.lean). Current formal checks include fresh builds from the portable 295 and 125 archives. The next mathematical tasks are to audit the [proposed raw cost formula](teams/G/COST.md), extend it to 125 and verify the independent high-precision phase on 135. A bound for 135 must allow for a possible earlier halt. Additional active work is listed in the project overview.

This checkpoint is a research result with explicit dependencies. It makes no claim of resolving the sixth Busy Beaver maximum.
