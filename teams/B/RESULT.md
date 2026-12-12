# B · Two-counter cryptids

[Shared machine reduction](../../deciders/ternary/obstruction.md) · [Run checks](#reproduction) · [Digit invariant obstruction](automatic.md)

## Result

**Neither machine is classified.** Let $D_d(t)$ be the greatest number of consecutive integer inverse steps from $(t,t+d)$ with the machine guards removed, $d=0$ or $1$. The Lean kernel verified from **both raw blank-tape machines** that a halt requires $D_d(t)\ge180$ and $D_d(t)>4.15\log_3 t$ for some $t\ge2$. See [Orbit.lean](Orbit.lean) and [Depth.lean](Depth.lean). I found no such exception on either diagonal through $3^{28}-1$. Proving this upper bound beyond the checked range is an open, sufficient route to both nonhalting proofs.

The longer [exact computation](#exact-forward-computations) raises the requirement to $D_d(t)>4.15\log_3 t+13{,}264{,}131$ with $t>10^{6{,}190{,}027}$. The final $\lceil20k/83\rceil$ letters of a putative $k$-step hit and the diagonal already determine its entire terminal integer and the pair at the beginning of that suffix.

**A separate method obstruction.** I give a [written proof](automatic.md) that no nonempty inductive safe set is recognizable by a finite automaton on synchronized digits in [any fixed integer base](automatic-bases.md). This excludes such checkpoint invariants for both machines, even with the binary control flag. This analysis has runnable finite tests and is outside the Lean proof.

Additional results restrict future attacks. The [rational inverse test](inverse.md) decides arbitrary-depth compatibility with any fixed eventually periodic ternary pattern. The [determinant and window bounds](patterns.md) rule out every $17/5$-power prefix of either trajectory and force logarithmically long holes in covers by safe polynomial and congruence tests. They do not exclude every imaginable invariant.

## Targets and dependencies

| One-based line in [the 515-file](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt) | Table | Initial pair | Verdict |
|---|---|---|---|
| 446 | `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | $(1,9)$ | Open here |
| 468 | `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | $(4,2)$ | Open here |

Use [the shared machine proof](../../deciders/ternary/obstruction.md) and its Lean equivalences `Ternary.Line446.line446` and `Ternary.Line468.line468`. A strict move updates
$$
 A(m,n)=(m-n,3n)\quad(m>n),\qquad
 B(m,n)=(3m+1,n-m)\quad(n>m+1).
$$
Stop at $(t,t+d)$ for $d=0,1$. Positive machine checkpoints have $m\ge1,n\ge2$. The index $k$ of a first hit counts strict arithmetic updates. The shared raw semantics include the last transition to the absorbing halt. The results below do not count these updates as raw time and give no new value for $S(6)$ or $\Sigma(6)$.

The line numbers and IDs come from mxdys's [29 November 2026 list](https://wiki.bbchallenge.org/wiki/Holdouts_lists). I checked the two IDs against the pinned [BusyCoq source tree](https://github.com/ccz181078/busycoq/tree/b1156eacb98f0459a08bc48fb7f4505cd5a46afb) and [the BusyCoq pull requests](https://github.com/ccz181078/busycoq/pulls) through #151, using a saved listing and a live check of the most recent 100. I found no matching decision in the examined source or PR titles and bodies. A string search cannot exclude an equivalent table under a different name. [DeepMind PR 16](https://github.com/google-deepmind/cryptids/pull/16) already includes both accelerations. At the pinned revision I checked the [446](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RC_1LC1LC_1RE0LD_1LB1RF_HHH1RA_0RD1RD.lean) and [468](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RB_1LC0RE_HHH1LD_0RA1LB_1RA1LF_0LE1LE.lean) theorem statements. Those external reductions were not rebuilt here. I claim no priority for the reductions or publication priority for the additional arguments.

## The terminal test and proof

Set $H=33\max(m,n)+43\min(m,n)+109$. The two seed heights are 449 and 327. Since the larger coefficient multiplies the smaller counter, $H$ is the minimum of two linear expressions plus the constant. On branch $A$, $H'\le43m+56n+109$, using $33(3n)+43(m-n)+109$. On branch $B$, $H'\le56m+43n+142$. Both yield $33H'\le43H$. Thus
$$
 33^k\,76t\le43^k\,449.
$$
For $k=180$ the fourth power of the right side is strictly below $3^k(33^k76)^4$ by integer comparison. It remains so thereafter because $43^4<3\cdot33^4$. The Lean kernel checks a short prefix to rule out $k<180$. For the stronger exponent use the actual height at step 64 in place of the original seed bound. Both satisfy $H_{64}^{83}<76^{83}3^{20\cdot64}$. Since $43^{83}<33^{83}3^{20}$, we get $t^{83}<3^{20k}$. No long computation is needed for this theorem.

For each of the last $j$ letters, read backward, the inverse requires one new ternary digit of $t$. The affine forms and induction are in [inverse.md, §1](inverse.md). Therefore each suffix gives one residue modulo $3^j$. Two legal paths using that same suffix and diagonal have terminal parameters congruent modulo $3^j$. If $83j\ge20k$, then $t<3^j$. The suffix must yield this exact value, with zero trits in all further lifts. Invertibility also determines the earlier pair. Residue compatibility alone does not ensure a valid predecessor. The number of $B$ moves must also be $2-d\bmod3$ on line 446 and $1-d\bmod3$ on line 468, since each $B$ increments $m-n$ modulo 3 and $A$ preserves it.

Let $D_d(t)$ be the maximum number of inverse steps from $(t,t+d)$ allowed by integrality alone, including paths through $m=0$ or $n=1$. It is finite for $t>0$ by sum descent. A hypothetical halt requires
$$
 3^{20D_d(t)}\ge 3^{20k}> t^{83} .
$$
The [finite inverse search](inverse.md) exhausts both diagonal parameters on $2\le t<22,876,792,454,961$. It reduces each interval to one residue per inverse word and considers all branches on what remains. All values satisfy the stronger $3^{D_d(t)}<t^4$. This is finite evidence for a sufficient statement. A smaller universal constant than $27/7$ in front of $\log_3 t$ fails already at $D_0(2187)=27$.

## Infinite families of excluded terminal values

[Digits.lean](Digits.lean) also gives a uniform upper bound. For $0<t<3^a$ and $d\le1$,
$$
                    2D_d(t)<3(a+2)(a+3).
$$
A length-$j$ inverse history descends to the smaller representative $s=t\bmod3^j$. In particular, if $0<s<3^a$ then $2j<3(a+2)(a+3)$. This restricts internal strings of zero trits after a nonzero low residue. See [the contraction proof](inverse.md#6-a-kernel-checked-quadratic-depth-bound).

A [separate written argument about runs](runs.md) improves the leading constant from 1.5 to about 0.5944. For either diagonal as $t\to\infty$,
$$
        D_d(t)\le\left(\frac{3}{8\log_3 2}+o(1)\right)(\log_3 t)^2 .
$$
The proof uses divisibility by powers of 3 on each side of a short intervening word, and accounts for cases where the divisible difference vanishes exactly. [Test cases](runs_check.py) include four consecutive long runs with two exact equalities. They show why discarding the zero cases could lead to an incorrect stronger bound. This asymptotic proof has no numerical cutoff for the two starts.

The [Subspace Theorem argument](scales.md) gives another restriction. Put $L=\log_3(4t+2d+1)$. For any fixed $\epsilon,\eta>0$, in a sufficiently large terminal history, any string of runs each of length at least $\epsilon L$ and with at most one intervening letter between successive selected runs has total length at most $(11+\eta)L$. The constant 11 is independent of $\epsilon$. This is a written proof using Schlickewei’s theorem and reduction of the resulting polynomial recurrences modulo 2. The [finite tests](scales.log) cover the recurrences and support calculations. Arbitrary gaps between runs are outside this argument.

* For $t+d=3^r q$, $r>0$, $3\nmid q$, the first $r$ inverse letters must all be $A$. In particular $q\ge2$, $q\equiv1+d\bmod3$ and $r\le1+4(b+2)+6(b+2)^2$ with $b$ the trit length of $q$. This excludes a pure power of 3 in the second coordinate on either diagonal. See [the final-run calculation](inverse.md#trailing-zeros-in-the-second-coordinate).
* With $2t+1=3^r q$, $r>0$, $q\equiv1\bmod3$ and $b$ the trit length of $q$, an equal-diagonal hit would require $r<36b^2$. The [signed inverse models](ones.md) prove this by stopping at successive signed axes and retaining enough precision through a possible long $A$ run. They give an unconditional bound $D_0((3^r-1)/2)\le3r-2$ for every $r\ge1$. On the adjacent diagonal the same last bound holds if one excludes inverse histories beginning $BA$. In particular this argument leaves those $BA$ histories open.
* The [rational test](inverse.md#2-a-decision-algorithm-for-every-rational-ternary-pattern) handles prescribed eventual periodicity read from the units trit. As an example, if the low 67 trits have period 23, only three of the $3^{23}$ blocks survive on each diagonal. The proof does not assume that the trits of a hit have this structure.

## Finite automata on counter digits

The [ternary argument](automatic.md) and [extension to every integer base](automatic-bases.md) consider a finite automaton reading the paired digits of $(m,n)$ with common place alignment. Three cases exhaust a putative safe inductive invariant.

* A [complete live component](automatic-lines.md) meets a halting ray. The argument compares digit transitions on multiples of coprime directions having irrational real and residue limits. It allows automaton transitions that merge states. Consequently even a safe automatic set without closure has a missing digit block and size $O(X^{2-\epsilon})$ in the box of side $X$ for some $\epsilon>0$.
* If a digit block is missing, two equal-length loops allow an independent choice of digits at successive scales. Under the homogeneous trajectory the scaled products would force every block by the [finite Fourier argument](automatic.md#2-forcing-every-digit-block), unless every such family is on a single ray. Closure also excludes those variable ray families.
* With no such loops the coordinates are [sums of boundedly many powers](automatic-sparse.md) with fixed rational coefficients. In base 3, repeated transfers between families near a tie would make the lower discrepancy grow faster than the leading coefficient with its powers of 3 removed. Their residues then force the latter to shrink to zero, contradicting bounded denominators. If the base is multiplicatively independent of 3, the pure-run argument instead uses irrational logarithmic phases.

The [checkpoint consequence](automatic-bases.md#4-consequences-for-lines-446-and-468) uses the one- or two-step sampling in the shared proof. It requires inductivity. This is distinct from a regular language on the raw tape and from the earlier semilinear obstruction.

For an $n$-state deterministic candidate accepting some positive counter pair, [a finite product argument](witness.md) gives a local failure in fewer than $36(n+1)^2$ digit pairs. The [witness finder](digit_witness.py) returns a shortest accepted hit or closure failure, counting common padded length for the input and any output. The [test log](witness.log) includes 400 random tables checked against short integer enumeration and the first missing update in finite automata for the two 18-point prefixes. A local failure of a proposed invariant need not itself occur on either orbit.

[automatic_checks.py](automatic_checks.py) tested all 261,121 strongly connected two-state ternary transition tables and all 225 binary ones. Both end states from either initial state are reachable by suffixes of genuine strict halters with high digit pair $(1,1)$. It also checked a non-synchronizing 36-state example, 8,191 products, 4,096 transfer words and 60 cancellations at moduli coprime to 3. See [automatic.log](automatic.log). A useful near miss is $u=-7/13$ in the lower transfer. The word $BB$ gives $(-11/13,15/13)$, with integer discrepancy 2, and the reset returns to $u$. Thus a projected lower cycle cannot by itself be ruled out. The leading term is essential to the proof.

## A bound for a whole box of starts

The [weighted inverse count](counting.md) gives at most $O(X^{1.994})$ positive starts with $m+n\le X$ hitting by $6.4\log_3 X$, and $O(X^{1.9})$ by $6\log_3 X$. The proof splits the word at the terminal trit length, then bounds all compatible predecessor branches by a finite weighted graph. A separate [integer checker](verify_weights.py) generated the active states by a different method and verified [5,195,853 inequalities](weights.log). The counting theorem leaves questions about individual seeds open.

## Exact forward computations

[orbits.py](orbits.py) and [replay.py](replay.py) checked 67,108,864 updates per start and the diagonal test at that endpoint. A later hit must obey the lower bounds below because the sum increases strictly and is then $2t+d$.

| Line | $B$ moves | Final bit lengths $(m,n)$ | Necessary lower bounds on a later $t$ |
|---|---:|---:|---|
| 446 | 33,552,322 | 20,562,826 and 20,562,828 | $t>10^{6,190,027}$ and $t>3^{12,973,698}$ |
| 468 | 33,556,135 | 20,563,570 and 20,563,570 | $t>10^{6,190,250}$ and $t>3^{12,974,166}$ |

The endpoint and word fingerprints are in [prefix26.json](prefix26.json). The inverse verifier checks the powers by integer comparison. The [height bound applied after this prefix](inverse.md#5-a-stronger-exponent-and-a-seed-specific-margin) gives the additional requirement $t^{83}3^c<3^{20D_d(t)}$ with $c=265321478$ and $265282629$ respectively. A finite live prefix gives no inference of perpetual safety.

**Forward block proof.** A word acts by $(am-bn+e,dn-cm-f)$ with nonnegative coefficients. Appending $A$ or $B$ proves $2e\le a-1$, $2f\le c$ by induction from the identity. The predictor may truncate high-precision inputs. Its proposal is accepted only if the exact homogeneous matrix sends both $(m,n)$ and $(m+1,n)$ to strictly positive coordinates, equivalently $am-bn>0$ and $dn-cm>c$. This positivity holds at every prefix since every homogeneous inverse sends the strictly positive quadrant inside itself. Thus the affine first coordinate stays at least 1. The second stays at least 2 when $c\ge1$ by integrality and $2f\le c$. If $c=0$ the prefix is all $A$, so the claim follows from the initial $n\ge2$. Live input and output force the strict guard of the executed letter. Rejected blocks are retried at smaller length or as direct steps.

**Independent acceptance check.** The replay uses the same proposal generator with a different schedule. It trusts neither its products nor the first acceptance test. In coordinates $X=2m+1,Y=2n$ a single scaled inverse sends $(X,Y)$ to $(3X+Y,Y)/3$ or $(X,X+3Y-3)/3$. The checker multiplies these maps from the other end of the word and tests both full endpoint equations. Each inverse is injective. Equality verifies that the forward integer trajectory under the proposed letters does have that exact endpoint. The verifier additionally requires $X_{\rm end}\ge3\cdot3^l$ and $Y_{\rm end}\ge4\cdot3^l$ for a block of length $l$. One inverse reduces the exponent in these inequalities by at most 1. In the second inverse $X\ge3$ ensures the second coordinate does not decrease. Every intermediate pair is therefore live and the guards are valid. The first few hundred moves are checked directly. See [replay26.log](replay26.log).

[Blocks.lean](Blocks.lean) proves this criterion for the scalar inverse recurrence. The theorem `TeamB.accept_inverse` derives the strict forward segment including every intermediate guard from the two endpoint equations and margins. `TeamB.adjusted446` and `TeamB.adjusted468` give the two margins $c$ conditional on `CheckedPrefix`, which asserts a strict segment of the stated length with both endpoint coordinates below the stated power of 2. The matrix implementation, long words and large integer comparisons were evaluated outside the kernel.

## Reproduction

From this directory, use Python 3.11 or newer, a C++17 compiler supporting 128-bit integers and Lean 4.19 with its standard library. The Python checks use arbitrary precision. The long replay is much faster with the optional local gmpy2 2.3.2 wheel (GMP 6.3.0 here). The checked long run used Python 3.15.3. Run large checks serially. The [verification script](verify.sh) runs the following groups.

| Command | Scope |
|---|---|
| `sh verify.sh quick` | Python tests against small trees, adversarial data and stored outputs |
| `sh verify.sh full` | Quick checks and all C++ searches with the independent weight checker |
| `sh verify.sh lean` | Kernel proofs using the repository’s five shared raw-machine files |
| `sh verify.sh prefix20` | $2^{20}$ strict updates per start with inverse replay |
| `sh verify.sh prefix26` | $2^{26}$ strict updates per start with inverse replay |
| `sh verify.sh all` | All five groups, with shared work run once |

The external 515-row snapshot is optional for the arithmetic programs. Its SHA-256 digest at the time of the check was `7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca`. Set `BB6_515` to a copy to require the comparison of both printed IDs. Absent this variable the default file is `../../sources/515.txt`. A source-only archive may omit it, in which case a notice is printed and the embedded IDs are used. No network access is needed for any calculation. The extra `check.py --million` comparison requires the independent records in `../../deciders/ternary/million.txt`.

For a direct rerun, the commands below use the shared compiler wrapper. The script falls back to a standard C++17 command if that wrapper is unavailable.

```sh
mkdir -p .tools
./lean.sh
python3 check.py
python3 automatic_checks.py
python3 digit_witness.py --selftest
python3 runs_check.py
python3 scales_check.py
../../build-cxx ones_cutoff.cpp -o .tools/ones_cutoff
.tools/ones_cutoff > .tools/cutoff.new
cmp ones_cutoff.tsv .tools/cutoff.new
python3 ones_check.py
../../build-cxx periodic.cpp -o .tools/periodic
.tools/periodic 23 > .tools/periodic.new
cmp periodic.tsv .tools/periodic.new
../../build-cxx depth.cpp -o .tools/depth
.tools/depth 28 > .tools/depth.new
cmp depth.tsv .tools/depth.new
../../build-cxx branching.cpp -o .tools/branching
.tools/branching .tools/weights.bin
python3 verify_weights.py .tools/weights.bin
```

The longer calculations benefit substantially from the optional accelerator. In a Python environment with a compatible wheel, the following commands also reproduce the separate million-step cross-check if its input is present.

```sh
python3 -m pip install --no-deps --only-binary :all: --target .tools gmpy2==2.3.2
export PYTHONPATH="$PWD/.tools"
if test -f ../../deciders/ternary/million.txt; then python3 check.py --million; fi
python3 orbits.py 1048576 --compare prefix20.json
python3 replay.py 20
python3 orbits.py 67108864 --compare prefix26.json
python3 replay.py 26
```

[lean.sh](lean.sh) copies the shared raw proof sources to a private build directory and checks [Orbit.lean](Orbit.lean), [Depth.lean](Depth.lean), [Digits.lean](Digits.lean) and [Blocks.lean](Blocks.lean) in order. The [kernel log](formal.log) lists the axiom dependencies. `TeamB.detailed446` and `TeamB.detailed468` check the stronger exponent, the phase, the suffix and the depth implication from raw halting. `TeamB.depth_iff` proves that the recursive maximum really characterizes all unguarded inverse lengths. `TeamB.sufficient` makes the uniform bound an explicit hypothesis of the conditional double nonhalting theorem. `TeamB.digits446` and `TeamB.digits468` include the quadratic upper bound, the internal zero-run test and the nontrivial final cofactor. These use only standard Lean dependencies. `TeamB.near229` and `TeamB.near2187` are kernel reductions with no axioms. The automatic, counting, repetition and rational-pattern arguments are written mathematics with runnable tests. The large numerical runs are outside the kernel proof.

## Adversarial checks and remaining gap

The small tests in [checks.log](checks.log) include affine products versus exact steps, two independently computed inverse matrices, 995 short path comparisons, two shared million-step hashes, and 39,362 direct terminal-depth calculations. The adjacent-diagonal rational cycle in [inverse.md](inverse.md) shows why detecting only exceptional axes is inadequate for individual paths. The initial $(AB)^3$ on 468 defeats the exponent-3 prefix claim. A false batch $AB$ from $(2,2)$ reaches positive coordinates again despite the initial hit. Both verifiers reject it.

A proof of $20D_d(t)\le83\log_3 t$ for all remaining $t$ would settle both starts. It would suffice to prove this just on the exceptional residue patterns not excluded by the other tests. With the long numerical prefix, one can relax the bound by the additive margin above. A counterexample to the proposed inequality still needs a strict inverse history ending at an assigned start to establish halting. The current digit and area estimates leave nonperiodic histories of exceptional depth possible. No unconditional nonhalting invariant or halting witness has been found.
