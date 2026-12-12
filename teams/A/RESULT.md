# Team A · Adversarial proof review

12 December 2026 UTC · [The longer window](window.md) · [The two-counter bound](rays.md) · [Reproduction](#proof-engineering-and-independent-replay)

**Review outcome.** No counterexample or missing hypothesis was found for either the [signed-difference theorem](../../dynamics/horizon.md) or the [semilinear obstruction](../../deciders/ternary/obstruction.md). The precise rational version of the Subspace Theorem applies. Both versions of the modular argument work. Lean checks the three reductions via a translation from a tape indexed by the integers. It also checks the bounded-gap obstruction and its consequences for the two counter machines. Two errors outside the main statements are discussed below.

Machine names are one-based rows in [mxdys’s 515-machine snapshot of 29 November 2026](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt), identified in the [BusyBeaverWiki list archive](https://wiki.bbchallenge.org/wiki/Holdouts_lists). The three table strings below specify the complete inputs.

| Snapshot line | Printed table | What was verified |
|---|---|---|
| 33 | `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | Blank halt iff some credit is negative at seed 8. First failure gives the exact transition count. |
| 446 | `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | Blank halt iff $(1,9)$ reaches $n-m\in\{0,1\}$. |
| 468 | `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | Blank halt iff $(4,2)$ reaches the same two diagonals. |

**Open cases.** This review settles none of those three blank-tape outcomes. No exact value or improved bound for $S(6)$ or $\Sigma(6)$ follows.

**Review status.** These are research drafts. The written extensions below await independent review. The portable replay that checks the printed strings is undergoing a full rebuild. The saved logs are for the earlier replay until this rebuild completes.

## Independent results

### Lean 4.19.0

* **[Arbitrarily long gaps](Gaps.lean) and [missing checkpoints](Checkpoints.lean)**. Every safe semilinear set misses arbitrarily long blocks on every positive infinite guarded orbit, even without inductivity. For each of 446 and 468, every safe pair of semilinear sections, one per flag, omits a checkpoint actually reached from blank. The latter two statements are unconditional. See the [formal proof and dependencies](#formal-proof-of-the-sampling-obstruction).
* **[Absolute tape model](Raw.lean) and [sampling proof](Samples.lean)**. These check both directions of all three blank-tape criteria, exact first stopping in the terminal rows, and the arithmetic sampling bound for the two-counter machines. [Snapshot.lean](Snapshot.lean) additionally checks all 36 transitions against the literal identifiers.

### Written proofs

* **[A 2.58 window](window.md)**. With $m=\lfloor\log_2 X\rfloor$, at most $O(X^{1-10^{-7}})$ positive seeds $x\le X$ have $B_t(x)<0$ at any time $m<t\le2.58m$. This extends 2.34 in the reviewed note. Most seeds have credit at least $.5131m$ at $m+\lceil .35m\rceil$. Restart there, retaining a rotating strip of the original $m$ digits. The projection proof handles short ratios, a vanishing leading coordinate and skipped digits. The external Subspace Theorem still leaves the cutoff ineffective.
* **[Growing prescribed prefixes](window.md#4-uniformity-for-a-growing-prescribed-prefix)**. For any prescribed $D\le(1-\delta)m$ parities with a surviving prefix and credit $u=B_D$, put $k=m-D$. At every horizon from $m$ to $m+\lfloor1.58k\rfloor+u$ the conditional survival proportion is $1-\rho^{u+1}+O_\delta(2^{-10^{-7}k})$ with $\rho=(\sqrt5-1)/2$. This is uniform over those prefixes for fixed $\delta>0$.
* **[Counting exceptional scales](scales.md)**. With $D\le k$, the number of seeds in a surviving prefix class with negative credit after $m$ through the same horizon is at most $6\cdot2^{(1-10^{-7})k}$ outside fewer than $10^{73}$ dyadic blocks of lengths $k$. This uses [Evertse–Ferretti, Theorem 1.2 and (1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4). The coordinate valuations rule out every nonempty vanishing subsum. The count of exceptional blocks is explicit but their locations remain unknown.
* **[A quantitative obstruction](rays.md)**. Any fixed safe semilinear set contains $O_S(\sqrt N)$ visits in any block of $N$ consecutive arithmetic points, uniformly over starts and block positions. This covers finite unions of translates of arbitrary additive submonoids. The proof gives an exact balanced modular period, an independent construction of strict halting rays, and a return-time bound on rational rays. It also applies at the indicated checkpoint families.
* **[Phase tests](phase.md)**. The direction proof passed. The obstruction extends to comparisons of the fractional tuple with arbitrary **real** linear coefficients, including fixed finite nesting of floors with polynomial inputs, addition and scalar multiplication. The related [Antihydra rotation argument](../../dynamics/rotations.md) also passes the Subspace Theorem check. Its two exceptional slopes can each stand for a class of rational affine transforms, with polynomial mixing within one class.

## Corrections and attempted falsification

* **Odd-run formula.** A proposed acceleration using the valuation of $y+1$ fails already at 8. The orbit begins $8,12,18,27,40,60$. The proposed $v_2(27+1)=2$ predicts another odd term at 40 and a return at 62. In fact $H(v)-1=3(v-1)/2$ for odd $v$. For odd $y>1$ use $s=v_2(y-1)$ and $z=3^s((y-1)/2^s)+1$. The value $y=1$ is a fixed point of $H$. The existing [Antihydra proof](../../dynamics/Antihydra.lean), lines 379–440, already fixes this. The signed-difference theorem never uses the false acceleration.
* **[cones/phase.md](../../cones/phase.md), line 20 in the reviewed version.** Comparing two fractional parts reduces to interval tests in every case. Split each into $[0,1/2)$ and $[1/2,1)$. Within a common half, $u<v$ iff $\{u-v\}>1/2$. Across halves their order is fixed. The revised text removes the qualifier “only in special cases”. The theorem survives. [Detailed checks and extension](phase.md) include the tie at $1/2$, irrational endpoint equalities, finite Fourier truncation and the order of limits.
* **[dynamics/horizon.md](../../dynamics/horizon.md), lines 67–76 and 84–90.** The large-size qualifier really matters. At $X=7$, $m=r=2$, the pairs $(1,1)$ and $(1,6)$ both collide since $H^2(1)=1$ and $H^2(6)=13$. The signed differences $(0,0)$ and $(1,0)$ agree on the retained last digit. Even $bK\le r-.2m$ holds with $K=1$. This refutes a version claiming injectivity at every size. It is consistent with the stated asymptotic lemma. [test_words.py](test_words.py) also tests an infinite-family counterexample to an overbroad extension of the shifted lemma, explained in [window.md](window.md) §1.
* **[Pair.lean](../../deciders/ternary/Pair.lean), lines 8–15 and 82–112.** Preserve the domain restriction for the sentinel implementation. At $(2,1)$ the sentinel stops immediately while the guarded map takes A to $(1,3)$. Equality of their single-step behavior on all positive pairs is false. The stated equivalence assumes $m\ge1,n\ge2$, which holds for both starts and is preserved by strict guarded transitions. The obstruction itself is about the guarded system on **all** positive pairs.

## Review of the signed-difference proof

Line numbers below refer to [horizon.md](../../dynamics/horizon.md).

| Lines | Assessment and dependencies |
|---|---|
| 33–63 | The first differing binary digit has nonzero difference mod 2. The last differing signed digit has difference in $\{\pm1,\pm2\}$, nonzero mod 3. The weights count ordered pairs and allow four lifts even on a partially filled dyadic interval. Taking the set of differences discards multiplicity only after that upper bound. |
| 67–80 | The suffix cancellation makes the difference of the two $z$ values divisible by $3^{m-k}$. The resulting $Z$ is integral. For $k=\lfloor5r/8\rfloor$, $5b/8<1$ gives a uniform strict bound for large $r$. In this application $r>.499m$, so the cutoff is uniform. |
| 84–98 | [Varjú, *Diophantine Analysis*, §1.3, pp. 4–6, Theorem 7](https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf#page=6) uses the sup norm of the integer vector. It allows arbitrary nonzero integral vectors, rational bases at each of finitely many places including infinity, a fixed positive exponent and the product inequality with $\le$. Its conclusion is a finite union of proper rational subspaces. No projective primitivity condition, archimedean-only replacement or effective height cutoff is needed. |
| 100–131 | Discard identically equal subintervals before selecting dimension. Signed injectivity gives $U_i\ne0$ and $T\ne0$. For $r\ge.9m$, $2^{m+r}/3^m$ grows exponentially, forcing $A\ne0$ and $V_i=o(\lvert A\rvert)$ uniformly. The three form matrices have determinant 1. At 2 only the first coordinate is replaced. The product is at most $2^{J+2-\eta m}$, eventually $\le2^{-\eta m/2}\le R^{-\eta/8}$. |
| 133–145 | A failure of uniformity gives an unbounded sequence of $m$. Pass to fixed $j$ and a single subspace, then clear denominators in one **fixed** normal vector. Neither $r$ nor the endpoints enter the forms. Dividing by $A$ kills its coefficient. Dropping intervals can only enlarge gaps. The rightmost surviving coefficient then gives the stated impossible power of 3, including when the last interval ends at $m$. A single term cannot vanish. The proof does not let $J$ grow or the slack tend to zero. |
| 149–171 | All retained sets are injective for fixed $q,a$ and a fixed positive margin. The geometric mean of the coordinate weights has exponent exactly $-w(c)$, since each digit occurs a fraction $\theta$ of the time. Unequal block lengths average to $\theta m$. No independence assumption on coordinates is used. |
| 175–222 | $B_t=3E(t)-t$ gives the strict inequalities on the number of zeros and $r>sm$. Entropy monotonicity applies on the asserted range. Both [the original checker](../../dynamics/check_horizon.py) and an independent [integer-squaring checker](check_bounds.py) passed, including the nonintegral exponent in row 2 and the final tight $F$ bound. Each row has $F-G>.001$. Summing $O(m)$ terms with saving $.0005$ and adding the once-counted low-credit exception permits $10^{-7}$ as claimed. |
| 226–257 | Take $d$ fixed, then fixed continuation length $L-d$, then $X\to\infty$, then $L\to\infty$. At a first downward crossing the walk is exactly one level lower. Three required descents after an up-step give the cubic recursion. For finite horizons independence applies to the successive **durations**, and a sum at most the horizon requires each duration to be at most that horizon. This bounds the hit probability by the smaller root. The class-size factor is at most $2\cdot2^{m-d}/(X/2^d-1)\le3$ eventually. This is a conditional survival proportion within the class. It gives no infinite-time density or verdict at 8. |

The analytic proof needs elementary counting, logarithmic entropy bounds, Cauchy–Schwarz, Hölder, the cited rational $p$-adic Subspace Theorem, and for the limit the independence of a fair walk restarted at its first crossings. The older [Yi Yu preprint](https://aixiv.online/abs/2612.02187) is background. None of its estimates is assumed.

## Review of the obstruction and raw correspondence

Line numbers refer to the revised [obstruction.md](../../deciders/ternary/obstruction.md). I also read the earlier 77-line version with prime-power lifting.

* **Lines 27–40.** The inverse directions are correct on the closed interval. Their images meet at $1/2$, and either choice there works. The chosen target direction need only lie in a sufficiently deep cylinder whose diameter is less than its distance to the complement of the open cone. Appending B's preserves this containment because the first letter acts last on inverse inputs.
* **Lines 42–46, revised modular proof.** Summing $2m_{i+1}+1=3(m_{i+1}-m_i)$ gives $2J+L=3(m_{i+L}-m_i)$. If $L<M$, a zero increment would imply $M\mid L$. If $L=M$, a fixed residue rules out odd $M>1$, and the full sum is $M/2\bmod M$ for even $M$. Induction uses $g=J\bmod M$ as a **smaller modulus**. It need not divide $M$. With $D_i=b+gw$, another $t$ turns give difference $b+g(w+t)\bmod M$. Taking $t\equiv-w\bmod M$ works even without coprimality. The use of an arbitrarily late $i$ avoids transient phases.
* **Original lines 42–57.** The original digit corrections also work. At 3 the term $-k/2$ is invertible as a function of $k$ once $k\ge e$. For $p=2$ the extra power of two pays for both denominators. At odd $p\ne3$, the factors from previously completed smaller primes are units mod $p$. A current step fixes the first coordinate and shifts the second by $K/2$ with valuation $j-1$. At the end a whole period can be added for arbitrarily late solutions. [rays.md](rays.md) gives a uniform counting version.
* **Lines 48–54.** Backwards normal updates preserve primitivity, since the determinant is 3 and both entries stay $1\bmod3$. Solve for the correction divided by $M$ before using Bézout. Strict positivity of inverse intermediate directions makes every necessary guard an affine expression of strictly positive slope in the ray index. This includes $y-x-1$, so the near-diagonal halt cannot intervene. Rebase beyond all finitely many thresholds. On a vertical progression $k\ge1$ ensures $m_k\ge4$.
* **Lines 58–70.** Zero periods give singletons. A remaining graph edge used infinitely often forces the homogeneous direction relation on subtraction. The primitive sum may first decrease and then increase. The nonzero residue regime is absorbing, so it cannot alternate. At an axis, bounded positive offsets contradict repeated tripling or tripling plus one. For bounded-gap sampling only finitely many affine words are needed, and images with a negative direction yield finitely many positive points. The adjugate argument is valid after subtracting the base point because the narrower cone's closure avoids the boundary directions. One can strengthen “reachable point” in line 68 to **any** point of that component.
* **Lines 72–86.** The determinant descent is valid for arbitrary translated submonoids. Each same-side step multiplies the positive determinant by 3 and the product of period sums by at most $9/4$. The straddling combination is exactly $(e,e)$ even when one coefficient is zero. See [Quadrant.lean](../../deciders/ternary/Quadrant.lean) lines 70–166 and [Invariant.lean](../../deciders/ternary/Invariant.lean) lines 200–235. The latter proves the impossibility of a local certificate with no assumed infinite orbit.
* **Lines 92–152.** The initial configurations at 127 and 76 are correct. In 446 the $c=1,p=0$ case needs two arithmetic updates, including $a=0$ (a tie) and $a=1$ (one above). In 468 the second and sixth continuing-table cases skip the pair $(1,3n)$ under AB. The two guards at the halt band are exhaustive. Positive raw transition counts and absorption rule out hidden mid-rule halts on continuations. A proof of equality with absorbing halt at time $t$ alone gives only an upper bound. [Samples.lean](Samples.lean) lines 62–86 separately checks the live predecessor for every terminal row.
* **Lines 154–162.** At each fixed flag the coordinate map is affine and the nonhalting labels exclude all sentinels. For the context-free corollary, use inverse homomorphism to an alphabet distinguishing the runs, intersect with the regular annotated checkpoint pattern including the fixed offsets and parity, then output one marker per variable pair. Closure under these operations and [Parikh's theorem](https://doi.org/10.1145/321356.321364) give semilinearity. The scanned cell and state marker must be retained. The checkpoint runs are nonempty, so trimming exterior blanks there is harmless. The conclusion concerns complete safe configurations closed under individual steps in this representation. It cannot exclude arbitrary grammars with extra memory or sparse sampling.

## Formal proof of the sampling obstruction

**`GapReview.gaps`** in [Gaps.lean](Gaps.lean), lines 325–338, proves the following statement. For every infinite positive path $(x_i,y_i)$ taking only strict A or B steps, every safe $S$ satisfying `Semi`, and all $B,L\in\mathbb N$, there exists $i\ge B$ such that $(x_{i+j},y_{i+j})\notin S$ for **all** $0\le j\le L$. There is no assumption that a successor of a point in $S$ lies in $S$. The result strengthens the local inductive obstruction on the sampling side.

* The input from [Narrow.lean](../../deciders/ternary/Narrow.lean) is `Semi.narrow`. Its definitions at lines 7–29 allow finite unions of translates of arbitrary additive submonoids. Safety gives a uniform bound $N$ such that each member lies in some strip $|xb-ya|\le N$ with $0<a+b\le N$, $a,b\in\mathbb N$. This step uses the existing vertical and quadrant proofs.
* Lines 49–140 of [Gaps.lean](Gaps.lean) treat recurrence in a **fixed-width strip**. Convergence of slopes alone would be insufficient. In a finite strip cover of the path, at least one strip recurs arbitrarily late. Two nonparallel strips with directions $(a,b),(c,d)$ and widths $R,N$ can intersect only where $x+y\le R(c+d)+N(a+b)$. Since $x_i+y_i\ge i$, each recurrent strip must have a parallel representative of sum at most $N$.
* Lines 141–280 propagate recurrence through a branch taken arbitrarily late in that strip. The translation in B adds $b-a$ to the new width bound $3R$. An axis would give arbitrarily late visits with the smaller coordinate bounded. Iterating the forced branch a fixed number of times produces arbitrarily late visits with that coordinate still bounded but greater than $N$, impossible under the cover. For positive directions with equal residues mod 3, divide the image by 3 and descend in the sum. With unequal residues, [`Height.grow`](../../deciders/ternary/Invariant.lean) (lines 114–143) repeatedly raises the lower bound on the sum of **every** nonzero integer representative. This contradicts the uniform upper bound.
* Lines 282–335 pull a sampled strip back through A or B. The new direction is $(3a+b,b)$ or $(a,a+3b)$, respectively. Both width and direction sum are bounded by $3N$ even with the translation. If every block of $L+1$ steps in a tail met $S$, the entire tail would have a finite strip cover with bound $3^L N$, a contradiction.

**`GapReview.miss446` and `GapReview.miss468`** in [Checkpoints.lean](Checkpoints.lean), lines 150–188, quantify over **every** pair $U$ of semilinear sections. `Sound` means each included label represents a nonhalting configuration of that machine. `Seen` means that the integer-tape execution from blank at a specific raw time translates to that label's configuration. The conclusion supplies a time and label with `Seen` and failed membership. If the initial checkpoint is absent, take time 127 or 76. Otherwise soundness there implies nonhalting. Lines 9–59 turn the sentinel run into a strict path. Lines 60–146 map the two flags to one safe set by swapping, translating and taking a union. The gaps theorem gives two consecutive missing arithmetic indices. [Samples.lean](Samples.lean) supplies a reached checkpoint at one of those indices, so its label is outside $U$.

The $O_S(\sqrt N)$ count, balanced modular period, analytic window, interval count, phase argument and context-free language corollary are written proofs. The Lean results above do not need these strengthenings or Parikh's theorem.

## Proof engineering and independent replay

[Raw.lean](Raw.lean) lines 11–30 define an absolute integer head, an arbitrary tape $\mathbb Z\to\{0,1\}$ and a last-direction tag that never enters the table lookup. Lines 39–174 prove the step translations for all tapes, states and scanned bits. Lines 175–225 lift them to runs from blank and transport the original equivalences. [Samples.lean](Samples.lean) lines 11–59 prove that on either nonhalting blank execution, for **every** arithmetic index $n$ an actual safe checkpoint occurs at index $n$ or $n+1$. This means a bound in arithmetic time. A single sweep can cost unboundedly many raw transitions.

[Snapshot.lean](Snapshot.lean) supplies the three transition tables, their literal identifiers and an independent decoder in Lean. It checks the length, the separator positions and both inputs in each of six states. The convention for the sole undefined action is `1RZ`. It counts that move as one step and absorbs later moves. This convention suffices for halting and first-stop times. No maximizing score claim is based on this choice. The connection between a string and its row number in the archived source remains external. [test_raw.py](test_raw.py) compares all three strings against independently entered literals, checks the archive rows if available and runs a separate tape simulator. The proofs reuse the original sweep lemmas after verifying their semantics. Independent sweep testing in Python is finite.

**Reproduce from the repository root** with Python 3.9+ and Lean 4.19.0. Use a Lean executable on PATH or set `LEAN`. [rebuild.py](rebuild.py) compiles fresh copies of the named modules in dependency order with one worker, using an optional shared build wrapper if present. The only Lean library dependency is the standard library. Neither a network connection nor the complete holdout list is required. See [the source inventory](README.md) for details.

~~~sh
sh teams/A/check.sh
# All finite checks, including the interval estimate
sh teams/A/check.sh --python-only
# Clean formal replay alone
sh teams/A/check.sh --lean-only
# Optional independent rerun of the original bound checks
python3 -B dynamics/check_horizon.py
~~~

[Lean output and input hashes](build.log), [Python output](tests.log) and [interval checks](scales.log) document the runs. The printed Lean dependencies are subsets of the standard propext, Classical.choice and Quot.sound. No placeholder proof or native decision oracle was used.

| Independent check | Observed coverage |
|---|---|
| [Bounds](check_bounds.py) | Original table and shifted proof, using lower and upper binary logarithms with directed rounding |
| [Parity](test_words.py) | Bijections through length 10, 706,323 ordered collisions, 6,709,220 difference comparisons of which 32,628 had $D=0$, 2,004 class-frequency checks |
| [Growing prefixes](test_classes.py) | 3,038 classes, 34,777 seed cases, 724 cases negative during the extra time, including earlier failures, 15,898 conditional collisions |
| [Interval estimate](scale_check.py) | 68,880 cyclic strip and tail shapes, 57,615 valuation tests including 15,300 leading merges, integer bound on the block count |
| [Modular lifting and rays](test_pairs.py) | All first residues for moduli 1–64 over complete periods, 3,457,332 outputs, 2,080 least-period checks, 5,220 independent matrix checks, 725 strict rays including narrow cones near the axes and at the tie |
| [Rational returns](test_pairs.py) | All 8,190 nonempty words through length 12, 52,830 live arithmetic steps, 30,730 switches and 1,234 same-ray returns |
| [Raw tape](test_raw.py) | 799 endpoints for 33, 2,441 for 446, 1,331 for 468, totaling 2,863,398 transitions including final actions |

These are finite attempts at falsification. The proofs, including the external theorem in the window argument, are necessary for the universal claims.

## Prior work, scope and continuation

The source review on 12 December 2026 covered the [BusyCoq pull-request listing](https://github.com/ccz181078/busycoq/pulls) through #151, the [pinned BusyCoq source](https://github.com/ccz181078/busycoq/blob/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify/AntiHydra.v), and the three fixed-arity sources in the [pinned DeepMind repository](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction). DeepMind [PR 13](https://github.com/google-deepmind/cryptids/pull/13) and [PR 16](https://github.com/google-deepmind/cryptids/pull/16) already treat the accelerated counters. In particular the two individual section maps agree with their high-level transitions after unpacking the bit for [446](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RC_1LC1LC_1RE0LD_1LB1RF_HHH1RA_0RD1RD.lean#L1093-L1116) and reading the flag for [468](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RB_1LC0RE_HHH1LD_0RA1LB_1RA1LF_0LE1LE.lean#L877-L897). The comparison used source files. The external repositories were not built during this review. No claim of publication priority is made.

The remaining gaps are exact. For 33, show $B_t(8)\ge0$ for every $t$ or exhibit a first failure. Any singleton can persist in the exceptional set. For 446 and 468, prove or disprove a visit to either diagonal from the respective start. Existence of halters in every cone and residue class says nothing about membership of those starts. The quantitative visit bound suggests testing certificates sampled at **unbounded** arithmetic gaps and recording growth between visits. For the window, any further shift must pay for $n-m$ in the projection lemma or prove a new restriction on the first surviving term. A finite simulation will not close these gaps.

### Review anchors

These SHA-256 prefixes identify the versions used for line references at review time. The full Lean hashes are in the build log.

| Source | SHA-256 prefix |
|---|---|
| [515-machine list](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt) | 7f61ecb4e75fc8f5 |
| [horizon.md](../../dynamics/horizon.md) | 45cffb848ded6426 |
| [obstruction.md](../../deciders/ternary/obstruction.md) | f62677c47dedff69 |
| [phase.md](../../cones/phase.md) | bcb1bc1a7ce22a4a before correction, fe8c2140e517710d after |
| [rotations.md](../../dynamics/rotations.md) | b14b79699a95f036 |
