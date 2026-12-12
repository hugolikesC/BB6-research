# H — Literal machine audit

[Verification log](lean-check.txt)

**Both literal machines agree with the reference proofs.** I derived separate Lean certificates from the two transition tables and compared them with the proofs in this repository. The champion has the exact first-halt time `T` and terminal population `N` below. For Antihydra the reduction, clocks and final-step conventions are correct. Whether the balance at seed 8 ever becomes negative remains open here. These findings give no upper bound on all six-state machines.

**Cross-check.** If Antihydra from blank ever ties or exceeds this champion’s runtime, it must strictly exceed the champion’s population, even if F0 writes 0. [CompareScores.lean](CompareScores.lean) proves this implication. It also recovers the hypothetical population from the time and F0 write bit. Both claims are conditional.

| Literal transition table | Status | Independent certificate |
|---|---|---|
| `1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE` | Halts, counted through B1 → Z. This witness gives BB(6) ≥ T and Σ(6) ≥ N. | [Window.exact](Witness.lean) and [Window.footprint](Reach.lean) |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | [Snapshot](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt) line 33 of 515. Halts iff some prefix has more than twice as many odds as evens. | [H.criterion, H.checkpoint, H.first](HydraOrbit.lean) |

The champion table, counter mechanism and order of resets are due to [mxdys](https://wiki.bbchallenge.org/wiki/1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE). The other table and parity problem are described by [bbchallenge](https://bbchallenge.org/antihydra). The row number is one-based in the [29 November 2026 list by mxdys](https://wiki.bbchallenge.org/wiki/Holdouts_lists). The table itself identifies the machine even if later lists have a different order.

I used the same macro families where they describe the tape, and read the original proofs before designing the checks. The new derivations are independent at the level of proof dependencies. Neither standalone proof imports the supplied machines or any of their lemmas. [Agreement.lean](Agreement.lean) is a separate comparison step. It proves the two champion times, scores and final views identical, and the two Antihydra values, balances and clocks identical for every index. Only safe prefixes and the first failing test have an operational clock interpretation.

## Reproduction

From `teams/H` in the research checkout run

```sh
./check.sh
```

The full run checks both the independent proofs and their agreement with the reference developments. It compares the output of [audit.py](audit.py) and [literal.cpp](literal.cpp) to [raw.json](raw.json), and [arithmetic.py](arithmetic.py) to [arithmetic.json](arithmetic.json). Then [compare.py](compare.py) checks the champion residues against three other implementations. Finally [build.sh](build.sh) checks the Lean proofs. The clean run passed all 28 Lean modules. A second, standalone run using only the files in this directory passed both finite comparisons and all 14 independent Lean modules. The [verification log](lean-check.txt) gives source SHA-256 hashes and 29 dependency reports.

| Command | Tests | Inputs beyond this directory |
|---|---|---|
| `./check.sh` | Finite tests, three Python comparisons, independent proofs, reference proofs and agreement | Reference Lean files under `champion/` and `dynamics/`, plus [residues.py](../../champion/residues.py), [closed.py](../../champion/closed.py) and [moments.py](../../champion/moments.py) |
| `./check.sh standalone` | Same finite tests and the 14 independent Lean modules | None |
| `./check.sh finite` | Only the two finite data comparisons | None |
| `./build.sh standalone` | Only the 14 independent Lean modules | None |
| `./build.sh` | All 28 Lean modules | Reference Lean files in this repository |

* For Lean checks, use Lean 4.19.0 with Std, a POSIX shell and either `shasum` or `sha256sum`. Set `LEAN` to select the executable explicitly. Otherwise the script checks for the repository toolchain first, then uses `lean` on PATH. It builds one module at a time in a temporary directory with `LEAN_PATH=.` and uses the repository's `lean-serial` wrapper if available. No adjacent project build products are loaded.
* Finite tests require Python 3.10+ with assertions enabled, `diff` and a C++17 compiler. Set `CXX` to choose a compiler, default `c++`. On macOS the command line developer tools supply `xcrun` and the SDK. No third-party Python packages or downloads are needed.
* The full run also cross-checks the two tables in the research brief, the 515-entry holdout snapshot and the 10-million-step project checkpoint when these files are available. It prints which optional inputs were present. The independent tests always check both literal IDs and the numeric checkpoint, even in a copy of this directory alone. The standalone and finite modes need no external data files.
* A failed check exits with a nonzero status. Successful proof runs end in `Done (all)` or `Done (standalone)`. After a source change the hashes let reviewers identify the exact version they verified.
* The independent chains use `Literal → Window → Start → Borrow → Panel → Exit → Witness → Reach` and `Literal → Walk → HydraWalk → HydraOrbit → HydraTime → HydraBand`. `CompareScores` uses `Witness` and `HydraBand`. The adapter `Transfer` imports both original entry points. The comparison module `Agreement` imports the independent witnesses and `Transfer`. The reported dependencies are at most Lean's `propext`, `Quot.sound` and `Classical.choice`. The supplied `ChampionBits.lean` at lines 88 and 104 warns that exponent 9,223,372,036,854,775,807 exceeded the evaluation threshold. Lean retains symbolic powers and checks the congruence proofs successfully.

## 1. What the machine semantics prove

[Literal.lean](Literal.lean) uses a state, an integer head position and a total function from integers to Booleans. The starting position is 0, state A and every cell false. A step reads the old head, changes just that cell, moves by exactly ±1 and enters the destination state. `championID` and `antihydraID` render the functions as the printed strings in state order A–F, zero before one. In the second ID only F0 is masked, and its action is separately pinned to write `w`, move `d`, enter Z. State Z is held fixed for observation after arrival. `First` requires Z at that time and excludes Z at every earlier time.

Project an absolute configuration at position $p$ to its state, its scanned bit and its two rays at $p-1-i,p+1+i$, $i\ge0$. `observation` and `motion` show that a single step transports this view and the signed position correctly. The written bit becomes the first cell on the opposite ray. Equality of the other cells is pointwise on the integer line. `Score` is the eventual count in **every** sufficiently large centered interval, whose union is the full tape. `unique_score` uses one common sufficiently large radius. The finite representations below prove such a count exists, with blank tails.

[Transfer.lean](Transfer.lean) checks all states, both scan orientations, both bits and the implicit blank cases. For the champion, `cv_step` and `cv_run` show that a successful option-valued run has the correct view and cannot have crossed Z. `cv_score` adds the two padded stack populations, including the scanned cell once. For Antihydra, `av_step` and `av_run` work for arbitrary infinite rays. `same_state` proves that all four completions agree on the whole snapshot before F0 and on the state at every time. They may differ in position or population after that transition. `Agreement` uses uniqueness of first halt, determinism at that time and uniqueness of score. This avoids evaluating any enormous numeral.

The key input locations are [the champion table and interpreter](../../champion/ChampionCore.lean#L29), [the 821-step entry](../../champion/ChampionStages.lean#L136), [the terminal score](../../champion/ChampionMacros.lean#L137), [the full run](../../champion/Champion.lean#L72), [Antihydra's action convention](../../dynamics/Antihydra.lean#L51), [its first failure](../../dynamics/Antihydra.lean#L285) and [the corrected paired runs](../../dynamics/Antihydra.lean#L396).

## 2. Champion certificate

### Exact symbolic answer

Use a fixed-width binary counter of width $L$, value $v$, binary popcount $p$, and seed $s$. Initialize

$$
 (L,v,p,s,t)=(3,7,3,6,27965).
$$

Put $g(b)=2^b-1$, $K(b)=6g(b)(g(b)+9)-12b$. In each phase initialize $h=3s+2,\ b=g(s)$. Iterate the following simultaneous assignment exactly $v$ times, using old values on the right.

$$
 (h,b,t)\gets (h+3b+5,\ g(b),\ t+63+4h+3b+K(b)).
$$

Then add $12(v-p)$ to $t$. Write $h=3a+r$ with $0\le r<3$.

* In each of the first two phases $r=1$. Add $12(L+a)+3b+97+K(b)$ to $t$ and set

  $$
  (L,v,p,s)\gets(L+a+2,\ (2^{L+2}-1)2^a-1,\ L+a+1,\ b).
  $$

* In the third phase $r=0$. With the final phase variables,

  $$
  \boxed{T=t+12(L+a)+60,\quad N=L+a+3b+16,\quad H=3(L+a)+4.}
  $$

  $H$ is the absolute head coordinate at halt. The exact interval of cells read is $[-16,H+3b+1]$. Both endpoints contain ones at halt. In particular its length is $3(L+a+b)+22$.

The formulas in [Witness.lean](Witness.lean) are called `Tally`, `Total` and `Place`. [Agreement.lean](Agreement.lean) equates the first two to the scoped notations `runtime6` and `ones6` of [Champion.lean](../../champion/Champion.lean). Its companion [towerBounds](../../champion/ChampionBounds.lean) places the runtime and the score above $D(D(D(8)))$, where $D(0)=1,\ D(n+1)=10^{D(n)}$.

### Derivation from single moves

[Window.lean](Window.lean) uses one orientation. A finite left stack represents **all** cells back to −16. The scanned cell is first on the right, with missing cells there interpreted as zeros. It rejects a left move from −16 and rejects any outgoing move from Z. A frame matches the physical machine when the views agree and the head is at left stack length minus 16. `single` and `physical` preserve the match, and every successful positive path has a nonhalting source. No assumption that the boundary suffices is made. Constructing the path proves it does.

Write words in physical order. Let $D=100,\ U=111,\ J=111011,\ M=10010$, and $D_L(v)$ encode $v$ most significant bit first using $D$ for 1 and $U$ for 0. Let $R_b=11100\,1^{3(b+1)}$. Write $E(P,R)$ for tape $P0R$ scanning the last cell of the nonempty $P$, and $C(P,R)$ for $P1R$ scanning the first cell of $R$, or blank there. A gate is $E(JD_L(v)M1^h,R_b)$. The prefix before the header consists of the remaining blank padding back to −16. The formal list arguments reverse the left word.

1. [Start.lean](Start.lean) evaluates 821 transitions directly. At head 29, the machine is at $E(JD_3(7)M11D_6(63),R_0)$ with the header starting at −10. Draining 63 costs 27,144 and gives the stated initial gate.
2. [Borrow.lean](Borrow.lean) moves one left-hand 1 across the E boundary in three transitions. A low zero digit costs nine on the way out and three back, and the first low set digit costs four to flip. This gives $4+12v_2(v)$ to decrement a positive $v$ and enter C. From $C(P,11100\,1^{3j})$ the turnaround costs $11+3j+4+3(3j+2)+11=32+12j$, returning to $E(P,R_j)$. A complete decrement with old tail index $b$ therefore costs $48+12b+12v_2(v)$. It increases $b$ by one. Since a decrement changes popcount by $v_2(v)-1$, the sum of borrow lengths down to zero is $v-p$. Summing gives $6v(v+2b+9)-12p$. The zero case has no steps. Applied to $v=g(b)$ at tail index 0 this is $K(b)$.
3. [Panel.lean](Panel.lean) first packs $b$ all-one triples in $3b$ moves and turns round at the blank right boundary in 32. The resulting full counter drains in $K(b)$. Opening a gate removes $h$ ones and the marker in $3h+17$. For $v>0$ the decrement above, then $5+(h+3)+2$ moves and the packed tail give $63+4h+3b+K(b)+12v_2(v)$. The width stays fixed, $h$ increases by $3b+5$, and the new tail index is $g(b)$. Summing the deferred outer borrows gives exactly $12(v-p)$.
4. [Exit.lean](Exit.lean) handles $v=0$. After opening the gate, sweep $3L$ ones in $9L$ steps. The 24-step left turn uses exactly two more blank cells and relocates the header two cells left. Pack $L+2$ triples, use the six-step short turn, then pack $a$ triples. This totals $12L+12a+3r+53$. The new prefix $Q=JD^{L+1}UD^a$ encodes the reset word. For $r=1$ the nine-step return and the packed tail give the reset cost above. For $r=0$ the seven-step end includes B1 writing 1 over 1 and moving right into Z. The printed word is $Q\,10010111\,1^{3b+2}$. Its three parts contain $L+a+9,5,3b+2$ ones. These give the claimed $N$.
5. [Witness.lean](Witness.lean) proves the branches. At exhaustion, $h\equiv2+2v\pmod3$. The first value 7 gives residue 1. The initial $h=20$ stays even as every $b$ is odd, forcing $a$ odd. The new width $a+5$ is even and $31\cdot 2^a-1\equiv1\pmod3$. After the second reset the factor $2^{L+2}-1$ is divisible by 3, giving the last value residue 2 and hence $r=0$. The unused $r=2$ branch is unnecessary.
6. [Reach.lean](Reach.lean) checks the absolute endpoints. The represented width never shrinks. Every step's source head is strictly inside the width represented **after** that step. At the final frame the left length is $3(L+a)+20$ and the right length is $3b+2$. The outermost bits of both lists are 1. Both cells had to be read and written from blank, and unit motions visit every intervening cell. This proves the exact interval, including exclusion of any extra blank excursion.

## 3. Antihydra certificate

### A different decomposition with signed motion

Use $x_0=8,\ x_{i+1}=x_i+\lfloor x_i/2\rfloor$. Let $E_n$ be the number of even $x_i$ with $i<n$, $O_n=n-E_n$, and $D_n=3E_n-n$. Define $P(a,b)=1^a0\,1^b[E0]$ with zeros elsewhere. Let $t_0=11$. If $D_i\ge0$ for $i\le n$, the literal machine reaches

$$
 P(D_n,x_n-4)\text{ at time }t_n,\qquad \text{head } x_n-7-n .
$$

Let $u=\lfloor x_n/2\rfloor$, $a=D_n$. Add the following to $t_n$ for the attempted round.

| Condition | Elapsed transitions | Result |
|---|---:|---|
| even $x_n$ | $3u^2+2a-1$ | advance to $D_n+2$ |
| odd $x_n$, $a>0$ | $3u^2-7$ | advance to $D_n-1$ |
| odd $x_n$, $a=0$ | $3u^2-3u-6$ | enter Z on the last transition |

If $D_{n+1}<0$ for the first time, the machine is in F scanning 0 at $-n-5$ one move before $t_{n+1}$. At halt the head is $-n-5+\delta$ for $\delta=-1,+1$ according to direction. The population is $x_{n+1}-5+w$ for final write $w\in\{0,1\}$. All four choices have the same first time. This is the operational meaning of `---` when a halt is counted as a transition. The reference proof chooses `1RZ`.

The displacement proof is in [HydraWalk.lean](HydraWalk.lean), [Walk.lean](Walk.lean) and [HydraOrbit.lean](HydraOrbit.lean). We use state B as the cut between repeated pieces and track both elapsed time and signed displacement. The first 11 transitions put the head at $+1$ in $P(0,4)$. Put $b=x_n-4=2k+2+r,\ r\in\{0,1\}$. From $P(a,b)$ the first nine transitions leave B scanning the last cell of $1^a0\,1^{2k+r}$ with $0\,1^3$ on the right. This moves the head by −3. For a B boundary ending in at least two ones, with $0\,1^j$ to the right, three moves take it to E. The next $2j+9$ consume the pair and give B with $0\,1^{j+3}$ on the right. The net displacement is −2.

Repeating $k$ times from $j=3$ contributes $3k^2+15k$ steps. Now $j=3k+3$. The even exit takes $2a+j+14$, and the successful odd exit takes $8+j$. Each shifts the head by $j+2$. Both exit proofs require $j\ge1$, ensured here. The full shift is $k+2=u-1$. The failed odd exit instead takes two transitions to F, with $110\,1^j$ immediately to its right, then one halting action. Adding the pieces gives the table and the conditional population. Before that move the state is nonhalting. Since Z is absorbing, an earlier halt is impossible. Successful checkpoints have $t_n\ge n$, so if all credits are nonnegative they exclude a halt at every finite time. Conversely the first negative credit forces the failed branch.

### Clock identity and a conditional check on any proposed halt

Only integer arithmetic is needed. Define

$$
 I_n=\sum_{i<n,\ x_i\ {\rm even}}i,\qquad
 C_n=\sum_{i<n,\ x_i\ {\rm even}} D_i,\qquad
 U_n=\sum_{i<n,\ x_i\ {\rm odd}}\lfloor x_i/2\rfloor .
$$

For a safe prefix, [HydraTime.lean](HydraTime.lean) proves

$$
 5t_n+137+20E_n+10I_n+35O_n+6U_n=3x_n^2+15E_n^2 .
$$

Indeed the even cost times five is $3(x_{i+1}^2-x_i^2)+10D_i-5$. For a successful odd test the corresponding expression is $3(x_{i+1}^2-x_i^2)-6\lfloor x_i/2\rfloor-35$. Sum, use $5\cdot11-3\cdot8^2=-137$ and $C_n=3E_n(E_n-1)/2-I_n$. This counts the time with only one square of an orbit value.

On a failed test the time changes by $1-3u$ from the hypothetical successful odd cost. Necessarily $n=3E_n,\ D_n=0$. Put $S=x_{n+1}-4=3u-3$, the population if F0 writes 1, and $T=t_{n+1}$. Substitution gives

$$
 5T+134+25n+6U_{n+1}=3S^2+19S+10C_n .
$$

An additional necessary condition follows for **either direction** when the final write is 1. The conditional time check is

$$
 \boxed{3S^2+13S<5T<3S^2+15S.}
$$

Here $T$ and $S$ refer only to a hypothetical halt of Antihydra. If F0 writes 0 instead, add 1 to its final population to obtain the $S$ in this check.

To prove the inequalities, first exclude $n<21$ by using $n=3E_n$ and checking $D_{n+1}$ at $n=0,3,6,\ldots,18$. Put $e=E_n\ge7$. The sum of the $e$ even-test increments is at least the sum of the first $e$ increments because $x_i$ is nondecreasing. Thus $U_{n+1}+x_e\le S+4$. Induction from $x_7=135$ gives $x_e\ge 27+13e$. Substitution into the stopped identity yields
$5T-(3S^2+13S)\ge 6x_e-158-75e+10C_n>0$.

The last three tests must all be odd. The last one encounters balance zero, and the two preceding incoming balances can only be 1 and 2, since an even transition adds 2 to a nonnegative value. On these three tests $x-1$ is multiplied by $3/2$ each time. Thus $U_{n+1}\ge(1-8/27)(S+3)$. Also $10C_n\le15e^2$, and $S\ge8n^2$ by induction from $n=12$ using $x_{13}=1531$. Hence $10C_n\le 5S/24$. In the stopped identity the coefficient of $S$ beyond $3S^2$ is bounded above by $19-38/9+5/24<15$. This proves the check. [H.physical_band](HydraBand.lean) proves this directly from first halt and the physical population, without a conjecture about the orbit.

### Recovering one physical output from the other

[CompareScores.lean](CompareScores.lean) checks two consequences. Let $T_A$ denote a hypothetical Antihydra first halt and $S_w$ its actual population for write $w$. Put $S=S_w+1-w$. The strict band gives

$$
 (6S+13)^2<60T_A+169<(6S+15)^2.
$$

So $S=\lfloor(\operatorname{isqrt}(60T_A+169)-13)/6\rfloor$. The kernel proof `H.recover` accepts any integer square root certified by its two defining inequalities. This recovers the adjusted score from time alone. Also the last three odd tests give $8(S+3)=27(x_{n-2}-1)$, so the adjusted $S$ must be 24 modulo 27. This congruence is a direct corollary in prose.

**If $T_A\ge T$ for the champion time $T$, then $S_w>N$, even if F0 writes zero.** For a proof, use $g(b)\ge64b$ for $b\ge63$, by induction. At the start of the champion's first phase $L\le b,\ h\le b,\ b\ge63,\ v>0$. After any positive number of counter updates with final tail $B$, final height $h'$ and elapsed time $t'$, the following hold.

$$
 B\ge63,\qquad 10(L+\lfloor h'/3\rfloor+17)\le B,\qquad 6B^2\le t'.
$$

Indeed one update gives $h'\le4b+5$ and $B=g(b)\ge64b$, and the inner drain alone costs $6B(B+9)-12b$. Induct from the next input, which again has width and height at most the new tail. A reset also preserves the starting assumptions by its explicit word and new tail $g(B)$. Thus at the end $10(N+1)\le31B$ and $T\ge6B^2$. Squaring and using $B\ge63$ gives

$$
 3(N+1)^2+15(N+1)<5T.
$$

If $S_w\le N$, the Antihydra bound would give $5T_A<3S^2+15S\le3(N+1)^2+15(N+1)<5T$, a contradiction. `Window.comparison` proves the implication for all four completions, without a premise about optimality.

## 4. Falsification and prior work

* The original research brief suggested accelerating a run of odd values using $v_2(y+1)$. This fails at $y=27$. It predicts two odds ending at 62. The actual trajectory here is $27\to40\to60$. The identity $x'-1=3(x-1)/2$ on odds gives $v_2(y-1)$ and the outside plus sign. The supplied [Antihydra.lean](../../dynamics/Antihydra.lean) already contains the correction. For an odd run of length $k$, let $v=x-1,\ z=(3/2)^k v$. Its successful cost is $3(z^2-v^2)/5-7k$. For an even run use $v=x$, with cost $3(z^2-v^2)/5+(2a-1)k+2k(k-1)$. These follow by summing geometric series. The code stops inside an overlong odd run and corrects the last cost.
* The [pinned DeepMind Antihydra file](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_HHH0RA.lean#L16-L18) describes **11** steps to its F pattern $P(0,3,1)$. The E pattern in the reference file is correct at step 11, at position 1 with ones on −3 through 0. The F pattern is at **12**, at position 0 with ones on −3 through 1. See `startup_coordinates`. The [formal startup lemma](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_HHH0RA.lean#L548-L554) asserts reachability without a time index, so that observation concerns the comments.
* I reviewed snapshots of [BusyCoq pull requests](https://github.com/ccz181078/busycoq/pulls?q=is%3Apr+sort%3Acreated-desc) through #151 and the [pinned DeepMind tree](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6). Relevant prior work includes [BusyCoq #1](https://github.com/ccz181078/busycoq/pull/1), [BusyCoq #65](https://github.com/ccz181078/busycoq/pull/65) and the [bbchallenge problem statement](https://bbchallenge.org/antihydra). The champion lower bound and Antihydra reduction are existing results. The audit contributes a separate check of the literal executions and their coordinates and additional conditional arithmetic identities. No claim of historical priority, new record or new holdout classification is made.
* The B-boundary exits in the new proof cannot be extended to $j=0$. There B would test a blank in the final short return. Restricting those two lemmas to $j=t+1$ with natural $t$ covers every actual use. Tests cover $k=0$, fixed tail sizes 0 and 1, empty words, leading zeroes, every borrow depth in the finite ranges and all four halting writes and directions. The reference champion proof has no applicable zero-counter rule for remainder 2 in this reduction. The branch proof is required to exclude it.

## 5. Finite checks and reproducible arithmetic

The [C++ interpreter](literal.cpp) uses signed absolute positions, one byte per cell and no accelerated transitions. Its finite buffer is guarded on both sides. [audit.py](audit.py) checks all reported nonzero support (including internal zeros), head, state and time at predicted configurations. The interpreter reports the actual halt time when asked for a later checkpoint. No machine exceeded a buffer or time limit. The test starts with one- through five-state regression tables, with respective transition counts 1, 6, 21, 107 and 47,176,870, and populations 1, 4, 5, 13 and 4,098. These are populations of the particular time witnesses. See the [three-state](https://wiki.bbchallenge.org/wiki/BB%283%29), [four-state](https://wiki.bbchallenge.org/wiki/BB%284%29) and [five-state](https://wiki.bbchallenge.org/wiki/5-state_busy_beaver_winner) tables.

| Test | Checked result |
|---|---|
| Champion from blank | 139 checkpoints up to time **403,123,837**, head 223, 24,684 ones. The 63-bit inner countdown opens at 28,297 and the last sample follows 8,192 decrements. |
| Other champion inputs | 3,600 positive increments, 441 resets, 441 terminal branches, 11,050 inner-counter samples and 172 complete countdowns. Prehalt B1 and attempted posthalt samples explicitly tested. |
| Antihydra from blank | At step 10,000,000 the independent trace matches the project checkpoint. State A, head 2,824, extrema −31 and 4,402, population 4,431, last left/right expansions 7,111,045 and 9,995,696, rule mask 3,071. Round 20 is at **410,311,144**, $x=26,151,\ D=16$, head 26,124, 26,163 ones. |
| Other Antihydra inputs | 950 successful rounds, 200 failures including all four F0 completions, 900 strips. Prehalt F0 and attempted posthalt samples explicitly tested. |
| Single-instruction substitutions | All 648 detected. On each table, for each of the 12 entries, tried all 27 other actions (write, direction, state including Z). A separate Python set-of-cells trace chooses the first use and expected result. Each halt slot uses a constructed gate. |
| Arithmetic only | 16,023 synthetic prefix checks and three exact time calculations through 16,384 rounds for 8. The latter give $D=8,144$, a 9,588-bit orbit value and a 19,174-bit clock. Hashes in `arithmetic.json` use minimal unsigned big-endian bytes. |

Together the tests make **7,639 requests** for **20,134 samples** and execute **925,935,507** individual transitions. These totals include calibration tables and deliberately altered machines. They do not represent one continuous run.

The exact integer sample formula for $j$ successive inner decrements from value $v$ and tail index $b$ is

$$
 12\left((4+b)j+j(j-1)/2+\sum_{k\ge1}(\lfloor v/2^k\rfloor-\lfloor(v-j)/2^k\rfloor)\right).
$$

It counts multiples of each power of two in $(v-j,v]$, providing an alternative to binary population accounting. The blank runs use all but the eventual halt rule of each machine. The added inputs reaching those rules test the transitions without assuming those exact inputs are reachable from blank.

### Independent residues for the champion

[arithmetic.py](arithmetic.py) evaluates the step formulas as affine maps, keeping the phase width, counter, popcount and a changing modulus. A triple $(p,u,v)$ means
$(h,t)\mapsto(h+p,t+uh+v)$. Composition with $(q,s,w)$ adds $sp$ to the constant time term as well as adding the entries. A positive outer step uses

$$
 (3b+5,\,4,\,63+3b+48g+6g(g-1)+12(g-b)),\quad g=2^b-1,
$$

and charges all outer borrows together afterward. The final digits were computed without expanding an enormous power.

* For output modulus $m$ the algorithm begins with $M=27m$, dropping a factor 3 after each division by 3. This makes both the remainder and quotient modulo $M/3$ exact. All moduli used have the property $\varphi(p^j)\mid M$ for every odd prime-power component $p^j$, checked using the given factorizations and preserved on dropping the reserved threes. Thus for each exponent at least $v_2(M)$, using its residue plus $M$ gives the right power of two. The binary component vanishes and the odd components agree by Euler's theorem. The small first exponent 63 and first factor 31 are handled directly. Every later large exponent is at least $2^{63}-1$ by monotonicity and the first phase's height increments.
* When $g(b)\equiv b\pmod M$, the power calculation is deterministic modulo $M$ and remains fixed. Binary composition powers the constant map for the rest of that phase. Its $M$-th power is the identity modulo $M$, since the quadratic correction is $4p\,M(M-1)/2$. This is also tested. The first seven iterations always run explicitly. Each later true countdown exceeds the 10,000-step search cap because $a_0\ge2^{63}-1$, $v_1=31\cdot 2^{a_0}-1$, and the second reset already has width at least $a_0$. The cap would raise an error on failure to find a fixed point.
* Separate moduli include $10^{100}$, a composite with primes through 97 and a common lift containing $2^{512}$ and $5^{128}$. Reducing the common lift gives matching counters, quotients, head, tail, score and time. The low 512 bits satisfy the congruences in [ChampionBits.lean](../../champion/ChampionBits.lean). [compare.py](compare.py) matches the independently computed time and score against private copies of all three supplied Python implementations at 1, 2, 3, 6, 8, 16, 20, 32, 64 and 100 decimal places.

| Quantity | Last 20 decimal digits |
|---|---:|
| First halt time | `30729390191074641105` |
| Population | `18545775832646112690` |
| Head coordinate | `00284549802219274483` |

These decimal suffixes are ordinary arbitrary-precision computational checks. The exact symbolic results and coordinates use the kernel proofs above.

There is a further offset check. Set $q=2^{63}-1$. The first positive update gives tail $q$ and the next gives $2^q-1$. Subsequent updates and resets apply $g$ to an input at least $q$, so the final $b\equiv-1\pmod{2^q}$. The supplied `bitCongruences` gives $3N\equiv3q+281$. The identities $H=3N-9b-44$ and $R=H+3b+1$ then give

$$
 H\equiv3q+246,\quad R\equiv3q+244,\quad R+17\equiv3q+261\pmod {2^q}.
$$

These last three congruences are simple corollaries derived here in prose. I checked them against the low 512 bits of the independent mixed-modulus calculation.

## 6. Scope and continuation

The literal witness and its accounting need no extrapolation. The outstanding question for the Antihydra row is precisely whether $3E_n\ge n$ for every $n$ at seed 8. No finite run, cost identity or conditional time bound here resolves it. Classification of other tables, symmetry coverage and an upper bound for all six-state machines remain outside this audit. The verified score and time of the exhibited machine must not be substituted for the maxima.

A candidate Antihydra counterexample can now be checked independently at the first failure using `H.first`, `H.stopped` and `H.physical_band`. The standalone `Window.comparison` states the time and score implication using `Tally` and `Total`. A proposed all-prefix proof plugs directly into `H.criterion`. For the champion, downstream work can import `Reach` for the exact interval, or `Agreement` for the bridge to the reference theorem. If either reference proof changes, compare source hashes in the new run of `./build.sh` and rerun `./check.sh`.
