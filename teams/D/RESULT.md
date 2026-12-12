# Shift-overflow counters on lines 144 and 400

**Line 400 never halts from the blank tape.** Lean 4.19.0 checked `D400.nonhalting` against the raw transition table. The proof uses an integer value that increases by exactly one at each ordinary carry, even through arbitrarily many separators. A second value bounds when the displaced bit returns to alignment.

Line 144 has a verified single-return theorem and a conditional recurrence based on two integer tests. Its blank-tape classification remains open here.

| Line in the [515 snapshot](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt) | Machine | Only halt | Result |
|---|---|---|---|
| 400 | `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` | E on 0 | Nonhalting |
| 144 | `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | B on 1 | Partial |

## Reproduction

Use Lean 4.19.0 with Std. From this directory run the following commands. A local project wrapper can substitute for `lean -j1` when several proofs share a machine.

```sh
lean -j1 -o Safe400.olean Safe400.lean
LEAN_PATH=. lean -j1 -o Potential400.olean Potential400.lean
LEAN_PATH=. lean -j1 Audit400.lean
sh check144.sh
```

[check400.sh](check400.sh) performs a clean build for line 400 in a temporary subdirectory. The axiom reports for the nonhalting proof list only `propext`, `Classical.choice` and `Quot.sound`. There are no extra axioms, admissions, native-computation proofs or external certificates. The three files for 400 and the four files for 144 use no simulation as a premise.

[checks.py](checks.py) exercises both raw machines and tests the numerical formulas on small inputs. [renewal400.py](renewal400.py) computes entire induction cycles directly on compressed counters. They use Python 3.9 or later and the standard library. Keep assertions enabled.

```sh
python3 checks.py
python3 renewal400.py 100
python3 test144.py
python3 accelerate144.py 14
```

## Line 400

The [mathematical proof](Classification400.md) gives the full argument in seven sections. [Safe400.lean](Safe400.lean) defines the two infinite half-tapes, proves the return rules and verifies entry from the blank tape. [Potential400.lean](Potential400.lean) proves the arithmetic estimates and the invariant. [Audit400.lean](Audit400.lean) independently defines an integer-indexed tape and a printed table, then proves a step-for-step correspondence with the two-half-tape model. All words below are nearest symbol first and padded with zeros.

Write a = 01, d = 0111, e = 1111, Z = aa, and S_k = a^(2k+2) d for k ≥ 0. A normal word W consists of d, e and S_k letters followed by Z^l for some l ≥ 1. C(U) scans a blank in state C with blank tape on the left and U immediately to the right. The invariant holds at C(a^(2h) d W) for h ≥ 1. Put b = 2^(h−1) and define

    A(Z) = 1,     A(Z^l) = 0 for l > 1
    A(dW) = 2 A(W) + 1
    A(eW) = 2 A(W)
    A(S_k W) = floor(A(W) / 2^k).

The invariant requires **b−1 ≤ A(W) < 3b**. At zero W must be a pair word preceded by at most two e letters. A pair word begins with a separator S_k or is a terminal Z^l with l ≥ 2. The short-prefix restriction matters. For example, h = 1 and W = e^5 S_1 Z satisfy the value bounds alone, yet the first batch of eight shifted carries would be too short for the collision at index 23.

| Lean result | Contribution |
|---|---|
| `blankSeed`, `seedInvariant` | The blank machine reaches C(a^8 d S_1 d^4 Z) with b = 8 and A(W) = 15. |
| `plusValue`, `plusMark` | The ordinary and one-bit-displaced values both increase by one under their respective carry rules. |
| `clearInvariant` | The first shift consumes every resulting leading separator and reaches C(a^m d M) with a marked suffix M and explicit numerical bounds. |
| `measure`, `contactUnique` | The first j shifted carries succeed. The next local excursion returns C with a pair word. This index and word are unique. |
| `reserve` | 8j ≤ 7·2^ceil(m/2), so the collision fits within the available batch. The estimate also bounds the resulting word. |
| `splitAtPower`, `foldExit`, `budgetBounds` | The binary digits of j determine the return operations. Their composition restores the invariant, including the zero-value clause. |
| `recurrence`, `forever`, `nonhalting` | Each cycle takes a positive finite number of raw steps. There are arbitrarily late nonhalting configurations. An absorbing halt therefore never occurs. |
| `Audit400.tableID`, `Audit400.simulate`, `Audit400.classification` | The table prints as the snapshot ID. On a tape indexed by the integers, execution from cell zero on the all-zero tape never enters the halt. |

The checked conclusion is `∀ k, ¬halted (run k (Cfg.R State.A blank blank))`. The proof excludes halting even during the intervening excursions. This removes one candidate from the halting set. It gives no new numerical bound on BB(6).

## Line 144

[Safe144.lean](Safe144.lean) uses a different counter. Here X = 1111, Y = 0001 and Z = 0000. An ordinary word is a concatenation of Z and blocks Y X^k with k ≥ 0, optionally followed by one final 1 immediately after a Y X^k. The empty word is allowed.

**D144.singleShift.** Let U be any concatenation of X, Y and Z, let b be either bit and T an ordinary word. Starting in D on 111 U b T, with arbitrary left tape, the machine reaches the adjacent cell on the left in E or A after a positive finite number of steps without halting. The E answer has some right word V. The A answer has 00V. Either answer can discharge any finite sequence of continuation operations P and Q.

For clarity, f denotes the local excursion from D and E(V), A(V) denote these two answers. Processing an earlier 11 prefix sends E(V) to A(V) and sends A(V) to Q f(V). This defines P. The other operation Q prefixes X to V in the E case and Z to V in the A case. The Lean proof defines a set of answers closed under both operations, and proves membership by constructing families of counter words whose carries stay in the same family or yield an already closed answer. Binary carry propagation doubles with each extra X. Induction on separator depth then proves the one-bit insertion result.

**D144.safeEra.** Write J(w) for D scanning the first bit of w, with a single adjacent 1 on the left and blanks farther left. Blank reaches J(11111) after nine steps. For every k ≥ 0 and ordinary T, J(1^(2k+4) T) reaches some J(w′) in a finite positive number of nonhalting steps. An E(V) exit gives w′ = 11V and an A(V) exit gives w′ = 11111V. Lean reports only `propext` and `Quot.sound` for both named results.

**Limit of the single-return theorem.** The successor need not satisfy this input grammar. For example J(1^10 Z Y) returns to J(1^5 Z 1^15). The proof gives no closure under successive displacements. Dropping the grammar altogether also fails. From D facing 10101 the machine enters its halt after five steps. Both examples are included in the executable checks.

### Conditional recurrence for line 144

The [displacement sweep](Shift144.md) goes further by carrying the displaced bit through the ordinary suffix. [Counter144.lean](Counter144.lean) proves that the ordinary suffix has a value V which increases by one at every carry. [Stack144.lean](Stack144.lean) attaches two capacities (a,e) to the outstanding P and Q operations. Reading from the outermost operation inwards, P sends (a,e) to (2e+1,a) and Q sends it to (floor(a/2),2e). Two local rewrites exist exactly when a ≥ 2 or e ≥ 1 respectively. Each has a proved effect on the raw computation and on a second pair of signed integers.

[Sweep144.lean](Sweep144.lean) proves `D144.sweepRenew`. If the sweep of J(1^(4h+2) T), h ≥ 1, completes with P outermost, the machine reaches J(1^(4h′+2) T′) with h′ ≥ 2 and T′ ordinary after a finite positive time. The proof uses only `propext` and `Quot.sound`. **The remaining gap is to show that sweeps keep succeeding, or handle the cases where these sufficient conditions fail.**

[test144.py](test144.py) independently verifies the epoch 8 configuration from blank in 1,828,818 raw steps. It compares 13,870 grouped stack decrements, 446 grouped returns and 155 small full successors against separate implementations. The successor tests use the raw table. [accelerate144.py](accelerate144.py) performs compressed sweeps from that seed. An unsupported case stops the program without a classification. The optimization and the finite prefix are computational evidence only.

## Provenance and overlap

The machine IDs and one-based numbering come from the [29 November 2026 holdout list](https://wiki.bbchallenge.org/wiki/Holdouts_lists). For background on the family see [Shift overflow counter](https://wiki.bbchallenge.org/wiki/Shift_overflow_counter) and [Shawn Ligocki's account of shift-overflow machines](https://www.sligocki.com/2023/02/05/shift-overflow.html).

The overlap check used the [BusyCoq BB6 tree](https://github.com/ccz181078/busycoq/tree/b1156eacb98f0459a08bc48fb7f4505cd5a46afb), [its pull requests](https://github.com/ccz181078/busycoq/pulls?q=is%3Apr+sort%3Acreated-desc) through number 151, the [DeepMind cryptids tree](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6) and [its pull requests](https://github.com/google-deepmind/cryptids/pulls?q=is%3Apr+sort%3Acreated-desc) through number 102. No exact table matched in the examined verification sources, tree paths or pull-request titles and bodies, including the alternate HHH spelling. This search cannot establish priority or exclude unpublished work. The return calculations and Lean proofs here were developed directly from the two transition tables.
