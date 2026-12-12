# Team C • Late halters

The one-based line numbers refer to [mxdys’s 515-machine snapshot](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt) of 29 November 2026, as listed in the [bbchallenge holdouts index](https://wiki.bbchallenge.org/wiki/Holdouts_lists). Its SHA-256 is `7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca`. The literal machine IDs below are authoritative.

## Result

**Neither blank-tape orbit has been classified.** No genuine halt found in the searches below. Two timed reductions and the two blank-tape equivalences pass Lean 4.19.0 with Std. There are also four mathematical restrictions developed in this investigation, with written proofs distinct from the Lean results.

1. [Sparse gate parameters](INVERSE.md). A count of backward histories shows that on **each** machine the set of possible gate parameters with even logarithmically long histories, allowing arbitrary starts in the stated domain, has upper Banach density zero. The proof uses no independence assumptions and gives an explicit O(1/log log d) bound on the survival fraction at depth d. At modulus 2^24 only 1,932,878 classes survive on 447 and 1,167,028 on 32, out of 16,777,216 each. The finite filters concern n as defined in that note.
2. [Obstruction on 447](OBSTRUCTION.md). Halting pairs occur in every open cone in every compatible integer residue class, while an infinite orbit must have infinitely many limiting directions. No finite Boolean combination of polynomial sign tests and fixed congruences can give a safety invariant for this orbit. This adapts the coordinator's two-counter method. A parity argument rules out tracking any rational cycle of the tent map.
3. [Obstruction on 32](PACKING.md). [RAYS32.md](RAYS32.md) reduces the analogous safety question on 32 to translated arithmetic rays. A finite count of direction and offset residues, weighted by length gains, now **excludes translated families at every period**. Consequently the same polynomial-sign and congruence obstruction holds on 32. A separate checker evaluated 62,615 thresholds in 214 denominator intervals. This is a computer-assisted mathematical proof outside Lean.
4. [Exponential word growth](ENTROPY.md). If either run is infinite, its return sequence must contain exponentially many recurring words. The lower bounds at length n are 2^(n/4) even for the binary branch choice on 447 and 2^(n/2) for the affine labels on 32. This rules out any finite automaton computing those choices from the return index. On 447 the set of limiting tape proportions must have Hausdorff dimension at least 1/4. The argument uses the expansion of integer triangle areas and the exclusions of translated families.

[Modular.lean](Modular.lean) additionally proves the universal congruence sublemmas for the two obstructions. [Packing.lean](Packing.lean) verifies the final numerator-count contradiction on 447 and several steps on 32, including the inequality for arbitrary potentials. [Area.lean](Area.lean) checks the collinearity step in the word-growth proof for traces of integer affine relations. [Block proofs](BLOCKS.md) cover both multi-return jumps, residue compression, and the exact fallback guards.

The reports do not determine BB(6) or Σ(6), give a new record, or remove a holdout. The exact remaining question is whether either specified orbit hits its gate even once. The sparseness of the candidates and the limits of these nonhalting proof methods leave both outcomes possible.

## Search checkpoint

The [saved checkpoints](checkpoints.tsv) give completed **grouped returns**. Each row contains the search key, tag, line, completed returns, a or m, b and k (zero on 447). A GATE row would require replay. The first 70 billion returns of 32 were done separately by [search.cpp](search.cpp) and [skew.cpp](skew.cpp). The rows labelled `search32` and `overlap32` agree every 10 billion. The `fold` rows use [fold.cpp](fold.cpp) through 3 trillion returns and [paired.cpp](paired.cpp) thereafter. The latter composes two 12-return records for a 24-return jump. Both methods gave the same endpoint after the 100 billion returns from 2.9 to 3 trillion. The long runs use exact integer arithmetic in C++. Lean verifies the return rules. The long loops themselves have not been evaluated inside Lean.

| Line | Authoritative ID | Completed returns | Parameters in math order |
|---|---|---:|---|
| 447 | `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | 3,800,000,000,000 | A(8758803125563,107864818967) |
| 32 | `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | 1,020,000,000,000 | C(1693865854930,1,346133310115) |

From these two endpoints the [raw-step lower bound](PREFIX.md) gives respectively at least **25256446775484669055226117679261246** and **172134095101168348561896267463200** transitions without halting. The calculation needs no assumptions about how typical the observed sizes are. Recalculate for the published rows with `python3 -B prefix_bound.py`. These are bounds on executed prefixes, without any requirement that the machines eventually halt.

## Raw semantics and proof boundary

The symbol immediately after a state letter is scanned. Zero tails extend in both directions. A printed halt is completed by 1RZ to count the last step and specify a score. Any other immediate halting action has the same time. [Timed.lean](Timed.lean) defines both transition tables, tape halves indexed by natural numbers, and an absorbing Z. The rule proofs reduce bounded turns by definitional equality and prove all variable sweeps by induction. A live endpoint guarantees no earlier halt by absorption. Each terminal theorem proves the exact first transition into Z, including the resulting tape. [Bridge.lean](Bridge.lean) gives the two total option-valued maps, proves the exceptional cases exhaustive, and proves blank-tape halting iff a finite sequence of successful returns ends at a gate. Its forward implication uses strong induction on an alleged remaining raw halt time, and the converse composes finite runs. The two equivalences depend on propext and Quot.sound. The two gate tests and the two congruence proofs additionally use Classical.choice. See the [axiom reports](CHECKS.md). The files have no proof holes. The integer head displacements below and in [timed.py](timed.py) are tracked separately. Lean represents positions relative to the head.

### 447

Use A(a,b) = 1^a A> 1^(b+1), with a=2k+1 odd. The blank tape reaches A(1,0) in 7 steps at position −1. In Bridge.lean the state is (k,b). Write

    H(y,t) = 2(y+t)+5 + 4yt+2t²+12t
    Q(k)   = H(0,k)+4 = 2k²+14k+9.

| Condition | Next A or halt | Raw cost | Head shift |
|---|---|---|---|
| b=0 | (3,a+1) | a+13 | 1−a |
| 0<b<a | (4t+7,2y+2e) | H(y+1,t) + 2y+9 + 2+2e + 2y+2e+4(2t+2)+8 | 4t+5−a |
| b=a | (4k+1,0) | Q(k) | a−2 |
| b=a+1 | (4k+7,0) | Q(k)+8k+23 | a+3 |
| b=a+2 | **halt** | Q(k)+8 | a+4 |
| b=a+3 | (4k+5,0) | Q(k)+10 | a+2 |
| b≥a+4 | (4k+7,b−a−4) | Q(k)+12 | a+4 |

For the second row b=2t+1+e with e in {0,1}, y=k−t−1≥0. The gate writes a final tape 1^(4k+4) 0 11 with 4k+6 ones. Before the final move D scans zero. A gate's only possible immediate predecessor is a regular high branch with b=3a+11, by solving the last row. Low rows give even right counts and the other rows give zero.

**Derivation.** Introduce Y(x,y,z)=1^x 0 C> (01)^(y+1) 0 1^z. For b>0 entry into Y(0,k,b−1) takes 2k+5. The cycle Y(x,y+1,z+2) to Y(x+4,y,z) costs 4y+14. After entry and t cycles with remaining middle count y the total is H(y,t). If y is exhausted first, four more steps reach 1^(4k+1) A> 100 1^(b−a), and the last five rows follow by bounded turns and one return sweep. If the right side runs out first, the half-cycle costs 2y+9. The final turn takes 2+2e and the C return costs 2y+2e+4(2t+2)+8. The b=0 case directly enters a C return. See the M447 lemmas in Timed.lean for the individual turns, the zero-padding equations and the inductive sums.

### 32

Use C(m,k,b) = 1^m (10)^k C> 1^b. The blank tape reaches C(0,0,2) in 2 steps at position 0. First take t=min(floor(m/3),b) inner steps

    (m,k,b) → (m−3,k+2,b−1),   raw cost 6k+9,   shift +1.

Each uses m≥3 and b≥1. Together they cost 6t(k+t)+3t and move the head by t. Relabel the resulting triple as (m,k,b) and apply one row below. This entire operation is one grouped return.

| Condition after sweep | Next C or halt | Raw cost | Head shift |
|---|---|---|---|
| b=0 | (m+1,0,2k+2) | 4k+3 | 1−2k |
| m=1,k=0,b≥1 | (0,0,b+2) | 4 | −2 |
| m=2,k=0,b=1 | (0,1,0) | 8 | 2 |
| m=2,k=0,b≥2 | **halt** | 8 | 2 |
| m=2,k=1,b≥1 | (0,1,b) | 10 | 0 |
| remaining b=1 | (x+1,0,2) | 4k+c | 1 |
| remaining b≥2 | (x,1,b−2) | 4k+c+1 | 2 |

Here x=2k+2+2[m=1] and c takes the values 7,33,17 for m=0,1,2. The gate already holds before the sweep iff m=2,k=0,b≥2. F scans one after 7 steps. The final tape has exactly b ones. A grouped return lands on this gate iff its **input** has m=3b+1, because only an exhausted right count can produce a left count of two with k=0. The resulting b is then 4 times the old b plus twice the old k plus two.

**Derivation.** The C sweep left across k pairs takes 2k transitions. With m≥3 there are five turnaround transitions followed by a C sweep right costing 4(k+1). With b=0 the initial three moves instead lead to a 4k return. In the other regular cases the three left-edge turns after the 2k sweep take 1,25,11 moves respectively to reach D on a sequence of 01 pairs. D's turnaround and the A sweep contribute 2j+4 steps with j=k,k+1,k respectively. The endpoint then costs two or three moves depending on the remaining b. In particular m=1,k≥1 makes a long detour, verified in M32.turn1. The four short cases are explicit in M32.one0, two01, gate and two10.

## Reproduction

Run in this directory. Dependencies are Python 3.9 or later with the standard library, Clang or GCC with C++17 and unsigned 128-bit integers, a POSIX shell and Lean 4.19.0 with Std. Set `CXX` or `LEAN` to select another executable. Run Python with assertions enabled. The snapshot comparison is automatic in the full research checkout. In a standalone copy, give `verify.py` the optional argument `--snapshot BB6_holdouts_515.txt` to require a copy of the file linked above. Without the snapshot the tests run using the two literal IDs.

```sh
sh checklean
sh build.sh
python3 -B verify.py
.build/blocks_test
.build/paired --test
.build/sieve 447 24 | cmp - sieve447.txt
.build/sieve 32 12 | cmp - sieve32.txt
python3 -B inverse.py
python3 -B bound.py
.build/rays32 24 | cmp - rays24.txt
.build/small32
python3 -B pack32.py
python3 -B audit32.py
python3 -B words.py
python3 -B timed.py 447 1000000
python3 -B timed.py 32 1000000
python3 -B prefix_bound.py
```

Raw-tape tests cover 9,684 configurations including 73 deliberately halting inputs. From blank, 190 grouped returns on 32 agree at time 1,642,986, head 116, and 220 on 447 at time 2,265,779, head −211. One million returns take respectively 166,630,464,016,601,100 and 151,549,172,519,859,749 transitions by the timed maps. C++ table tests exercise every record and all positions of a forced internal gate against the direct map. Deliberately placed gates are positive controls only.

[Check output](CHECKS.md) also records independent forward checks of all surviving inverse edges at two representatives of each class through depths 12 and 6 and the exact finite-bound calculation. See [sieve447.txt](sieve447.txt), [sieve32.txt](sieve32.txt) and [rays24.txt](rays24.txt) for the reference tables. The other direction checks and the generated integer certificate are explained in [PACKING.md](PACKING.md#7-reproduction-and-numerical-boundary).

The preceding commands check the small runs and internal consistency of the saved checkpoints. To **recompute** all four long runs from blank, compare every published row and verify the resume point in order, use `nice -n 12 python3 -B prefix_bound.py --replay`. This can take many hours. Replay uses fold.cpp on the whole line 447 prefix so it checks later paired.cpp checkpoints with a different block size. The individual commands below give the full search targets. A target beyond the table is pending. The number after the target is the output stride. Use smaller targets and strides for quick trials. The optional final arguments give an existing checkpoint in log order. For 447 supply the number of returns, a and b. For 32 supply the number of returns, m, b and k. Only use a checkpoint verified from blank to claim a longer prefix from blank.

```sh
nice -n 12 .build/fold 3000000000000 100000000000 > fold.log
nice -n 12 .build/paired 3000000000000 100000000000 2900000000000 6049201176067 717467679947
nice -n 12 .build/paired 32000000000000 100000000000 3000000000000 6075151099835 924850750795 >> fold.log
nice -n 12 .build/search 32 70000000000 10000000000 > search32.log
nice -n 12 .build/skew 70000000000 10000000000 > overlap32.log
nice -n 12 .build/skew 8000000000000 50000000000 70000000000 41448708804 98551159798 1 > skew.log
python3 -B prefix_bound.py --collect > new-checkpoints.tsv
```

The last command discards the non-reproducible CPU time column and checks the overlap. It does not modify the published checkpoint file.

## Prior work and distinct contributions

The untimed reductions predate this investigation. See [DeepMind 447](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RF_0LC0RF_1RD1LC_HHH0LE_0RC1LF_1RA0LE.lean), [DeepMind 32](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RCHHH.lean), and the [wiki analysis for 447](https://wiki.bbchallenge.org/wiki/1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE). The cited Lean files are sources for the checkpoint choices and untimed transitions. Our standalone proof does not import them.

The [BusyCoq BB6 snapshot](https://github.com/ccz181078/busycoq/tree/b1156eacb98f0459a08bc48fb7f4505cd5a46afb/verify) includes CubicCap.v WF17 for 32 and equivalent-machine comparisons Eqv_v2.v TM302 and Eqv_v3.v TM416. In CubicCapHalt.v the nearby halting machine tm37 has **1RE** on E0, while 32 has **0RE**. These are different tables. The checked recent BusyCoq PR metadata through 151 and DeepMind through 102 did not reveal a resolution of either target. [The bbchallenge tracker](https://docs.google.com/spreadsheets/d/1mMp8bAcTFT91j7azn72liX8NSTwc2E_ozKnOGTfRCfw/edit?gid=1330361301) mentions a 2.8×10^13 rule-step search on 447 whose unit is not identified with the present returns. No priority claim or runtime comparison follows. Our contributions here are the costed and grouped verification, the block searches and the restrictions above.

The half-tape representation draws on the project’s Antihydra proof. The modular proof adapts the project’s `Vertical.lean` list argument. [OBSTRUCTION.md](OBSTRUCTION.md) credits the related analysis of lines 446 and 468. [RAYS32.md](RAYS32.md) gives the additional offset analysis needed on 32. The finite enumerations and the infinite arguments have separate proof obligations.
