# Verification record for lines 447 and 32

The [reproduction section](RESULT.md#reproduction) gives the commands. These checks concern the timed rules, the blank-tape equivalences, the modular lemmas and the finite calculations. Neither machine has a halting or nonhalting certificate for its complete blank-tape orbit here.

## Lean 4.19.0 with Std

All five files checked. The first two reports certify the blank-tape equivalences. The next two certify gate recognition. The next two certify congruence results for 447 and 32. The remaining reports cover the integer counting and offset sublemmas in Packing.lean and the determinant calculation in Area.lean. Lean printed the following axiom dependencies.

```text
'Late.M32.classification' depends on axioms: [propext, Quot.sound]
'Late.M447.classification' depends on axioms: [propext, Quot.sound]
'Late.M32.gate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Late.M447.gate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Late.Residues.right447' depends on axioms: [propext, Classical.choice, Quot.sound]
'Late.Residues.right32' depends on axioms: [propext, Classical.choice, Quot.sound]
'Late.Packing.packing' depends on axioms: [propext, Quot.sound]
'Late.Packing.no447' depends on axioms: [propext, Quot.sound]
'Late.Packing.remainders' depends on axioms: [propext, Classical.choice, Quot.sound]
'Late.Packing.secondCollision' depends on axioms: [propext, Classical.choice, Quot.sound]
'Late.Packing.residueL' depends on axioms: [propext, Classical.choice, Quot.sound]
'Late.Packing.spreadL' depends on axioms: [propext, Quot.sound]
'Late.Packing.uniqueNumerator' depends on axioms: [propext, Quot.sound]
'Late.Area.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Late.Area.collinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Late.Area.commonArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'Late.Area.commonScale' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Standalone numerical checks

The portable C++ build and Python checks produced the following output with the [original machine snapshot](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt) available. Tuples use log order, including (m,b,k) on 32. Each deliberately halting input tests the gate logic from a chosen configuration.

```text
Both IDs agree with the pinned 515-machine snapshot.
raw grid tick447 2304 including gates 32
raw grid single32 3740 including gates 15
raw grid tick32 3640 including gates 26
raw blank 32 190 (360, 53, 1) 1642986 116
raw blank 447 220 (135, 418, 0) 2265779 -211
C++ matching 447 1000000 (614503, 1720792, 0) steps 151549172519859749 head -886189
C++ matching 32 1000000 (1616132, 383570, 0) steps 166630464016601100 head 366416
333567 comparisons passed, including 19 forced internal gates (widths 11 and 6)
Paired cells 16777216, both parities, 25 forced gates, 700000 additional comparisons passed
signed exit averages verified through depths 9 and 6
forward-verified inverse tree through depth 12 [447, 12, 4096, 769, 2731, 4096]
forward-verified inverse tree through depth 6 [32, 6, 4096, 508, 2048, 4096]
At n=301, threshold slack = 13770121114385160942104693515392394276609595896432715520373025645353148766382838455532757905799279416529264843754762098559046438342307713529899413609773397712738806665561023917776
maximum h bound and maximizing n,k = (1459946917985001048342137216444578320549925829444663095620701602737114044, 300, 225)
AT 447 1000000 614503 1720792 0 steps 151549172519859749 head -886189
AT 32 1000000 1616132 383570 0 steps 166630464016601100 head 366416
```

The sieve runs agreed byte-for-byte with [447](sieve447.txt) and [32](sieve32.txt). The normalized direction test agreed byte-for-byte with [its period table](rays24.txt). The Python inverse checker reconstructs small positive examples and checks their forward transitions at two different lifts of each residue. The C++ period test also checks every bounded offset directly through period five.

## Completion of the translated-family test on 32

[PACKING.md](PACKING.md) gives the proof and commands. The exhaustive small-denominator calculation produced the following output. The maximum refers to the normalized direction period.

```text
new maximum 2 at 1/13
new maximum 3 at 7/55
new maximum 5 at 1/145
new maximum 6 at 35/803
new maximum 7 at 11/1487
new maximum 8 at 73/3445
new maximum 9 at 359/11387
new maximum 13 at 349/17581
new maximum 16 at 1/37201
q <= 196608, candidates 134217728, cycles 9394, reduced 104, maximum 16
```

The two Python programs for the larger denominators both finished. The second computed the bounds from the first program’s output with a separate implementation. Its output was

```text
Leading-run inequalities passed for n = 52 through 300.
All integer inequalities passed for n = 9 through 51.
Intervals 214 thresholds 62615 explicit potentials 13710
```

The generated JSON file was 897,524 bytes with SHA-256 `35c493cb1a469ca850442b6a9b92c55e9dca010b571ed8faf2b40a55601b8644`. It is regenerated by the commands in the report. The mathematical check depends on the inequalities verified by the checker. Other choices of potentials and interval endpoints can also satisfy those inequalities.

## Affine labels and finite words

The command `python3 -B words.py` produced the following output. All 447 words in the chosen sample were singletons. The sample on 32 contains actual repetitions. Neither finite sample implies any asymptotic word count.

```text
affine rules 447 7 nonterminal samples 1297
finite windows 447 length 36 positions 16384 distinct 16384 singletons 16384
affine rules 32 16 nonterminal samples 5149
finite windows 32 length 19 positions 16384 distinct 16358 singletons 16333
```

## Long searches

[checkpoints.tsv](checkpoints.tsv) contains only reached endpoints. The overlap on line 32 was run once with each of two programs. On line 447 the original 11-return code and the paired 24-return code agree from 2,900,000,000,000 to 3,000,000,000,000 returns, reaching A(6075151099835,924850750795). Other long intervals have one implementation run. The [proof of the jumps](BLOCKS.md), [finite time bound](PREFIX.md) and optional full replay are provided so readers can audit the long results independently. The consistency checks on the table alone cannot establish reachability.
