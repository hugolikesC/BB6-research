# Checking snapshot machine 295 against the literal table

The theorem [`Bell295.from_queue`](Transfer295.lean) is a conditional reduction. Given a finite path through the [six oldest-first queue rows](reader/Queue295.lean) from the seed and a final `Gate`, the machine halts from blank in some number of steps strictly greater than 53,561. It also proves that every earlier reachable configuration is outside Z. The arithmetic needed to exhibit that path is a separate obligation.

## What the machine does

[Raw295.lean](Raw295.lean) gives the 12 transitions, the zero tape, the partial successor and the step-counted run. On input 1 in state F we count one transition writing 1 and moving right to Z. No transition leaves Z.

| Scanned symbol | A | B | C | D | E | F |
|---|---|---|---|---|---|---|
| 0 | 1RB | 0RC | 1LD | 1LE | 1RD | 1LA |
| 1 | 0RA | 0LB | 1RF | 1RA | 1RB | 1RZ |

The two semi-infinite sides of the tape are functions from natural numbers to bits. Index zero is nearest to the head. In a right move the written bit becomes the first bit of the left side and the first bit of the right side becomes the new scanned symbol. The left move reverses this operation. Thus these are the two-sided transition semantics with the coordinate origin fixed at the head. `ReachesIn.exact` proves that a successful path cannot contain an earlier Z, since any further transition would fail.

## Reading the checkpoint

Let \(B_0=0\), \(B_1=1\) and \(B_{j+2}=B_{j+1}+B_j+2\). Write
\(P=01101\), \(J=0111\), \(U=00001\), \(V=0001\). Define
\[
T_0=V\,011,\qquad T_1=UVJ\,011,\qquad
T_{j+2}=U^{B_{j+2}}VJ\,T_j.
\]
For a queue \(Q\) in oldest-first order put \(A=\operatorname{reverse}(Q)\). In [`queueEncode`](Front295.lean) the machine is in C scanning zero, the right half is blank and the **nearest-first left** word is
\[
\left(\prod_{r\in A} P^r J\right) P^x U T_n .
\]
Trailing zeros have no effect on the stream.

The intermediate segment names follow the [Google DeepMind word-run reduction](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH). Their coordinates are already reflected by `baseEncode`. In particular `BaseL` is the physical right side, with each pair \((z,k)\) emitting \(0^z1^{k+1}0\). `BaseR` is the physical left side, with `r2`, `r3` and `r1 z` respectively emitting \(011\), \(0111\) and \(0^{z+1}1\). Each token starts in zero, so `Rword` factors out that shared initial zero. This explains the representation on the empty suffix as well.

## Proof structure

1. [Packed295](Packed295.lean) proves the commuting diagram between natural-number stacks and the literal tape. The low bit is nearest to the head. [Startup295](Startup295.lean) uses 105 kernel-reduced intervals, each at most 512 transitions. [Seed295](Seed295.lean) converts the resulting integer into the symbolic word above. The theorem `seeded` proves exactly 53,561 transitions to \((n,Q,x)=(1,[4,4,12,26],4)\).
2. [Atoms295](Atoms295.lean) proves 37 finite local transitions for the actual table. Its generic tails range over all stacks. Each displayed numerical cut point is checked by definitional equality in Lean. The three boundary cases additionally use the equality between prepending a zero to an infinite blank side and leaving that side unchanged.
3. [Hub295](Hub295.lean) and [Streams295](Streams295.lean) compose these into variable-length sweeps and rebounds by induction. [Bounce295](Bounce295.lean) and [Last295](Last295.lean) establish the needed middle parts of the S, Z, M1 and M2 cases. The combinatorial portions are adapted under Apache 2.0 from the pinned Google proof. See [NOTICE](NOTICE) and [LICENSE](LICENSE). This build uses no external Lean package beyond the standard distribution.
4. [Front295](Front295.lean) sweeps a complete queue into the required entry form. [Rows295](Rows295.lean) joins the intermediate phases to the stated outputs. In a gate with \(v\ge 2B_{n+2}\), the M2 argument is \(v-B_{n+2}+1\). The branch `bounce_M2_halt_gt` leaves a C head scanning a 1 with another 1 immediately to its right. `final_two` checks C1 followed by F1 directly.
5. [Transfer295](Transfer295.lean) lifts each row, joins any finite sequence, and composes with the exact prefix and the final gate. `BR k` means existence of a finite literal trajectory of **at least** \(k\) raw steps. Thus `from_queue` gives exact first-halting semantics without giving the numerical duration of the entire orbit.

The arithmetic table deliberately leaves some zero-test inputs unclassified. There is no totality assumption in `from_queue`. A proof of its two premises must avoid these missing cases.

## Reproduction

Use Lean 4.19.0 with Std. From this directory run

```sh
./check_raw.sh
```

The script compiles the three reader prerequisites and the raw proof. If those exact prerequisites were just built by a higher-level script, `./check_raw.sh --have-reader` skips their recompilation. The final axiom checks list `propext`, `Classical.choice` and `Quot.sound`. The startup alone lists `propext` and `Quot.sound`.

### Optional generator checks

[check_generated.py](check_generated.py) reproduces the generated startup intervals for lines 125, 135 and 295 without changing any Lean source. The upstream option also reproduces all five common derived word modules and the extra cases for line 135. The independent Lean build above already checks every generated term. The generators and their inputs are optional.

```sh
python3 -B check_generated.py
```

For the other six modules use the [pinned upstream directory](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH). Set `CRYPTIDS_PARTS` to a local directory containing exactly those versions of `Part0.lean`, `Part2.lean` and `Part3.lean`, then run

```sh
python3 -B check_generated.py --with-upstream
```

[inspect_sources.py](inspect_sources.py) checks the SHA-256 of all three upstream files. The optional checker runs [port.py](port.py) and [port_extra.py](variants/phase135/port_extra.py) in temporary storage and compares the emitted source with the distributed proof. Running either generator directly from the proof root instead would overwrite its target files.


## Checked initial reader arithmetic

[Scan295.lean](warm/Scan295.lean) proves an exact checker for a list of original queue entries. The cursor stores \((i,B_i,B_{i+1})\), and its current level is \(i+1\). It verifies each pending zero test with the correct increment, checks both sides of the first crossing and then takes the prescribed delay. The induction in `scan_ok` proves that any accepted list can be prepended to a valid reader certificate beginning at its returned cursor and delay.

[Reader295.lean](warm/Reader295.lean) computes on [the writer's actual definition of its initial outputs](../teams/G/writer/Definitions.lean). The four original entries and the first 3,072 emissions take the reader from \((2,0)\) to \((7558,2)\). Lean checks both the number of outputs and the full scan by kernel reduction. The theorem `Bell295.warm_reader` needs only a `ReadCert 7558 2 tail` to prefix these 3,076 entries. With `reader.Read295` and `writer.Definitions` built, run `./warm/build.sh` from this directory.

The same literal table also governs two other blank starts by reflection and renaming. See [the alternate starts](variants/Mirror.lean) and [the line 125 proof](variants/PROOF.md).
