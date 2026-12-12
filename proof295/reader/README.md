# Queue to reader for line 295

Lean 4.19 and Std suffice for this directory. Running `./quick.sh` builds the stand-alone queue, reader and tests in dependency order. The default executable is the workspace's `lean-serial` wrapper. Set `LEAN` to override it. Once `../Transfer295.lean` has been built, run `./quick.sh Combined295` to check the connection to a first halt of the actual machine.

The main result in `Read295.lean` is

```lean
theorem Bell295.reader_to_gate {E : List Nat} {S : Queue}
    (writer : Writes seed E S)
    (reader : ReadCert 2 0 ([4,4,12,26] ++ E)) :
    ∃ emissions u, Writes seed emissions u ∧ Gate u
```

The stronger `reader_continues` gives the rest of the run starting at `S`. With the raw transition proofs imported, `Bell295.reader_to_halt` in `Combined295.lean` derives `∃ n, 53561 < n ∧ FirstHalt n` from those two premises. This part of the proof is generic. It takes a certified writer prefix and a certified sequence of reads as inputs. The large numerical arguments which construct those proofs are separate.

## Why the reader can ignore future outputs

`Queue295.lean` spells out the arithmetic branches. In `Step s out t`, the result already includes the list `out` appended at the new end. Every branch on a small front value restores that value incremented by one. Only the take branch removes an entry permanently. `Valid295.lean` proves preservation of positivity, the initial-level restriction, and a minimum queue length of four.

`Ghost295.lean` studies the same control when no new values are appended. Write `extend s R` for the queue with suffix `R`. In the certified writer segment, each real step from `s` to `t` projects to a step from `extend s (out ++ R)` to `extend t R`. The projection is deterministic and a gate cannot also step. Consequently any terminating projected run starting with the seed and all the emissions must survive through precisely the given writer segment. This proves `Writes.forward`.

For the rest of the run, each projected step on a known prefix can be performed on the real queue with an arbitrary suffix. The generated values go to the end of that suffix. Induction in `GhostHalt.realize` turns this rule into a real run reaching a gate. Together these two directions prove `Writes.transfer`. They also cover a writer boundary midway through one of the accelerated reads.

## Arithmetic details

1. `Control295.lean` proves the recurrences and parity identities for `fibB`, `width` and `height`. The event state is `(n,t)`. Its parity is determined by `(height n - t) % 2`. The strict upper crossing convention selects the unique level `m` satisfying

   ```text
   n < m
   height (m-1) ≤ height n + v + t < height m
   ```

2. `Pending295.lean` processes zero, one or two pending tests. `AllClear` checks all required values against the three admitted strips. `Hits` needs only the tests strictly before its witnessed gate and the inclusive lower bound at that gate. The five exceptional values of each test remain outside the admitted rules.
3. `Cross295.lean` accelerates all levels from the take through the next event. After the mandatory up branch, the equation `x + height (j-1) = height n + v + t + 2` holds upon reaching level `j`. Every earlier level has `x ≥ width j + 2`. At level `m`, `2 ≤ x ≤ width m + 1`. Repeated pair rows reach equality or one above it depending on parity. All inductions use finite natural bounds.
4. `Read295.lean` composes reads backwards until a gate, allows any additional entries after it and joins the two initial rows from the seed. `Tax295.lean` proves that the six-state cursor makes exactly the same parity and delay choices as this reader.
5. `Examples295.lean` checks endpoint equality, the first values in the gate strips, two pending tests, all three safe strips, a restart at four and exclusion of all five exceptional values. The examples use short synthetic inputs.

The reported axioms for `reader_to_gate`, `tax_identity` and `reader_to_halt` are the standard Lean foundations `propext`, `Classical.choice` and `Quot.sound`.
