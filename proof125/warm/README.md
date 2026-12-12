# Checking the warm interval for 125

From `proof125`, use `./warm/build.sh` after building `writer.Interface`, `writer.Warm`, `writer.Definitions` and the shared `reader.Read295`. The build script puts the 125 modules first on the Lean path so they are isolated from the 295 modules with the same names.

The initial queue is `⟨2,[4,12,26,49],6⟩`. The reader begins at level 4 with one test pending. These conventions absorb the first output of the earlier, three-entry seed. The two descriptions agree on every subsequent input.

The theorem `Bell295.warm_anchor` checks 10,252 exact writer rows. The resulting level is 18, the register is 8,850, the sum equals `Writer.baseSum` and `Writer.warmOutputs` contains 20,480 entries. The theorem `Bell295.warm_scan` checks the exact reader on the four seed entries followed by those very outputs. It finishes at level 48,586 with one test pending. The theorem `Bell295.warm_reader` permits any future suffix with a read certificate from that point.

## Why segmentation is sound

The first three rows produce five entries. At that boundary the writer has the following nine entries, in oldest-first order.

```text
4, 12, 26, 49, 96, 566, 760, 4546, 6068
```

Each checkpoint retains a prefix of the live queue, the exact queue sum, the writer control, the cumulative number of outputs and the state of the reader. Eight takes occur after this boundary. The prefix therefore lasts through the interval, leaving one retained value. The check rejects any attempt to inspect a missing entry.

In `Wire295.lean`, `shadow` proves that a projected step on the retained prefix agrees with `Writer.Warm.tick` on the actual queue with any remaining suffix. Both calculations give the same ordered outputs. The suffix receives those outputs at its end. The reader consumes precisely these newly produced entries. Its two consecutive Fibonacci values, the level and the pending test count are sufficient. `Scan295.lean` checks the strict crossing bracket after trying at most three levels. Greater jumps would fail the check.

`Joint.ValidAt` relates a checkpoint to both the original writer and the exact reader. The proof `run_ok` propagates that relation over a finite block. Every generated numerical equality is verified with kernel reduction on at most 128 writer rows. No checkpoint is taken as an assumption. The last one gives the writer facts and scan equation without having to normalize the entire queue in a single expression.

Running `python3 -B emit.py` regenerates the five `ScanBlock` modules and `Records295.lean`. The Python generator is unnecessary when checking the supplied Lean files.
