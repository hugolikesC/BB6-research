# Research index

[Overview](README.md) · [Integrated report](REPORT.md) · [One-based machine ledger](frontier/ledger.csv)

The linked subprojects include working notes and prospective results under review. The main report states the scope of the checks carried out for each conclusion.

| Area | Evidence |
|---|---|
| Calibration and evidence | [Reference interpreter](frontier/README.md), [input](sources/515.txt), [source matches](sources/evidence.json), [graph groups](frontier/graphs.csv) |
| Accelerators | [Code, benchmarks and portable checks](speedups/README.md) |
| Compressed prefixes | [112 blank starts](review/prefixes/README.md), [88 sweep results](review/strips/checked.tsv), [24 raw paths](review/prefixes/paths.tsv), [two longer runs](review/prefixes/carry96.jsonl) |
| Counting | [Symmetries, partial tables, reachability](coverage/README.md) |
| Record analysis | [Exact expression](champion/PROOF.md), [raw check](teams/H/RESULT.md), [nearby machines](teams/F/RESULT.md) |
| Antihydra | [Reduction](dynamics/README.md), [parity patterns at 8](dynamics/blocks.md), [bounds across scales](dynamics/scales.md), [windows](teams/A/RESULT.md), [the initial seed](teams/E/RESULT.md) |
| Counter dynamics | [Two counters](teams/B/RESULT.md), [shift and overflow](teams/D/RESULT.md), [arithmetic obstructions](deciders/ternary/obstruction.md) |
| Long runs | [Late halter search](teams/C/RESULT.md), [timed sweeps](experiment/e1/README.md), [three more starts](bell136/basis.py), [cached simulation](tiles/README.md) |
| Fibonacci queue | [First argument](teams/G/RESULT.md), [direct tape proof](proof295/RAW.md), [independent review](review/orbit295/README.md), [two starts](review/family/README.md) |
| Time per marked cell | [Matching fractional digits](review/ratio/README.md), [quadratic estimate](teams/G/RATIO.md) |
| Clock and reader shortcuts | [Derivation and replays](review/jump/README.md), [time modulo eight](proof125/score/CLOCK8.md) |
| Formal results | [295](proof295/Solved295.lean), [equivalent table](review/twin295/Final.lean), [125 first halt](proof125/Solved125.lean) |

For a list entry, rely on the full 12-instruction string as well as its row number. Each renaming or reflection in the graph index retains the transformed initial state.
