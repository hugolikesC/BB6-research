# Inverting ten local identities

[Team F](RESULT.md) · [Weighted argument](EIGHT.md) · [Synthesis and verification](synth8.py) · [Block hints](eight.cert) · [Results](synth8.log)

**Finite theorem.** For a binary six-state table suppose some states Q, H, V, A realize the following ten jobs. A here is a role. The initial state may be any of the six. In the jobs a state followed by < reads the immediately preceding cell and a state followed by > reads the next cell. Require the indicated first exit, with no earlier read or write outside the input word.

| Before | After | Required steps |
|---|---|---:|
| 1 Q< 0 | Q< 01 | 3 |
| 10 Q< | Q< 01 | 2 |
| Q> 1 | 1 Q> | 1 |
| 00 Q< 0 | 111 H> | any |
| 1 H> 1 | 10 A> | any |
| V> 1 | 0 A> | 1 |
| V> 0 | 1 H> | 1 |
| A> 11 | 01 V> | 2 |
| 0 A> 0 | 01 Q> | any |
| A> 101 | 001 Q> | any |

Under these hypotheses every blank run is infinite, halts in at most seven steps leaving at most five ones, or agrees up to reflection and state naming with one of the eight giant runs of [EIGHT.md](EIGHT.md). No restriction is imposed on the last phase or the blank initialization. In particular the terminal behavior from EIGHT.md is a conclusion in the eight long cases. All halts are normalized to writing 1 and moving right. A reflection of the final move is immaterial to time and score.

## Exhaustion proof

The singleton requirements force Q1 = 1RQ, V1 = 0RA and V0 = 1RH. Thus Q differs from V. A cannot be Q because moving right twice on ones in Q would give 11. A cannot be V because its two writes would then be 00. Therefore we may fix Q, V, A to B, E, A. Try all six names for H. The two-step job on 10 requires Q0 = 1LP and P1 = 0LQ, with P any state. This also forces the three-step job. The two-step job on 11 requires A1 = 0RC and C1 = 1RV with any state C. Try all triples H,P,C and reject inconsistent prescriptions on a common slot.

For each of the four remaining jobs follow the actual finite computation until first exit, repeated configuration or first unknown slot. A configuration consists of the current state, position and every bit in the job. An exact repetition makes the required exit impossible. A first exit on the wrong side, with the wrong state or with any wrong bit is a contradiction. When the next rule is unknown, preclude any action causing such an exit. Intersect these immediate restrictions when several jobs need the same slot. Try each remaining possibility at one unresolved slot and repeat. This partitions the feasible tables because the chosen slot has a unique value in each completion.

A machine with no halt instruction is trivially infinite. Disallow a twelfth prescribed nonhalting slot and require at least one halt among the free slots. There are precisely 90 final masks with one hole and 12 with two. The resulting 90+12·49 = 678 labelled tables are all distinct, as verified by inserting each into a set and detecting any duplication. The verifier independently replays all ten jobs after each completion.

## Outcomes

Take the six starts in turn. Relabel states in breadth-first order from the chosen root, breaking ties by symbol. Reflect if the first move goes left. Unreachable states may have both actions replaced by halt as no run can enter them. This gives 187 distinct rooted projections of total weight 4,068.

| Check | Weight |
|---|---:|
| Literal halt by step seven | 564 |
| Translated repetition | 2,778 |
| Saturated stack invariant | 678 |
| Eight giant runs | 48 |

The 17 stack certificates are checked from scratch. The two finite maxima over all non-giant halts are 7 and 5. Each giant has weight six and uses every state. A role change or a renaming contributes no additional opportunity to increase its time. This is an exclusion within the specified local hypotheses only.

Run `python3 synth8.py` with Python 3.10 or later and assertions enabled. This uses the ten jobs to construct the tables, retests them, recomputes the finite outcomes and checks the initial segments and local identities for all eight weighted results. The induction for their full costs is in EIGHT.md.
