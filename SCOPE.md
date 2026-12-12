# Machine model and research scope

Let $S(6)$ be the largest halting time of a two-symbol, six-active-state Turing machine started in A on a blank, two-way infinite tape. Every action writes one cell, moves left or right, then changes state. Count the action into Z. The second problem, $\Sigma(6)$, maximizes the number of marked cells on the final tape. The two champions need not coincide.

The two special machines used in the independent checks are

* mxdys, `1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE`
* Antihydra, `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`

The initial suggestion for Antihydra compressed odd terms using $v_2(y+1)$. It fails at $y=27$. The corrected formula and proof are in [the reduction](dynamics/README.md).

Our main goals are to check exact clocks against raw semantics, classify individual holdouts and verify the completeness of any claimed list. [The research index](INDEX.md) describes work by subject. Each proof has its own stated dependencies. A finite survival bound does not classify the infinite trajectory.
