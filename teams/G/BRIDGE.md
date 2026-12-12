# From line 295 to a queue

We use the [Google DeepMind word-run proof](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH.lean) at commit `9d864aa4dff943bd9f1265c2a1aae7835745a6d8` as an explicit dependency. This section identifies the exact intermediate results needed and derives the smaller system used in [source.py](source.py). The final arithmetic proof is in [RESULT.md](RESULT.md).

## The table and the interface

The 295th row of [the dated list](https://wiki.bbchallenge.org/wiki/Holdouts_lists) is
`1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`.

| Read | A | B | C | D | E | F |
|---|---|---|---|---|---|---|
| 0 | 1RB | 0RC | 1LD | 1LE | 1RD | 1LA |
| 1 | 0RA | 0LB | 1RF | 1RA | 1RB | halt |

We start on zeros in A. Count a transition out of F reading 1 into Z. Whether it writes a 0 or a 1 does not affect halting or time. The cited Lean model has an undefined step at that pair. We count one more transition there under the brief's convention.

Use the auxiliary `tm`, states 0 through 5, of [Part0](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH/Part0.lean) only in the coordinates specified by the main file. Its states correspond respectively to C,D,E,A,B,F **after reflection**. On the 12 entries this permutation preserves writes, reverses moves and takes the unique undefined action to F1. The physical meaning of an auxiliary word state `s` is `mirrorCfg (evalCfg s)`, equivalently `evalCfg463 (unswapSys s)`. In particular we do not start the auxiliary machine at its own state 0 on a blank tape.

The inputs from the main file are as follows.

* `init_reaches_word_system` runs 52 transitions to `unswapSys s0`. In the actual table the head scans a zero in C, the nearest-first left word is `01101011` and all other cells are blank.
* `word_run_step_sound` and `step463` transfer every defined `stepMacro` on a `ValidState` to a finite positive sequence of raw transitions, preserving validity. `valid_s0` is the base. A path of defined raw transitions cannot cross F1.
* `stepMacro_none_halts` handles a terminal macro. We can also read the two final actions directly below.

These statements can be used as ordinary lemmas, including the ones scoped private inside the pinned file. Their proof inputs include `h_nonZ_bounce` and `h_Z_bounce` instantiating `stepMacro_sound_of_bounces`. The public existential statement `has_word_run_reduction` alone would not identify a particular trajectory.

## Reading the macro code

Use the definitions of [Part4, lines 60–570](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH/Part4.lean#L60-L570). A token count $d$ denotes $d+1$ copies for the variable-length tokens. Put $B_n=F_{n+3}-2$ for Fibonacci numbers $F_0=0,F_1=1$. These are exactly `fibB` since $B_0=0,B_1=1,B_{n+2}=B_{n+1}+B_n+2$.

Let $A$ be a list of positive integers in **newest-first** order, as in the Lean file. Use $N(f,A,x)=$ `mkNonZ f A x` for $x\ge1$ and $x\ge3$ if $f=$ `S1`. Write $Z(g,A,u)=$ `mkZ g A u` for $u\ge1$ and $u\ge2$ if $g=$ `Z1`.

**Sweep lemma.** From $N(f,A,x)$ there is a finite positive raw path to `predictBounceNonZ f A x`. From $Z(g,A,u)$ there is one to `predictBounceZ g A u`. The claim is for valid states under the stated bounds.

To verify it, start at `sARB`. Each leading `p` or `r3` token moves from the right stack onto the left as `q` or `l20`, with its count, in one macro. Induction on the prefix gives `revFlipARB`. The start-only branch cannot intercept this sweep because each tail has at least four tokens. The accumulating left prefix contains no `l01`. For $N$, the prefix `encNonZPre A x` ends with `(p,x−1)`. Thus `revFlipARB_encNonZPre` gives `(q,x−1) :: revLW A []`. The next `r13` changes the mode to `sEL1`, leaving `r2,r11` followed by `f.tailM1W`. One step in this mode gives `sEL1_10`, left stack `afterTurnL A x` and right stack `r3 :: f.tailM1W`. The case $x=1$ merges adjacent `l20` tokens if necessary. The left stack then loses one token per step, `q` contributing `r13` and `l20` contributing `r12` to the right. Induction gives `revFlipEL1`. When empty, one more `r12` is merged in and the mode becomes `sARA`. The right side is precisely `encSARAR f A x` by `pushMergeR_revFlipEL1_afterTurnL`, including $x=1$. By `decodeSARAR_encSARAR` the next step executes the stated predictor.

For $Z$, the consumed prefix encodes $A$ followed by $u$, each entry ending with `r3`. The resulting left side starts with `(l20,0),(q,u−1)` before `revLW A []` by `revFlipARB_encBlocksW` and `revLW_append`. The right side starts with `r12`. One turn replaces `l20` with `l01` and `r12` with `p` of count 0. The next step uses `decodeZMid_self` and executes its predictor. Every stack traversed here is finite. This proves the sweep lemma by the cited soundness statement. The successor need not be another $N$ or $Z$ in the prehalt case.

The first macro from `s0` gives `s1R` in `sARB` with empty left stack, i.e. $N(\mathrm{S1},[26,12,4,4],4)$. [Part1, `s0_reaches_s1_base`](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH/Part1.lean#L979-L1000) supplies 53,509 transitions. This places the queue seed at raw time **53,561**.

## Derivation of the exact queue rules

In this work $Q$ lists entries **oldest first**, so $A=\operatorname{reverse}(Q)$. Let $S(n,Q,x)$ denote $N(\mathrm{S1},A,x)$ for $n=1$, and $N(\mathrm{S}(n-2),A,x)$ for $n\ge2$. For example, put $P=01101$, $J=0111$, $U=00001$, $V=0001$, $T_0=V\,011$, $T_1=UVJ\,011$, $T_n=U^{B_n}VJ\,T_{n-2}$ for $n\ge2$. In physical coordinates an $S$ checkpoint scans a zero in C. Its left word **nearest first** is

$$
 \left(\prod_{r\in A} P^r J\right) P^x U T_n
$$

and the rest of the tape is blank. This follows from `specR`, `NFam.tailW` and `evalCfg463`. The data used below have $|Q|\ge4$, $x\ge1$ and $x\ge3$ at level 1.

At each output write $q=\sum Q$ **immediately before that output**. A formula $(d,h,j)$ emits $dq+h$ to the newest end, and makes a signed change $j$ at the oldest end as specified below. Its new sum is $(d+1)q+h+j$. Unless specified $j=0$. Write $a=B_{n-1}, b=B_n, c=B_{n+1}, z=B_{n+2}=b+c+2$, and $W_n=b+1$. Below $v$ is the oldest entry at the beginning of a row. All parameter references in a row other than $q$ retain their starting values.

| Condition | Successive outputs $(d,h,j)$ | New $(n,x)$ |
|---|---|---|
| $x\ge b+2$ | $(1,x-1,0)$ | $(n+1,x-b-1)$ |
| $x=b+1$, $n\ge2$ | $(1,z,-v)$ | $(n,v+b+3)$ |
| $2\le x\le b$, $n\ge2$ | $(3,b+x-3,0)$, $(1,x+a+2,0)$ | $(n,x+2)$ |
| $x=1$, $n\ge3$, $v<b$ | $(3,b-2v-2,1)$, $(1,a+2,0)$ | $(n,2)$ |
| $x=1$, $n\ge3$, $b+2\le v\le z-2$ | $(1,0,-v)$, $(3,c+v-b-3,v+1)$ | $(n,2)$ |
| $x=1$, $n\ge3$, $z+1\le v\le 2z-2$ | $(1,0,-v)$, $(1,v-b-1,0)$, $(7,b+3v-6,v+1)$, $(1,a+4,0)$ | $(n,4)$ |
| $x=1$, $n\ge3$, $v\ge2z$ | Enter `M1`, then `M2`, then prehalt | halt |

Here $-v$ removes the oldest element, $1$ increments it, and $v+1$ restores the previously removed element at the oldest end with value $v+1$. In particular a temporary removal in an $x=1$ row is **not** permanent consumption. We make no assertion for $x=1$ with $v\in\{b,b+1,z-1,z,2z-1\}$. The arithmetic certificate excludes them all.

**Proof of the table.** Use [the two predictors](https://github.com/google-deepmind/cryptids/blob/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH/Part4.lean#L322-L499). The upper branch directly gives the first row, including `S1`. At equality write $A=A_0\mathbin{+\!\!+}[v]$. The `S` predictor produces $Z$ with list $[q+z-1]\mathbin{+\!\!+} A_0$ and argument $v+c+1$. At $n=2$ the family is `Z1` and subtracts 1. Otherwise the family is `Z` with parameter $n-3$ and upper branch subtracting $a$. These coincide since $B_1=1$. The argument exceeds $a$, the list is nonempty, and the first entry is increased by 1. Since $c=a+b+2$ we get $v+b+3$ and the same level $n$. For $2\le x\le b$, the first predictor appends $3q+b+x-3$ and goes to level $n-1$ at $x+a+3$. This is in its upper branch, producing the second output and returning with $x+2$.

For $x=1$, the smaller case $v<b$ appends $3(q-v)+b+v-2$, changes $v$ to $v+1$ and returns from level $n-1$ at $a+3$ via the upper branch. For $v\ge b+2$ the first step instead gives `M1` with parameter $n-2$, argument $v-b$ and list $[q]\mathbin{+\!\!+}A_0$. When $v\le z-2$ the argument lies in $[2,c]$. Its middle branch appends $3q_{\rm current}+c+(v-b)-3$ and restores $(v-b)+b+1=v+1$ at the oldest end. Otherwise for $v\ge z+1$ the `M1` upper branch appends $q_{\rm current}+v-b-1$ and enters `M2` with argument $v-z+1$. At $v\le 2z-2$ this lies in $[2,z-1]$. The `M2` middle branch restores $v-z+1+z=v+1$, appends $7q_{\rm current}+3z+b+3(v-z+1)-9$ and goes to level $n-1$ at $a+5$. Its upper branch gives the fourth output and returns with $x=4$.

If $v\ge 2z$, `M2` has argument at least $z+1$. Its upper branch gives `sARA` with a leading `l01` on the auxiliary left. That word is `110`, so the actual machine is in C on a 1 with a 1 immediately to the right. Thus C1 executes `1RF` and the very next transition is F1 into Z. This is also the `preHalt` case of `stepMacro_tm_none_halts`. No earlier part of the path contains a halt.

All subtractions above have the displayed nonnegative interpretations. Every new element is positive by the displayed formulas or their unrearranged predictor forms. A down step to level 1 always meets $x\ge3$. Each row returns with at least as many entries as at its start or halts. Thus all stated uses of the sweep lemma are justified, and induction transfers any finite path in the table, including its final halt, to the stated blank-tape machine.
