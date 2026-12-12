# Recovering the exact gate, the score length and the trailing bits

This supplements [the halting proof](RESULT.md). The notation here uses the 3,072-emission anchor shared by the Lean components. The shorter-anchor calculation in [SIZE.md](SIZE.md) uses an exponent 1,536 higher. Both anchors refer to the same original emissions.

## Locating the first hit

Let $I$ be the zero-based emission index and $n$ the level printed in [RESULT.md](RESULT.md). The constants `hitIndex`, `hitLevel` and `hitExponent` in [Prefix.lean](gscore/Prefix.lean) give $I,n,e$ respectively, with $e$ the shift relative to the 3,072-emission sum $q$. The exact writer stops two emissions past index $I-1$. It supplies 6,241 compressed records. Separate the final two singleton batches, marked $(3,1)$ and $(1,1)$ where the first component is the bit weight. Denote the preceding 6,239 records by `leadIn`.

1. [Walk.lean](gscore/Walk.lean) proves that the replay result `.more t` entails a sequence of successful reads ending at cursor $t$. Both error and hit are absorbing, so an early hit cannot disappear from this sequence. For a run of $k$ pairs the existing accelerated step is proved equal to $k$ individual pair updates. Each of the two marks is safe from the bit test alone.
2. [Prefix.lean](gscore/Prefix.lean) proves that there are precisely $I-3072$ uncompressed marks before the final two and checks the endpoint of the last partial block against the group's [GatePoint](../../proof295/jumps/GatePoint.lean). [Exponent.lean](gscore/Exponent.lean) checks their total bit weight $e$. These are balanced sums over the batches. A pair contributes two marks of total weight three.
3. [Replay.lean](gscore/Replay.lean) joins the raw equations for blocks 000 through 193 and the first 31 batches in block 194. The conclusion is a successful path to the cursor for $(n,1,e)$. The first component of this cursor stores only a residue. Its second component is the exact integer $nM-C-eP$ in [the group's notation](../../review/orbit295/Geo295.lean). Since $M>0$ and the weight determines $e$, equality of second components implies equality of actual levels.
4. [Read.lean](gscore/Read.lean) uses the group's [comparison theorem](../../review/orbit295/Compare295.lean) to lift every safe cursor move to the exact Fibonacci reader. The warm scan accounts for the four initial entries and the first 3,072 emissions. At the endpoint there is one pending test. The next mark gives $2B_{n+2}\le V_I$, and its value is still the original $V_I$.
5. [Trace.lean](gscore/Trace.lean) carries a fixed terminal queue through the backward reader proofs. In the auxiliary computation the ending queue is $[V_I,V_{I+1}]$. Executing the certified prefix of the real writer consumes exactly the same queue moves, by determinism of the auxiliary steps. Every later row appends its outputs to the still unread suffix, and execution stops at the first gate. Thus the actual final queue is $[V_I,V_{I+1}]\mathbin{+\!\!+}F$, where $F$ is exactly the list written after the writer certificate ended.

[Assemble.lean](gscore/Assemble.lean) packages these facts in `Witness`, including the trajectory from the anchor. In [Gate.lean](gscore/Gate.lean), `Check295.Exact.exact_gate` exposes the useful smaller statement. For the **same** queue trace with emission list $E$ and terminal state $s$,

$$
 s.n=n,\quad \text{seed}.Q\mathbin{+\!\!+}E=\mathrm{past}\mathbin{+\!\!+}s.Q,\quad
 |\mathrm{past}|=I+4 .
$$

The prefix `past` contains the original four seed entries, the complete warm output, then exactly the entries covered by `leadIn`. In particular the history equation contains no front increments.

## A finite expression for the original sum

[SumPlan.lean](gscore/SumPlan.lean) builds a second compressed program. Each packet carries a count, bit shift $j$, coefficients $h,u,v$ and two small corrections $d,t$. If the live queue sum is $S$ before this command and $S'$ after it, the packet means

$$
 49S'+v=2^j(49S+h)+u,\qquad
 \mathrm{emitted}=S'+d-S-t.
$$

At a take $d$ is the removed value. A successful test has $t=1$. Otherwise the respective correction is zero. For individual rows $h=0$, while $u-v$ is 49 times the signed drift in [AGING.md](AGING.md). For $k$ ordinary pairs starting at $x$, put

$$
 h=7(2B_n+B_{n-1}+3x-4)+6,\qquad
 j=3k,\qquad u=0,\qquad v=h+42k.
$$

For one pair the exact affine identity is

$$
 49S'+h(x+2)=8(49S+h(x)).
$$

This proves the formula for $k$ pairs by induction, including the final $42k$ since $h(x+2k)=h(x)+42k$. The control chooses each packet from the exact retained front, level and register. Without evaluating the enormous $S'$ values, the kernel checks that the program of length 3,420 succeeds, emits $I-3074$ entries after the anchor and leaves the writer immediately before the large row of level 1199. That row's first two entries sum to $3S'-B_{1199}-1$ and are the last two entries counted in `past`.

[Unique.lean](gscore/Unique.lean) proves prefix agreement for two writes from the same state, allowing a cut inside a row. Hence [SumValue.lean](gscore/SumValue.lean) identifies $A=\sum\mathrm{past}$ with the closed natural-number expression `originalTotal`. No witness from the first writer must be guessed in order to specify this integer.

With $L=I+4$, the total exponent of all rows from the seed is

$$
 G=n-1+L+3\left\lfloor\frac{F_{n+4}-n-7-A-2L}{2}\right\rfloor .
$$

The numerator is nonnegative and even by the ledger and the fact that the queue length grows by at least one for each level increase. [Digits.lean](gscore/Digits.lean) and [the position-weighted bound](AGING.md) give the exact bit length $G+10$ and 3,048 most significant bits of the final score.

## Recovering the low bits without enumerating the last level

Let $P=(q+\mathrm{margin})2^{e-1}$. Every consumed original is at most $P$. For the warm entries this follows already from their total. For the later entries, the final consumed mark has weight one. Its upper band is $P$, and the sum of all earlier marks after the anchor is at most $P$ by telescoping the bands. The checked Fibonacci ratio gives

$$
 1890\,q2^e\le1000F_{n+4},\qquad
 F_{n+4}\le3(B_{n-1}+2),\qquad
 1900P\le1000\,q2^e.
$$

Since $1000(n+100)\le q$, these imply $P+n+4+2(1024)\le B_{n-1}+2$.

For a state at level $j$ let $c=j+\min(1,x-1)$. This credit never decreases and it increases when a test increments the current front. At any point the entries still to be removed, including possible future emissions at their original values, are bounded by $P+c$. This follows by appending the unproduced emissions to the actual queue, ignoring a suffix of the final queue's length and inducting on the path. At a take there is at least one entry before that suffix. The queue length at the next state plus the length still to be emitted is at least the final length.

[The resulting invariant](gscore/Tail.lean) gives $x\le B_j+P+c+3$. An upper move therefore leaves $x'\le P+c'+2$, and a successful test leaves $x'\le4$. A take produces $x'>B_j+2$. Thus whenever

$$
 P+c+4+2k\le x\le B_j+2,
$$

the preceding $k$ rows are ordinary pairs. Consequently $2^{3k}$ divides $49S+h(x)$ by the affine identity above. The last move into $x=1$ must be an upper move from level $n-1$ at $x=B_{n-1}+2$. The actual sum $X$ thereupon satisfies

$$
 49X+21B_{n-1}+14B_{n-2}\equiv9\pmod{2^{3072}}.
$$

Using the score formula and $\ell+4+A+2L=F_{n+4}$ to remove the final queue length, this simplifies to

$$
 49\sigma+49A+98L+336F_{n+2}+322F_{n+1}
 \equiv2293+49(n+(n\bmod2))\pmod{2^{3072}} .
$$

[Residues.lean](gscore/Residues.lean) computes the two adjacent Fibonacci residues by doubling. [SumResidue.lean](gscore/SumResidue.lean) folds the same packets with both sums scaled by 49, so no division is needed. Shifts of at least 3,072 vanish modulo $2^{3072}$. A checked inverse of 49 recovers the low 3,072 score bits. The ledger similarly gives $G\bmod2^{3071}$ since $2G$ occurs in its additive identity. [LowCheck.lean](gscore/LowCheck.lean) contains the numerical candidates and [LowScore.lean](gscore/LowScore.lean) relates them to a witness. These low bits also exclude the case where $G+10$ is a power of two at the lower edge of the group's [binary scale](../../proof295/score/README.md).

See [RESULT.md](RESULT.md) for current verification status and rerun instructions.

## One raw execution

[FullScore.lean](gscore/FullScore.lean) packages the conclusions in `Check295.Exact.scored295`. There exist a step count $T>53561$, a tape at the first halt and its number $Z$ of marked cells. Along with the exact block bounds and residues proved above, the theorem gives

$$
 \operatorname{bits}(Z)=G+10,\qquad
 \operatorname{bits}(G+10)=e+4605,\qquad
 2^{2^{e+4604}}\le Z < 2^{2^{e+4605}} .
$$

Here $e$ is `hitExponent` with the 3,072-emission anchor. To check the lower endpoint, the bit length of $G+10$ alone allows equality with $2^{e+4604}$. The proven residue $(G+10)\bmod 2^{3071}\ne0$ excludes that equality. The upper endpoint follows immediately from the two bit lengths. The kernel reports only `propext`, `Classical.choice` and `Quot.sound`.
