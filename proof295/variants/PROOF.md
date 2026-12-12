# Snapshot line 125 reaches its halt transition

The machine `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` halts from the blank tape. The certificate below uses the [common raw reduction](../RAW.md), a different exact seed and a longer verification of the arithmetic. It is a finite computer-assisted proof. The [full numerical transcript](result125.json) records the decisive emission index, reader level and relative exponent, each with 3,891 decimal digits. None of these is a raw transition count.

From this directory run standard Python with assertions enabled.

```sh
python3 verify125.py
```

[verify125.py](verify125.py) recomputes the trajectory and compares the final summary with the transcript. The transcript supplies no decisions to the checker. The reported hash of the sorted, indented JSON with a final newline is `f4fe24c06af7f0d14305419a0f4fe18084ffae24e3e0319ced3bd3509064feb5`. The checker imports the grouped reader from [the line 295 investigation](../../teams/G/verify.py). Sections 1–4 of [that proof](../../teams/G/RESULT.md) supply the underlying read and skip lemmas. This file specifies the alternate start, quantitative bounds and separate log calculation.

## 1. Reflection and exact startup

[prepare.py](prepare.py) checks all 12 actions of row 125 of [the 515-line list](../../sources/515.txt). Reflect its tape and rename the states in order \(A,B,C,D,E,F\) to \(C,D,E,A,B,F\). The ordinary actions become exactly those of row 295, and the unique halt entry remains F reading 1. For the unspecified halt action we may take `1LZ` on row 125, which reflects to `1RZ`. Every choice of final write and direction gives the same runtime.

The same script runs **182,882 literal steps** of row 125, with an integer head position and a set of all marked cells. The final head is in A scanning zero at \(-514\). Its physical right word, nearest first, is the 536-bit word of [the common encoding](../RAW.md) with
\[
             n=2,\qquad Q=[4,12,26,49],\qquad x=6.
\]
Every other cell is blank. The checker compares the full set of marked cells. After reflection and renaming this is exactly `queueEncode` for the displayed queue.

Apply the [queue table](../reader/Queue295.lean) with the newest outputs erased only for the reader. One upper step gives \((3,2)\) in the \((n,x)\) coordinates. Three pair steps give \(x=4,6,8\), then an upper step gives \((4,1)\). The oldest value has stayed 4 throughout. Since \(B_4=11\), the reader starts with one pending zero test, so its state is \((n,t,p)=(4,1,1)\). Here \(H(n)=F_{n+5}-n\), \(B_n=F_{n+3}-2\), and \(p=(H(n)-t)\bmod2\).

**Lean verification.** [Mirror.lean](Mirror.lean) proves the literal one-step and arbitrary-run correspondences. [Starts125.lean](Starts125.lean) reduces 52,581 reflected steps from blank in C to the earlier checkpoint \((1,[4,12,26],8)\). One application of [`up_raw`](../Front295.lean) reaches the displayed four-entry queue. That row appends \(4+12+26+8-1=49\), even though the earlier queue had just three entries. Lean proves existence of a positive duration for this last row. The longer 182,882-step calculation in Python verifies its end time directly.

[Link.lean](Link.lean) proves validity at the four-entry checkpoint, checks the five erased-output steps and combines [the ghost-queue transfer](../reader/Ghost295.lean) with [the literal reduction](../Transfer295.lean). Its theorem `Bell295.Variants.from125` takes a `Writes seed125 E s` certificate and a `ReadCert 4 1 ([4,12,26,49] ++ E)` certificate to a first raw halt strictly after 52,581 steps. Thus the reader can stop within the supplied entries without any assumption on uncomputed later outputs. The remaining certificates are justified by the finite integer verification below. They have yet to be fully formalized.

To check the Lean portion with Lean 4.19 and Std, build `Transfer295` and `reader.Read295`, then run `./variants/build.sh` from the parent directory. The final axiom list is `propext`, `Classical.choice`, `Quot.sound`. The numerical cut points in the two startup files can be regenerated with [startups.py](startups.py), and every interval is checked directly by kernel reduction.

The same build also checks the separate literal start of snapshot line 135. Its reflection takes the initial A to D. At step 60,454 the queue is \((1,[3,6,12,28],5)\), and the reader starts at \((4,2)\). The conditional reduction `Bell295.Variants.from135` has corresponding premises. See the [long finite prefix](phase135/LARGE.md) and [separate phase analysis](phase135/ANALYSIS.md) for that second seed.

## 2. Writer and exact prefix

[search.py](search.py) implements the common writer starting at that four-entry queue. It checks that every zero-test branch used is applicable. At a compressed pair run, the preceding explicit pair has forced the sum parity \(x+B_{n-1}\). Further pairs therefore have both parities \(B_{n+1}-1\bmod2\), and their count is \(1+\lfloor(B_n-x)/2\rfloor\). On leaving this run \(x\) is \(B_n+1\) or \(B_n+2\). Both additive offsets in each pair are nonnegative and at most \(2B_n+2\).

Until the end of a row with at least 18,000 emissions the writer holds full integers. This occurs at exactly 18,000. The live sum \(q_*\) has 26,995 bits. The writer checks that its maintained sum equals the explicit queue sum. It then keeps only the sum parity and the still-needed old entries. It makes 8,622 permanent takes over the entire computation, so every front lookup remains within the explicit data. The arithmetic bands on later queue sums are justified independently below.

[deep.py](deep.py) checks all four initial entries followed by all 18,000 uncompressed emissions using exact Fibonacci values, with 24,402 successful zero tests. It maintains \(a=B_{n-1}, b=B_n\), for which advancing a level gives \((b,b+a+2)\) and \(H(n)=2b+a+6-n\). For two tests the first uses \(a,a+b+2\), and the second uses \(b,2b+a+4\) with the value incremented. The exact read chooses the first \(m>n\) with \(H(m)>H(n)+V+t\) and applies the delay rule of the common read lemma. The resulting state is
\[
                (n,t,p)=(43627,2,1).
\]

## 3. Numeric scales and proof of the comparisons

Use
\[
 U=2^{13000},\qquad P=2^{26880},\qquad G=P\,2^{-13080}.
\]
Here \(U\) bounds every emission index, cumulative exponent and additive offset in this argument. Write the actual sum recurrence as \(q'=(d+1)q+h+j\), emitted value \(V=dq+h\), with \(d\in\{1,3,7\}\). The checker bounds both \(|h|\) and \(|h+j|\) by a number with 12,928 bits. It updates \(e\) from 0 by adding \(\log_2(d+1)\) after each output. Since each increment is positive, summing the weighted errors gives
\[
 |q\,2^{-e}-q_*|<U,\qquad
 |V/(d q_*2^e)-1|< 2U/q_* \le 2^{-13993}.
\]
In particular all compressed emissions are positive. The last exponent, including the final singleton, is below \(U\).

Let \(\phi=(1+\sqrt5)/2\), \(L=\log_\phi2\), \(D_d=\log_\phi d\), \(A=\tfrac12\log_\phi5\), \(C=\log_\phi q_*+A-5\). Bars below denote scaled integer floors in units \(P\). For \(C\), the two constituent logarithms are rounded separately.

**Integer logarithms.** [scale.py](scale.py) uses \(R=P\,2^{208}\). Divide an integer by the largest power of two not exceeding it, then restore this power's contribution from the bound for \(\ln2\). Start with a reduced argument \(x\) in \([1,2]\) and a bound \(\ell\le Rx\le\ell+2\). The denominator argument \(\phi\) is enclosed using an integer square root of \(5R^2\). Replace \(\ell\) by \(\lfloor\sqrt{\ell R}\rfloor\) 128 times. Because the square root has derivative at most \(1/2\) on \([1,\infty)\), each update encloses the square root of the current argument within the same two-unit width. For the resulting \(y=x^{1/2^{128}}\) enclose \(z=(y-1)/(y+1)\) by directed integer division. The upper bound is checked to be at most \(2^{-128}\). Evaluate
\[
      \ln x = 2^{128}\,2\sum_{r\ge0}\frac{z^{2r+1}}{2r+1}
\]
with all lower operations rounded down and all upper operations rounded up. With \(s\) terms the omitted tail before the factor \(2^{128}\) is at most \(3z^{2s+1}<1/R\), checked by comparing exponents. Positive lower and upper bounds for \(\ln\phi\) give a bracket for each log ratio. The checker requires its two scaled floors to agree.

**Simultaneous separation.** For each of the seven offsets
\[
 X\in\{\bar C+\bar D_d,\ \bar C+\bar D_d-\bar L:d=1,3,7\}
       \cup\{\bar C+\bar D_7-\bar A\},
\]
the program finds common integers \(a,b\) with \(b>0\) satisfying
\[
 \operatorname{dist}(bX,P\mathbb Z)>bG+U\,|b\bar L-aP|.
\]
The denominator has 13,020 bits. A continued fraction proposes the integers. Only the checked inequality matters. If for any \(0\le e<U\) the distance of \(X+e\bar L\) to \(P\mathbb Z\) were at most \(G\), multiplication by \(b\) and subtraction of \(eaP\) would contradict that inequality. This is a simultaneous proof for the entire exponent range. The method is also used, with a different log base, in the [independent audit of line 295](../../review/orbit295/independent295.py).

**Strict comparisons.** Write \(Y=nP-\bar C-e\bar L\) and \(y=n-C-eL\). The four possible upper-threshold cuts are
\(D_d+1,D_d-1,D_d-1-L,D_d-2-A\).
These are \(D_d-\log_\phi(\phi^k-1)\) for \(1\le k\le4\). For \(d=1,3,7\), the final choices \(k=2,3,5\), respectively, need only the cut zero, because \(\phi^k-1>d\) there with a fixed positive gap. The reader checks \(Y\ge tP\). For zero tests at level \(n-t+1+j\) the three cuts are \(D_d+1+t-j,\ D_d-1+t-j,\ D_d-1-L+t-j\).

Every needed nontrivial comparison therefore falls under the separation result, since integer shifts of the seven offsets have the same distance. Rounding introduces total error at most \((U+8)/P<2^{-13879}\). The exact log gap exceeds \(2^{-13081}\). For \(M=dq_*2^e\), a ratio \(\phi^u\) with \(|u|>2^{-13081}\) yields a magnitude difference greater than \(M2^{-13085}\) when one magnitude is \(M\). Use \(\ln\phi>1/3\) and \(1-\exp(-r)\ge r/2\) for \(0\le r\le1\), with larger \(r\) easier. Since \(M\ge 2^{26994}\), this dominates both the relative error above and an absolute allowance of 32 for Binet's formula, the small shifts and the omitted neighboring integers. Thus the integer signs are exact and none of the exceptional zero-test strips is visited.

## 4. The long suffix and the gate

The reader from [verify.py](../../teams/G/verify.py) is instantiated with the new \(P\), cuts and cap \(8P\). The checker reruns the complete interval synchronization calculation, with a maximum of 27 intervals per row. Repeated high cycles are checked at their worst endpoint. Even-parity runs below the cap use 32-pair synchronization, with a final explicit pair retained to recover the delay. The hypotheses for these skips and the proof that they preserve the true read are in [Section 4 of the common argument](../../teams/G/RESULT.md#4-skipping-the-reader-without-sampling). No multiplier-seven entry occurs inside a skipped run.

The writer supplies 102,195 compressed records including the final singleton. The checker accounts for every prior output by 226,654 individual reader evaluations and the certified cycle and synchronization repetitions shown in [the transcript](result125.json). Every input with \(d\le3\) is safe because \(Y\ge tP\) and \(D_d-1-L<0\). Of the 24 entries with \(d=7\), the first 23 pass. The last was emitted at **producer level 18,614**. Its delay is 1, and
\[
 -0.939<Y/P-t-(\bar D_7-P-\bar L)/P<-0.938.
\]
The first pending zero test therefore has \(V\ge2B_{n+2}\). The checker completes the four-output writer row even though the decisive entry is its third output. By the common queue and final-two-step proofs, this gives a finite raw trajectory ending with F reading 1 and a transition into Z.

The conclusion is halting of the printed machine. The producer level, emission number, reader level and step count are different quantities. No optimality claim follows.
