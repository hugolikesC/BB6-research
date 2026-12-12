# One six-state machine, counted exactly

**Result.** For mxdys's June 2025 table, define \(T,N\) by the three phases below. The machine takes **exactly \(T\) transitions** and halts with **exactly \(N\) ones**. The step entering \(Z\) is included. This gives \(S(6)\ge T\) and \(\Sigma(6)\ge N\). No argument here excludes a larger witness.

The [machine page](https://wiki.bbchallenge.org/wiki/1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE) credits mxdys with the counter structure, unweighted reset rules and halting sequence. The [linked Rocq file](https://github.com/ccz181078/busycoq/blob/3f302b87f5fb933c46e97672ffbb6907f373fb6e/verify/SOBCv5.v#L10210-L11283) treats two related starts. The proofs here use the literal requested start and transition table. The time weights, merged length coordinate, moment formulas, precise tower brackets, low-bit theorem and new Lean formalization were derived in this investigation. This distinguishes the work done here from a claim of historical priority.

| State | Read 0 | Read 1 |
|---|---|---|
| A | 1RB | 1RA |
| B | 1RC | 1RZ |
| C | 1LD | 0RF |
| D | 1RA | 0LE |
| E | 0LD | 1RC |
| F | 1RA | 0RE |

## 1. A finite expression for the answer for this machine

Let \(g(b)=2^b-1\), \(K(b)=6g(b)^2+54g(b)-12b\). Take a counter width \(\ell\), its value \(n\), its population count \(p\) in binary, and a seed \(s\). Start at

\[
(\ell,n,p,s)=(3,7,3,6),\qquad t=27965.
\]

A phase begins with \(h_0=3s+2,\ b_0=g(s)\). For \(0\le i<n\) let

\[
h_{i+1}=h_i+3b_i+5,\qquad b_{i+1}=g(b_i).
\]

Add the following integer to \(t\).

\[
R=\sum_{i=0}^{n-1}\bigl(75+4h_i+3b_i+K(b_i)\bigr)-12p.
\]

Set \(a=\lfloor h_n/3\rfloor,\ b=b_n\).

* In phases 0 and 1, add \(12\ell+12a+3b+97+K(b)\) to \(t\), then replace the four inputs simultaneously by
\[
(\ell+a+2,\ (2^{\ell+2}-1)2^a-1,\ \ell+a+1,\ b).
\]
* In phase 2 the answer is
\[
\boxed{T=t+12\ell+12a+60,\qquad N=\ell+a+3b+16.}
\]

These are bounded recursions with exactly three phases. The formula has no halting oracle or open-ended stopping test. Write \(a_j,n_j,\ell_j\) for the values at phase \(j\), with \(a_j\) taken at the end of its phase. All variable lengths, including \(n_1,n_2\), are fixed finite integers by the expression above.

## 2. Tape semantics

All words below are printed left to right with blank cells beyond the written word. Write \(L(P,R)\) for \(P\,0R\) with state E scanning the **last cell of \(P\)**. Write \(C(P,R)\) for \(P\,1R\) with state C scanning the **first cell of \(R\)**. If that side is empty the head reads a blank. Write \(A(P,R)\) for \(PR\) in state A scanning the first cell of \(R\). The words can have arbitrary additional context at their outer ends unless a blank boundary is explicitly used.

The formal machine stores two lists, both nearest cell first, and a direction flag specifying which side of their gap is scanned. To make a move, pop the scanned side, using zero if empty. Push the written symbol onto the side opposite the move and set the flag to the direction of movement. If moving right, the written cell now lies immediately left of the new gap. If moving left it lies immediately right. This proves that a step has exactly the required tape and head action in each of the four combinations of old and new directions. Implicit cells contain only zeros, so the sum of the population counts in both stacks is the true score. Forgetting the gap's absolute position only quotients out translation. The starting cell is 0, and the absolute locations are given below.

Let \(D=100,\ U=111,\ H=111011,\ M=10010\). A fixed-width word \(D_\ell(n)\) encodes \(\ell\) ordinary bits of \(n\) most significant first, replacing bit 1 by \(D\) and bit 0 by \(U\). Thus \(0\le n<2^\ell\), and \(D_0(0)\) is empty. Define

\[
R_b=11100\,1^{3(b+1)},\qquad
S(\ell,n,h,b)=L\bigl(H D_\ell(n) M 1^h,\ R_b\bigr).
\]

All lengths are nonnegative integers. The parameter \(h=3a+m\) merges the inner all-zero counter of width \(a\) with the marker remainder \(m\in\{0,1,2\}\).

## 3. Counting a binary decrement

For \(0<n<2^\ell\) the following rule holds with arbitrary surrounding words.

\[
 L(PD_\ell(n),R)\ \xrightarrow{4+12v_2(n)}\
 C(PD_\ell(n-1),R).
\]

Indeed \(L(P1,R)\to L(P,1R)\) takes three moves with reads E1, C0, D1. The ending \(D\) at the first set bit changes to \(U\) by \(L(PD,R)\to C(PU,R)\) in four moves E0, D0, A0, B0. Each trailing zero bit previously removed in nine moves now returns as a set bit by \(C(P,UR)\to C(PD,R)\) in three moves C1, F1, E1. This is exactly the borrow operation, including arbitrary leading zeros.

For \(j\ge0\) let \(F_j=11100\,1^{3j}\). The return sweep on a blank right tail is

\[
 C(P,F_j)\ \xrightarrow{32+12j}\ L(P,F_{j+1}).
\]

Here are the factors. In 11 steps the prefix \(11100\) gives \(A(P111101,1^{3j})\). Scan the \(3j\) ones. On a blank tail, \(A(Q,\epsilon)\) gives \(L(Q1,1)\) in four moves. Sweep back across \(3j+2\) ones in \(3(3j+2)\) steps, leaving left word \(P11110\). The final rule \(L(P11110,R)\to L(P,11100R)\) takes eleven steps. Adding the counts yields the stated formula. For \(j=0\), replacing the two final written zeros on the right by implicit blanks gives the same tape after 32 steps. Each of these constant-size rules is an equality by direct finite reduction in [ChampionCore.lean](ChampionCore.lean) or [ChampionCounters.lean](ChampionCounters.lean).

Consequently \(L(PD_\ell(n),R_b)\) reaches \(L(PD_\ell(0),R_{b+n})\) in

\[
6n^2+(54+12b)n-12\operatorname{pop}(n)
\]

moves. For counter value \(k>0\) the individual cost is \(48+12v_2(k)+12(b+n-k)\). In decrementing \(k\) we gain \(v_2(k)\) set bits and lose one, so \(\sum_{k=1}^{n}v_2(k)=n-\operatorname{pop}(n)\). The empty sum proves the zero case too.

In particular \(C(P,1^{3(b+1)})\) with blank right tail becomes \(L(P1^{3b},R_{g(b)})\) in \(3b+32+K(b)\) moves. First turn \(b\) triples into \(D^b\), then apply the \(j=0\) sweep, then exhaust this all-ones binary counter of value \(g(b)\). These three parts apply also to \(b=0\).

## 4. Increment, reset, and halt

Start at \(S(\ell,n,h,b)\). A left sweep over \(h\) ones and the 17-step identity \(L(PM,R)\to L(P,11110R)\) give

\[
 L(H D_\ell(n),11110\,1^{h+3}00\,1^{3(b+1)})
\]

in \(3h+17\) moves.

**If \(n>0\)**, apply the binary decrement of section 3. With \(P=HD_\ell(n-1)\), the five-step rewrite \(C(P,11110R)\to A(PM1,R)\), a scan of \(h+3\) ones, and the two-step rewrite \(A(Q,00R)\to C(Q1,R)\) give \(C(PM1^{h+5},1^{3(b+1)})\). Use the last rule of section 3. The resulting state and cost are

\[
 S(\ell,n-1,h+3b+5,g(b)),\qquad
 63+4h+3b+12v_2(n)+K(b).
\]

Summing over an entire outer counter gives \(R\) in section 1 by the same population-count identity. None of these operations changes the header's absolute position.

**If \(n=0\)**, write \(h=3a+m\) with \(0\le m<3\). The zero digits contribute \(3\ell\) ones. Remove them in \(9\ell\) steps. The blank left boundary now gives \(L(H,R)\to C(H,11R)\) in 24 steps, placing the new header two cells farther left. Turn \(\ell+2\) triples into \(D\) and use \(C(PD,0R)\to C(PU,1R)\) in six moves. Turn \(a\) more triples into \(D\). The result is

\[
 C(Q,1^{m+4}00\,1^{3(b+1)}),\quad
 Q=H D^{\ell+1}U D^a,
 \qquad \text{cost }12\ell+12a+3m+53.
\]

The coded word after \(H\) is binary \(1^{\ell+1}0\,1^a\). Its length, value and population are exactly the three new counter attributes in section 1.

* When \(m=1\), a nine-step rewrite \(C(Q,1111100R)\to C(QM11,R)\) followed by the last rule of section 3 gives the reset in section 1.
* When \(m=0\), seven further steps halt. The final word is \(Q\,10010111\,1^{3b+2}\), with state Z scanning the first cell of the trailing \(1^{3b+2}\). Thus the final head position is the left edge of \(Q\) plus \(|Q|+8\). The word \(Q\) contains \(5+(\ell+1)+3+a\) ones. Adding \(5+3b+2\) gives \(N\). B1 writes a one on an existing one, moves right and enters Z.
* No zero-counter rule for \(m=2\) is used. Section 5 excludes it for the blank run.

All fixed rewrites above can be verified by evaluating the literal table at most 32 times. The Lean files prove the equalities for arbitrary surrounding words where claimed. The function `run` fails if called for another step after Z. The proof of `Goes.exact` uses composition, so no completed positive segment could have crossed an earlier halt.

## 5. The blank run and the three branches

Direct evaluation of 821 moves from blank gives

\[
 L(H D_3(7)M11D_6(63),R_0)
\]

with header starting at \(-10\). The inner drain takes \(K(6)=27144\) moves and yields \(S(3,7,20,63)\) at move \(27965\). The head is then at 29. In a configuration \(S(\ell,n,h,b)\) with header origin \(c\), the head is \(c+10+3\ell+h\). Each reset and the final zero-counter branch shift the header by \(-2\). Thus the last word begins at \(-16\) and the final head is at \(3(\ell_2+a_2)+4\). The short prefix is checked by Lean reduction. The absolute offsets are also replayed with a separate coordinate-based simulator.

Within a phase, \(h_n\equiv 2+2n\pmod3\). The initial \(n_0=7\) gives remainder 1. The initial \(h=20\) is even, and every \(b_i\) is odd, so the increments \(3b_i+5\) are even. Hence \(3a_0+1\) is even and \(a_0\) is odd. It follows that \(\ell_1=5+a_0\) is even and \(n_1=31\cdot2^{a_0}-1\equiv1\pmod3\). The second reset therefore applies. As \(\ell_1+2\) is even, \(n_2=(2^{\ell_1+2}-1)2^{a_1}-1\equiv2\pmod3\). This gives remainder zero and the terminal branch. Both resets create a value below \(2^{\ell+a+2}\) by their explicit bit-string construction. This proves the stated count and halting without any assumption on the behavior of other machines.

The formal main theorem is [Champion.exactResult](Champion.lean). It gives the exact run, the final state, the number of ones and the exclusion of any earlier halt.

## 6. A single growth sequence and two sum identities

Put \(W_0=6,\ W_{j+1}=g(W_j)\). Define
\[
 P_j=\sum_{i<j} W_i,\qquad Q_j=\sum_{i<j} W_i^2,\qquad
 V_j=\sum_{i<j}P_i .
\]
The seed indices in the three phases are \(0,8,\kappa\), with
\[
 \begin{aligned}
 a_0&=P_8+12,& n_1&=31\cdot2^{a_0}-1,& \kappa&=9+n_1,\\
 a_1&=P_\kappa-P_8+(1+5n_1)/3,&
 n_2&=(2^{a_0+7}-1)2^{a_1}-1,& J&=\kappa+1+n_2.
 \end{aligned}
\]
These are ordinary finite sums. The last growth parameter is \(W_J\). In particular \(\kappa=31\cdot2^{P_8+12}+8\).

**Score.** In a phase with seed \(W_j\), after \(i\) decrements
\[
 b_i=W_{j+1+i},\qquad h_i=3(P_{j+1+i}-P_j)+2+5i.
\]
The identities follow by induction from section 1. Using the three remainders established in section 5 gives \(a_0,a_1\) as displayed, and \(a_2=P_J-P_\kappa+(2+5n_2)/3\). Since \(\ell_2=7+a_0+a_1\), substitution gives
\[
 \boxed{3N=3P_J+9W_J+5J+58.}
\]

**Time.** The corresponding identity is
\[
\begin{aligned}
 T+12\big[(n_1+1)P_8+(n_2+1)P_\kappa\big]
 &=73J+318+20n_2+12V_J\\
 &\quad +10\big[64+(n_1+1)^2+n_2^2\big]\\
 &\quad +3P_J+6Q_{J+1}+54P_{J+1}.
\end{aligned}
\]
To derive it, let \(U(r,j)\) be the sum for \(r\) decrements seeded at \(W_j\), before subtracting \(12p\). For \(d=j+1+r\) the preceding \(b_i,h_i\) formulas give
\[
\begin{aligned}
 U(r,j)&=73r+10r^2+12(V_d-V_{j+1}-rP_j)\\
 &\quad -9(P_d-P_{j+1})+6(Q_{d+1}-Q_{j+2})+
 54(P_{d+1}-P_{j+2}).
\end{aligned}
\]
Indeed the summand at \(i\) is
\(83+20i+12(P_{j+1+i}-P_j)-9W_{j+1+i}+6W_{j+2+i}^2+54W_{j+2+i}\).
For either resetting phase, \(h_n=3a+1\). Its reset duration differs from the next summand by \(12\ell+18\). Subtracting \(12p\) leaves 18 in phase 0 and 30 in phase 1. The terminal phase has \(p=\ell-1\) and \(h_{n_2}=3a_2\), so the halt duration after the same correction is \(72+4h_{n_2}\). Altogether
\[
 T=28085+U(8,0)+U(n_1+1,8)+U(n_2,\kappa)+4h_{n_2}.
\]
Substituting and cancelling the adjacent sums gives the stated identity. [ChampionSums.lean](ChampionSums.lean) proves the phase growth and score formulas. [ChampionTime.lean](ChampionTime.lean) proves the complete time identity with subtractions moved to the opposite side.

## 7. Consecutive tetration thresholds

Write \(B(k)=2\uparrow\uparrow k\) and \(D(k)=10\uparrow\uparrow k\), both starting at height zero with 1. Set \(I=\kappa+2\), \(\eta=J+2\). Then
\[
 \begin{aligned}
 B(B(B(10))) &< B(B(I)) < B(\eta) < N < T\\
 &< B(\eta+1) \le B(B(I+1)) \le B(B(B(11))).
 \end{aligned}
\]
The corresponding decimal thresholds are
\[
 \begin{aligned}
 D(D(D(8))) &< D(D(\kappa)) < D(J) < N < T\\
 &< D(J+1) < D(D(\kappa+1)) < D(D(D(9))).
 \end{aligned}
\]
Thus \(D(J)\) is a strict lower bound both for \(S(6)\) and for \(\Sigma(6)\). The two upper bounds on \(T\) concern this particular halter. They give no upper bound on either six-state maximum.

**Proof of the binary bounds.** At \(t=27965\) take \(k=3\). Increase \(k\) by one on each decrement and each reset. At every resulting checkpoint with width \(L\), parameters \(h,b\) and elapsed time \(t\), put \(R(L,h)=(2^{L+2}-1)2^{\lfloor h/3\rfloor}-1\). The invariant is
\[
\begin{gathered}
 63\le b,\qquad L,h\le b,\qquad 6b^2\le t\le 8b^2,\\
 B(k)<b,\qquad 9b^2<B(k+1),\\
 b<R(L,h),\qquad R(L,h)+k+1<B(k+1).
\end{gathered}
\]
It holds at \((L,h,b,k,t)=(3,20,63,3,27965)\) by evaluation. In both types of step \(b'=g(b)\), \(L'\le2b+2\), \(3b\le h'\le4b+5\). The extra time is \(c+K(b)\) with \(0\le c\le30b\), since the number of trailing zeros is at most the width. The estimate \(g(b)\ge64b\) follows by induction from 63. Therefore
\(6b'^2\le t+c+K(b)\le8b'^2\).
The new lower bound on \(b'\) follows from \(b\ge B(k)+1\). For its upper bound use
\(9b'^2<2^{2b+4}\le2^{B(k+1)}\).
The new candidate reset value exceeds \(b'\) because \(\lfloor h'/3\rfloor\ge b\) and \(2^{L'+2}-1\ge3\). It is less than \(2^{4b+4}\). Since \(k<B(k)<b\), adding \(k+2\) still gives less than \(2^{4b+5}\le B(k+2)\). This proves preservation.

At the first and second resets the indices are 10 and \(I\), respectively. The bounds on \(R\) give \(B(10)< I\), \(I+1\le B(11)\), \(B(I)<\eta\), \(\eta+1\le B(I+1)\). At the last checkpoint \(k=\eta\). The score exceeds \(b\) and is less than \(6b^2\). The final \(12L+12\lfloor h/3\rfloor+60\) moves keep the total below \(9b^2\). Monotonicity now gives the binary chain.

**Proof of the decimal bounds.** For \(j\ge1\), \(W_j\ge4D(j)+3\) by induction, starting with \(63\ge43\) and using \(2^4\ge10\). Also \(B(j+3)<D(j+1)\), starting with \(65536<10^{10}\). At the first and second resets the growth parameters are \(W_8,W_\kappa\). The preceding inequalities yield
\[
 4D(8)<\kappa,\quad \kappa+1<D(9),\qquad
 4D(\kappa)<J,\quad J+1<D(\kappa+1).
\]
The final parameter \(W_J\) is below \(N\) and above \(D(J)\), and \(T<B(J+3)<D(J+1)\). This proves the decimal chain. The binary invariant and its consequences are checked in [ChampionHeight.lean](ChampionHeight.lean) and [ChampionBounds.lean](ChampionBounds.lean). The decimal chain is checked in [ChampionDecimal.lean](ChampionDecimal.lean).

## 8. A block of more than nine quintillion known bits

Put \(q=W_2=2^{63}-1\), \(m=2^q\). The exact residues are
\[
 \boxed{\begin{aligned}
 T\bmod m&=510423550381407696163515975017403811025,\\
 (3N)\bmod m&=27670116110564327702.
 \end{aligned}}
\]
In particular **every bit of \(T\) in positions 129 through \(2^{63}-2\) is zero**, with the units bit numbered zero. The second equality specifies \(N\bmod m\) uniquely because 3 is odd.

For \(j\ge3\), \(W_j\equiv-1\pmod m\) since \(W_{j-1}\ge q\). Both reset exponents \(a_0,a_1\) exceed \(q\), so \(n_1,n_2\equiv-1\) and \(J\equiv8\). The recurrences for the sums give, for all \(j\ge3\),
\[
 \begin{aligned}
 P_j+j &\equiv q+72,\\
 Q_j &\equiv q^2+4002+j,\\
 12V_j+6j^2+36q+1656 &\equiv12jq+870j\pmod m.
 \end{aligned}
\]
For the initial index use \(P_3=69+q,\ Q_3=4005+q^2,\ V_3=75\). The increments of \(P,Q,V\) are congruent to \(-1,1,P_j\). This proves the three relations by induction. At \(J\) they yield
\(P_J\equiv q+64,\ P_{J+1}\equiv q+63,\ Q_{J+1}\equiv q^2+4011,\ 12V_J\equiv60q+4920\).
Section 6 reduces to \(T\equiv6q^2+117q+34112\), \(3N\equiv3q+281\). Both residues lie between 0 and \(2^{129}-1\), proving the displayed equalities. This proof is checked in [ChampionModulo.lean](ChampionModulo.lean) and [ChampionBits.lean](ChampionBits.lean), ending at `bitResidues`.

## 9. Computing final decimal digits without expanding the run

The final 20 decimal digits of \(T\) and \(N\), respectively, are

| Quantity | Suffix |
|---|---|
| \(T\) | `30729390191074641105` |
| \(N\) | `18545775832646112690` |

These decimal computations are separate from the Lean theorem on low bits. The three evaluators use only integer arithmetic. Their correctness argument follows.

**Stabilization.** For \(1\le k\le4000\) put \(M=10^k,\ u=6M\). On the odd part \(3\cdot5^k\) of \(u\), the period of 2 divides \(4\cdot5^{k-1}\) by Euler's theorem and the Chinese remainder theorem. That period divides \(2M\). For the power-of-two part, \(2^x\) is zero modulo \(2^{k+1}\) whenever \(x\ge k+1\). Consequently for any such \(x\) it suffices to exponentiate using \((x\bmod 2M)+u\). All \(W_i\) with \(i\ge2\) meet that threshold.

For \(i\ge2\), \(W_i\equiv W_{i-1}\pmod{4\cdot5^{i-2}}\). At \(i=2\) both terms are 3 modulo 4. The induction step uses the period bound for modulus \(5^{i-1}\) and the fact that all \(W_i\) after the seed are 3 modulo 4. Every \(W_i\) with \(i\ge2\) is 1 modulo 3 because the previous term is odd. All terms with \(i\ge3\) are \(-1\bmod 2^{k+1}\). Therefore \(W_i\bmod u\) is constant from at latest \(f=\max(3,k+1)\). Checking for the first self-loop from index 2 may find an earlier valid point. This test is exact because the next residue is a function of the present residue from that index on.

**Phase evaluator.** [residues.py](residues.py) evaluates section 1 and uses the fixed residue \(C\) for the long tail of a phase. If \(r\) decrements remain and the current head parameter is \(h\), the head increments by \(\delta=3C+5\) modulo \(u\). The remaining cost before the population correction is
\[
 r(75+4h+45C+6C^2)+2\delta r(r-1)\pmod u.
\]
This is an integer polynomial. A residue of \(r\) can be substituted even though the number of iterations is much larger. The first phase is evaluated at its true length 7. Both later phases extend past the fixed point by section 7. The third seed itself is already past it. Taking quotient and remainder by 3 of \(h\bmod u\) gives the exact branch and the quotient modulo \(2M\). This preserves enough precision for powers in the next counter value. The width and population need only be known modulo \(2M\), since their time corrections have coefficient 12 and their other uses require at most that precision.

**Sum evaluator.** [moments.py](moments.py) instead evaluates section 6. From a fixed index \(f\) on, the changes in \(P,Q,V\) after \(r\) indices are \(rC,\ rC^2,\ rP_f+C r(r-1)/2\). Taking \(r\) modulo \(u\) preserves the first two modulo \(u\) and the third modulo \(M\), since \(2M\mid u\). Division by 3 in the score formula is performed with the extra factor 3 retained.

**Separate prime powers.** [closed.py](closed.py) uses section 8 modulo \(2^k\). For \(5^k\), set \(X_i=W_i+1\). Expansion of section 6 gives
\[
\begin{aligned}
 N={}&(262+2J)/3+\sum_{i=2}^{J-1}X_i+3X_J,\\
 T={}&6\sum_{i=2}^{J}X_i^2+42X_J+
       \sum_{i=2}^{J-1}\big(12(J-i)+33\big)X_i\\
    &+4J^2+932J+26281-8n_1\\
    &-12\big[\ell_1(n_1+1)+\ell_2(n_2+1)\big].
\end{aligned}
\]
To verify the expansion, substitute \(W_i=X_i-1\) for \(i\ge2\), \(V_J=\sum_{i<J}(J-i-1)W_i\), \(P_8=\ell_1-17\), and \(P_\kappa=\ell_2-19-(1+5n_1)/3\). The two small terms use \(W_0=6,W_1=63\).

This evaluator keeps modulus \(12\cdot5^k\) where needed for exact division and exponents. For \(i\ge1\) the exponent \(W_i\) has residue 3 modulo 4, so its residue modulo \(5^k\) determines it modulo the required period by the Chinese remainder theorem. For \(i\ge2\), \(X_i\equiv8\pmod{12}\). The same stabilization proof applies. The final lift combines the two prime-power results.

## 10. Independent checks and scope

Use Lean 4.19.0 with Std and Python 3.10 or later. The files build without fetching packages. From the champion directory run

```sh
./check.sh
python3 residues.py 100
```

The first command checks the formal proofs and runs [test_champion.py](test_champion.py). The second prints decimal suffixes of the runtime, score, binary height and two reset values.

The [independent coordinate simulator](direct.py) uses a set of marked integer cells. The tests compare the full state, absolute head and every marked cell against 756 complete inner drains and 2,950 macro transitions, including variants with a shorter header. The suite also checks several blank prefixes, one-step-short predictions, rejection of extra moves after Z and 26 precisions from 1 through 128 digits. The phase, sum and Chinese remainder evaluators agree at all 26. The first two share the same function for the growth residues. The third computes those residues separately. This is differential testing of implementations, with the universal claims supported by the proofs above.

## 11. Changing the initial state

Keep the same twelve literal instructions and the same blank tape. Let the initial head state vary. These additional conclusions use the same convention for counting the halt move.

| Initial state | First halt time | Final ones |
|---|---:|---:|
| A | \(T\) | \(N\) |
| B | \(T-6\) | \(N\) |
| C | Runs forever | No final tape |
| D | \(T-112\) | \(N-3\) |
| E | \(T-111\) | \(N-3\) |
| F | \(T-112\) | \(N-3\) |

**The four further halters.** B reaches the same initial inner drain as A after 815 steps. D and F reach a version with the header \(H'=11\) after 751 steps. E reaches it after 752. The common drain of 27,144 steps puts all four in the corresponding version of \(S(3,7,20,63)\). The decrement and right-hand work are unchanged. At zero the boundary rule becomes \(L(H',R)\to C(H',11R)\) in ten steps. This saves 14 steps at each of two resets and at the final halt, for 42 in all. Replacing the header also removes exactly three terminal ones. [ChampionFamily.lean](ChampionFamily.lean) gives the literal prefixes, the short-header rules, and the theorem `Champion.Short.otherStarts`.

**The infinite run.** Let \(X(\ell,n,b)\) have the tape
\[
   11\, D_\ell(n)\, M\,1^{3(b+1)}
\]
and state C scanning the blank immediately to its right. It starts after 27 transitions at \(X(0,0,0)\). For \(0<n<2^\ell\) one return gives
\[
 X(\ell,n,b) \xrightarrow{39+12b+12v_2(n)} X(\ell,n-1,b+1).
\]
For \(n=0\), the return is
\[
 X(\ell,0,b)\xrightarrow{54+12b+12\ell}
 X\left(\ell+b+2,(2^{\ell+2}-1)2^b-1,0\right).
\]

For the calculation, a turn and left sweep expose \(L(11 D_\ell(n),11110\,1^{3(b+1)})\) in \(25+9b\) moves. The positive case uses the decrement and a final \(10+3b\) moves. The zero case sweeps \(3\ell\) ones, applies the ten-step boundary turn, converts \(\ell+2\) triples, places one zero digit, converts \(b\) further triples and returns through the seven-step blank turn. The resulting encoded bits are \(1^{\ell+1}0\,1^b\). The positive lengths of all returns give paths of arbitrarily large length. Since no transition leaves Z, this excludes every finite first halt. [ChampionC.lean](ChampionC.lean) proves the return rules and this implication directly.

An exact time and exact score for these choices of starting state cannot establish maximality over all tables.

## 12. Absolute position, space and direction counts

Set \(X=\ell_2+a_2,\ b=W_J\). Start at cell 0. A cell is counted as scanned if the machine takes a transition on it, including the transition to Z. The exact position \(H_f\) after that transition, the scanned interval and the number \(C_f\) of distinct cells in it are
\[
 \begin{aligned}
 H_f&=3X+4,\\
 \{i:\text{cell }i\text{ was scanned}\}&=[-16,3X+3b+5]\cap\mathbb Z,\\
 C_f&=3X+3b+22=N+2X+6.
 \end{aligned}
\]
In particular \(2X+6\) of the scanned cells contain zero at the end. The numbers of left and right moves are \((T-H_f)/2\) and \((T+H_f)/2\).

**Recovering absolute coordinates from the two lists.** Let \(k\) count scans in direction L when the left stack is empty. With stack lengths \(l,r\) the current cell is \(l-k\) if direction is R and \(l-k-1\) if direction is L. The cells scanned so far form the interval \([-k,l+r-k)\). Initially the interval is empty. On any step a scanned symbol is popped if present, then the new symbol is pushed on the opposite side from the move. If the scanned side was empty, this extends the stored interval by one cell in that direction. Otherwise its length is unchanged. In each case the new head differs by exactly the signed step. The induction also covers the last move into Z.

To determine \(k\) at the end, run the same computation with 17 explicit blanks initially stored on its left. Any finite run with initial padding \(j\) reproduces the unpadded result with exactly \(\max(0,j-k)\) extra blanks at the left end. This follows by induction, since only a scan of a missing left cell uses one of these blanks. For the actual run the 821-step prefix leaves seven explicit blanks beyond the header. Every decrement preserves them. The 24-step left-end rule consumes exactly two, verified with an arbitrary residual number of padded blanks. After two resets and the halt branch one is left. Hence \(\max(0,17-k)=1\) and \(k=16\).

The final left and right list lengths are \(3X+20\) and \(3b+2\) by the terminal word. Inserting these lengths gives the displayed formulas. The extra padding is used solely to prove the count. The machine still has an infinite blank tape.

The residues in section 8 give two further exact congruences. With \(m=2^{2^{63}-1}\) we have \(b\equiv-1\) and therefore
\[
 H_f\bmod m=27670116110564327667,\qquad
 C_f\bmod m=27670116110564327682.
\]
Indeed \(H_f+35+9(b+1)=3N\) and \(C_f+20+6(b+1)=3N\).

[ChampionSurvey.lean](ChampionSurvey.lean) proves the coordinate invariant, padding lemma, padded run, final interval and low residues. The principal theorems are `Champion.Survey.absolutePosition` and `Champion.Survey.positionResidues`. The extra 60 tests in [test_champion.py](test_champion.py) place a small terminal phase at header origin \(-14\), add the already stored interval to the set of literally scanned cells, and check the resulting interval, head position, direction count and final tape.
