# Exact shortcuts for the Fibonacci reader

## Scope and current result

The new reader jump has a Lean proof of **full cursor equality**. For a low cursor and any even-parity run of at least 20 pairs, one modular reduction and an 18-cell table return the cursor at the far endpoint. The odd-parity table certifies escape to the high cycle by a decreasing natural rank and returns the final cursor by an affine formula. The acceleration changes the cost of verifying a finite witness. No classification follows from a short run or from a benchmark.

| One-based row | [Snapshot](../../sources/515.txt) table | Role |
|---|---|---|
| 125 | `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` | Main producer/reader replay |
| 295 | `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | Same reader with different integer constants |
| 135 | `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | Separate logarithm and separation experiments |

## Even pairs

Use the definitions in [Map295](../../proof125/jumps/Map295.lean) and [Reset295](../../proof125/jumps/Reset295.lean). Write a cursor as \((r,y,t)\), with \(0\le r<6\), integral height \(y\), and pending count \(t\). Write \(F_u\) for a bit-width 2 read followed by a bit-width 1 read, both with parity \(u\). The existing `key_pair` lemma says that \(F_0\) translates

\[
 K(r,y,t)=(y-rM)\bmod 6M
\]

by \(-3P\) on the circle. Low means \(0\le y<5M\). The existing `reset_window` lemma gives equal cursors after 20 pairs when two low inputs have equal keys and residues below 6. In particular it permits a representative different from the original one in `reset`.

[EvenData.lean](EvenData.lean) supplies a piecewise affine section \(g\) of the key map. A leaf holds \((r,h,t)\) and returns \((r,x+h,t)\) on its half-open interval of keys \(x\). The 18 leaves cover \([0,6M)\). The decision tree has depth at most five. The certificate `even_checked` proves simultaneously

\[
 g(x)\text{ is low},\quad g(x).r<6,\quad K(g(x))=x,\quad
 F_0(g(x))=g((x-3P)\bmod 6M).
\]

The checker in [EvenChart.lean](EvenChart.lean) subdivides the domain into 24 slices. It tests the left endpoints, stability of the source and destination leaves, no wrap of the translated key inside a slice, and stability of both cuts using the original `coast_ok` theorem. All heights then translate by the exact displacement inside the slice. The last integer of \([a,b)\) has displacement \(b-a-1\). A cut equality belongs to the upper side. The proof of coverage does not require trusting the generator to sort the list.

Now \(s\) and \(g(K(s))\) have equal keys. For \(n\ge20\) their \(n\)-step images agree by synchronization at step 20 and determinism thereafter. Invariance of the section gives

\[
   F_0^n(s)=g((s.y-s.r\,M-3nP)\bmod 6M).
\]

This is `Check295.Jump.jumpEven_ok`. Its hypothesis `CompleteWindows` comes from the existing six band proofs. The equality includes the final pending count, which a subsequent multiplier-seven test can inspect.

For independent integer accounting the single division also gives the increase of level. If \(s.y-s.r\,M-3nP=6qM+x\) with \(0\le x<6M\), and the destination leaf has shift \(h=\alpha M\), the increase is \(\alpha-s.r-6q\). Here \(q\) uses floor division even when the numerator is negative.

## Odd pairs

Let \(\delta=6M-3P>0\). From \(r=4,y\ge5M\), both cuts are 1 and the tax on each step is 2. One odd pair therefore gives \((4,y+\delta,2)\) for any initial pending count. This cycle persists forever as an arithmetic map on pairs.

[OddData.lean](OddData.lean) proposes six decision trees with 150 leaves in total. A leaf assigns a positive rank \(k\) and corrected height \(Y=y+h\). For every low input at residue below 6, [OddChart.lean](OddChart.lean) verifies one of the following statements about \(s'=F_1(s)\).

* The new residue is 4, \(s'.y\ge5M\), and \(s'.y=Y+\delta\).
* The new cursor is low with residue below 6, has smaller rank, and has corrected height \(Y'=Y+\delta\).

The certificate checks 156 slices, using the same two cut positions as the real pair operation. It checks membership of the entire image in a destination leaf in the second case. Induction on \(n\) proves

\[
               F_1^n(s)=(4,Y+n\delta,2)\qquad (n>k).
\]

The strict comparison reserves at least one pair in the high cycle, so the last delay is known even if the cursor first enters the high cycle with another delay. The maximum generated rank is 24. The checker tests the rank at the actual input and does not assume any global bound on it.

## Composition with the original proof

[JumpLow.lean](JumpLow.lean) supplies `proposal_ok` with exactly the bound and endpoint obligations of the original `low_spec`. When the fast tests do not apply, the proposal consumes zero pairs and returns its input. The original dispatcher then executes one ordinary pair. The high-cycle proof is unchanged. A run that exhausts its fuel before finishing still fails. The precondition for accepting any result is the original successful check of all endpoints. Different fuel consumption can change which verification attempts finish, while every successful run still represents the same ordinary walk.
