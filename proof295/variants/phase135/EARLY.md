# The first two distant multiplier-seven entries are safe

Sections 1–3 of [the phase proof](ANALYSIS.md) list the first three large writer tests after level 1200. They occur at levels \(R-30,R-17,R\) with \(R=588414686\), and each writes an entry of multiplier 7. The terminal window in that proof concerns the third of those entries.

**Proposition.** If the reader reaches either of the first two entries, it passes safely over it. This holds even allowing the earlier exceptional groups in section 4 of the phase proof. We do not assume the absence of exact integer strip hits elsewhere.

Run `python3 -B early_sevens.py` in this directory. [The verifier](early_sevens.py) uses integer and rational arithmetic. No 408-million-bit phase is needed. For each of the two writer rows consider the run of single outputs beginning with the immediately preceding up. At the reader boundary before this run, the verified bounds are

| Producer level \(r\) of large test | \(n+3p\bmod 6\) | Lower \(y/F_{r+3}\) | Upper \(y/F_{r+3}\) |
|---:|---:|---:|---:|
| 588414656 | 5 | 0.108167118080 | 0.108167118095 |
| 588414669 | 4 | 0.071212821861 | 0.071212821862 |

These quantities are so large before division by \(F_{r+3}\) that every pending test in the run is strictly small. This proves the proposition. The argument permits a termination elsewhere, including during processing of a modified or merged front.

## 1. A short list of blocks

We use the original writer and reader of the phase proof. In particular \(y=n-C-eL,\ L=\log_\phi2,\ D_d=\log_\phi d,\ H(n)=F_{n+5}-n,\ B_n=F_{n+3}-2,\ W_n=B_n+1\). Set \(K=272334777\). Save the first reader's states on the successive input indices \(K-60\) through \(K-6\). These were individual steps at the end of the cycle calculation in section 1 of the phase proof. All are successive entries of an odd pair block produced at level 38.

To obtain the values modulo 12, `front_residues` evaluates the affine sum program at index \(K-60\), subtracting the difference between the total of original entries and the physical queue sum. It then uses 30 pairs of the ordinary row formulas directly and checks the sum at index \(K\). Only these residues and Fibonacci residues modulo 12 are needed to compute each pair count modulo 6. Widths and gaps below are treated as residues when computing such a count.

The saved states determine 82 consecutive blocks of output. Each consists of at most eight individual entries (called singletons below) and a run of \(k\) pairs at one level \(r\). The last pair run has constant parity \(u=W_{r+1}\bmod 2\) in both halves. To check this, put \(a=B_{r-1},b=B_r\). The required incoming sum parity for the first pair is \(q\equiv x+a\pmod2\), and the pair formula leaves that same parity after \(x\mapsto x+2\). The verifier checks the required parity for every block. Thus both emissions have parity \(b+a+1\). The two types of blocks are as follows.

* For a pending test at \(r\), first include the up from \(r-1\). It follows an overshoot with \(x=W_{r-1}+1\) and sum parity \(x+B_{r-2}\), so the up has parity \(B_{r-2}-1\) and leaves sum parity \(W_{r-1}\). Then include the two or four outputs of the test on \(V+j\). The inequalities on \(y-(t-j)\) in `blocks` choose its row with strict margins. The register at the beginning of the pair run is 2 or 4. Hence \(k=\lceil(W_r-x)/2\rceil\) and
  \[
                    k/F_{r+4}=1/(2\phi)+\epsilon.
  \]
* For a take at reader level \(n\), include its output and every up through the crossing level \(r=m=n'-t'\). The take starts at equality, with sum parity \(W_n+B_{n-1}\) from the preceding pair. The verifier propagates the register residue through these operations. At the pair run
  \[
   W_m-x=H(m)-H(n)-V-t-2,\qquad k=\left\lceil\frac{W_m-x}{2}\right\rceil,
  \]
  so
  \[
           k/F_{m+4}=\frac{\phi}{2}
           \left(1-\phi^{n-m}(1+d\phi^{-y})\right)+\epsilon .
  \]

Both preceding-parity assertions also follow at the first block by the original first reader. Its previous crossing or pending test includes pairs, since a nontrivial first-pass crossing has separation much greater than one in the true integer gap at these levels. The exact parity is restored after just one pair. In the second formula \(V\) is the original entry, so \(V+t\) includes the pending increments. When propagating a singleton \(dq+h\) with old-entry correction \(j'\), `emit` uses the parity of \(dq+h\) and adds \(j'\) to the updated sum. These are the same corrections as in the [row table](../../reader/Queue295.lean).

In both expressions \(|\epsilon|<10^{-30}\) from Binet's formula, the relative value errors below \(2^{-4500}\), and the bounded rounding in the ceiling. All relevant \(r>588414580\). The first reader's \(y\) values have error below \(2^{-100}\) by section 1 of the phase proof. The code brackets \(y\) with \(2^{-90}\) allowance, uses integer roots to bound \(\phi^y\) as in [the time estimate](UPPER.md), and adds \(10^{-23}\) at each end of the resulting \(k/F_{r+4}\) intervals. It verifies all lower endpoints above \(10^{-6}\) and all upper endpoints below \(1/3\). Thus a positive, extremely long pair run really does occur after each singleton segment.

## 2. Dynamics inside a pair run

Write \(z=n+3p\bmod6\) and let \(\delta(a)=\operatorname{delay}(a,0)\). For a single entry of parity \(u\), after a crossing of size \(k'\) the update is
\[
 z'=z+k'+3u+\delta(z+k'+3u)\pmod6,\qquad
 y'=y+k'+\delta(z+k'+3u)-\log_2(d+1)L .
\]
The formulas use only the six residues. At a pair boundary with \(y\ge10\) the two crossings in that pair are both of size 1. The first can lower \(y\) by less than 2 and both tests stay far from any exceptional strip. The code `cycles` applies the high rule to each possible state and checks a six-pair period after six pairs. For \(k\ge6\) successive high pairs the outgoing residue is determined by \(z,u,k\bmod6\), and the change of \(y\) differs by at most 6 from
\[
                       (a-3L)k,
 \qquad
 a=\begin{cases}
 4,&u=0,\\
 6,&u=1,\ z=0,4,\\
 3,&u=1,\ z=1,2,3,5 .
 \end{cases}
\]
Indeed for each residue of \(k\) the code checks both the outgoing state and the total advance at \(6+(k\bmod6)\) and after six further pairs. For \(k<6\) a bound of 20 on the error suffices directly.

After dropping below 10, the even case stays bounded. Apply the even drift bound of section 5 of the phase proof to the remaining pairs, allowing for an aligned cut that consumes one more entry. The odd case needs a stronger conclusion.

**Odd blocks escape quickly.** If \(0\le y\le16\) in a constant odd block, starting on either half, then within 70 entries either a halt occurs or a pair begins with \(z=4,\ y\ge8\), provided the block continues that long. At such a beginning the successive crossings are forced, each half keeps \(z=4\), and each pair increases \(y\) by \(6-3L>0\).

Here is the finite interval proof implemented by `odd_escape`. Start each residue with \([0,16]\). Split it at the ordinary crossing cuts, including both alternatives within \(2^{-90}\) of a cut. Propagate by the single-entry rule and allow \(2^{-90}\) error on each update. The lower bound \(y'\ge t'\) still applies. In a shift group the intermediate bit is the parity including the one-unit perturbation, so its true value need not equal the ordinary bit. For a successful shift at \(v=B_r+1\), however, the **next** multiplier in an odd pair run is 1 or 3. A shift from 1 to 3 would halt because the ratio 6 exceeds \(\phi^3\). A shift from 3 to 1 carries a unit from the first crossing to the second. These two opposite changes to parity must be included when propagating this possibility.

For this reason the code offers **two additional kinds** of two-entry transitions.

* A merge can only occur within \(2^{-90}\) of \(D_d+1+j'\) with \(j'\in\{-1,0,1,2\}\), corresponding to the \(z-1\) or \(b\) strips in section 4 of the phase proof. In this statement \(z-1\) denotes the upper Fibonacci endpoint from that section. The merged pair has combined ideal multiplier 7 and keeps the bit fixed, so we use the cuts for 7 with no bit flip.
* For \(j'=1,2\) we also allow a shift. Each of the two successive items now keeps the bit fixed because of the opposite one-unit perturbations. The cut error allowance covers these single units and the previous value errors. It is safe to include this possibility even for a shift that would actually halt.

The first-passage cuts of a grouped crossing and its lower bound on \(y'\) are those of the phase proof. Thus the numerical tolerance is many orders of magnitude larger than the actual error of any individual comparison here, even for a perturbed item. Combining intersecting intervals can enlarge the states represented. Remove a state only at the start of a 3 when \(z=4\) and \(y\ge8\), splitting an interval there if necessary. The work lists are empty at consecutive offsets 69 and 70 for a 3 start, and 70 and 71 for a 1 start. Since no operation consumes more than two entries, this proves the assertion.

## 3. Transport between blocks

At the start of each singleton segment use the first grouped boundary at or after that cut. A displacement by one entry across the cut can only follow a merge or shift. It then ends with \(y<24\). A boundary with \(y\ge100\) is therefore exactly on the cut. For each \(z\) store an enclosing interval for \(y/F_{r+4}\), with \(r\) the level of the block just completed. Change its units for the next block by the factor \(\phi^{r-r'}\), enclosing the Binet errors. At the very first cut use the unit of the first block and \([0,64]\) for all residues. Indeed the number of entries written up to that cut is at most
\[
       r+K+8K+\sum_{j=1}^r F_{j+3}<2F_{r+4}
\]
by counting ups, takes, test outputs and at most one pair run per level. The reader begins at 7132 after 3076 items, and its subsequent level advances by at most 14 per group. This also bounds \(y\) at that cut and covers the four seeds and a possible one-entry displacement.

To justify the interval operations of `transport`, first work in **unscaled** units. Each singleton run has length at most eight. If the incoming \(y\ge100\), all the singleton crossings are forced, so their exact residue changes follow `force` and the total \(y\) change is below 40 in magnitude. A smaller incoming \(y\) can reach the pair run with \(y\le240\), aligned at either half of the first pair. This follows from the maximum group advance 14, allowing for a group straddling the cut. In the following cases an error of \(10^5\) in \(y\) is ample.

* For such a smaller start, an even run ends with bounded \(y\) by the even drift estimate. An odd run ends in residue 4 with \(y\) within \(10^5\) of \((6-3L)k\). Indeed if the first item is a 1 with \(y>16\), process it as a forced step to reach a pair boundary. While high and in the decreasing case, the decline rate exceeds 1 per pair up to an additive error of 20. Thus within 300 pairs the trajectory is either in the increasing case or in the range of the 70-entry escape proof. In the increasing case it is at residue 4 after at most one pair. These runs have far more than 400 pairs.
* For a high start set \(X=y+(a-3L)k\), using the residue after the singleton segment and \(a\) from section 2. If the pair run remains high, the predicted residue is exact and the final \(y\) differs from \(X\) by at most 60. This covers the increasing case. In either decreasing case, the only other possibility is a first pair boundary with \(y<10\) after \(j\) pairs. Then \(|y+(a-3L)j|\le 70\) using the *incoming* \(y\), and \(X\le70\).
* After such a drop an even block ends boundedly. In an odd block with at least 70 full entries left, use the escape proof. The endpoint has residue 4 and \(y\) within \(10^5\) of
  \[
                       \max(0,-X)\frac{6-3L}{3L-3}.
  \]
  This is obtained by substituting \(k-j\) for the length of the final increasing run, up to the bounded length of the escape. If fewer than 70 entries remain, both \(|X|\) and the possible aligned outgoing \(y\) are below \(10^5\), with unspecified residue.

All errors above are smaller than \(10^{-23}\) after normalization. For example \(F_{r+4}>2^{200000000}\) throughout the transport. The code encloses these errors with `WIGGLE`, including the choice of branches at zero, and rounds the resulting intervals outwards in units of \(10^{-24}\). A bounded endpoint is offered to every residue. When there are several ways to reach a residue, their intervals are combined by taking the outer endpoints.

At the two desired singleton segments only one incoming residue remains in each case. The previous block is at level \(r-1\), hence the denominator \(F_{r+3}\) used in the table. Each incoming lower bound exceeds \(0.05\) in that scale, proving the entries are strictly safe as asserted.
