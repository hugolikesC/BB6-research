# A direct count of words across the leading digits, in every base

## Statements

Let \(x_0=8,\ x_{t+1}=\lfloor3x_t/2\rfloor\) be the continued
orbit. Fix an integer \(B\ge2\) and a nonempty word \(w\) of
base-\(B\) digits. Count occurrences inside the first \(N\)
most significant digits of each ordinary, unpadded \(x_t\) for
\(S\le t<S+N\), taking the whole state when it has fewer digits.
Write \(C_w(S,N)\) for the total. Overlaps count separately.

**Theorem B1.** With \(m=\lceil\log_2 B\rceil\), uniformly for
all integer \(S\ge0\) and all sufficiently large \(N\),
\[
 C_w(S,N)\gg_{B,w}
 \begin{cases}
    N^{1+1/(8192m)} & \gcd(B,6)>1,\\
    N\exp\big(\sqrt{\log(5/4)\log N}\big)&\gcd(B,6)=1 .
 \end{cases} \tag{55}
\]
Here and below \(\log\) without a base is natural. For
\(B=2^a3^d,\ a+d>0\), the [triangle argument](packing.md) gives
the stronger exponent \(\log_2 3\). For example (55) also gives
a power for **decimal** words. This theorem concerns positions
inside the counters. It does not count parity tests at separate
times.

The proof uses the [finite test from the counter proof](counter.md),
with a smaller error threshold. For even bases only Furstenberg's
circle theorem is needed for its existence. Once a finite test
is supplied, the rest is elementary. The geometric argument uses
the small-residue idea described and credited in [the triangle
proof](packing.md). Here the possible shapes in different bases
can have several distinct slopes. We work directly with integer
columns and count gaps between their intervals. The proof does
not require a triangle packing theorem or the Subspace Theorem.

## 1. The strip and its intervals

Set
\[
 \theta=\log_B(3/2),\quad \mu=1/(2m),\quad
 \eta=1/(16B),\quad a=v_2(B),\quad d=v_3(B).
\]
Let \(U>0\) be arbitrary real, \(R,W\) positive integers. In rows
\(0\le t<R\), select the integer columns \(k\) with
\[
         1/2\le X(t,k)=U(3/2)^t/B^k<B^W/2.
\]
Each row has \(W\) columns. Call a cell active when
\(\|X(t,k)\|\ge\eta\), where \(\|\cdot\|\) is distance to the
nearest integer. Let \(F\) be the total number active.

For an inactive cell with nearest integer \(z\ge1\), give it
the positive rational label
\[
                   q=z(2/3)^t B^k .
\]
Use only the finitely many labels that actually occur. Write
\(A_0=\log_B(2U)\) and define
\[
 \gamma_q=\max\{A_0-W,\ \log_B(|U-q|/\eta)\}
\]
with the second term \(-\infty\) when \(U=q\).
For each \(q\), when \(a=0\) restrict to \(t\le v_2(q)\), and
when \(d=0\) restrict to \(t\ge-v_3(q)\). On the allowed rows set
\[
 r_q(t)=
  \min\left\{
 \frac{v_2(q)-t}{a},\
 \frac{v_3(q)+t}{d},\
 \min_{\substack{p\mid B\\p>3}}\frac{v_p(q)}{v_p(B)}
       \right\}-\theta t, \tag{56}
\]
where \(p\) ranges over primes. Omit terms with zero denominator
and empty minima. The cells of this label are **exactly** the
integer interval
\[
                \gamma_q+\theta t<k\le r_q(t)+\theta t. \tag{57}
\]
Indeed, the lower bound imposes both the upper strip limit and
\(|X-q(3/2)^t B^{-k}|<\eta\). The other bounds say that
\(q(3/2)^t B^{-k}\) is an integer. At primes outside \(6B\),
the valuations are automatically nonnegative since \(q\) occurs.
The positive integer is then the nearest integer, and its distance
guarantees \(X>1/2\). In particular every nonempty interval is
inside the strip and intervals of different labels are disjoint.

Each row's number of nonempty intervals is at most one plus
its number of active cells. In fact for the last cell of a
label in that row, \(B\) cannot divide \(z\), or dividing both
the real and integer by \(B\) gives another cell of this label.
The next column, if in the strip, has distance at least
\((1-\eta)/B>\eta\) from the integers. The last cells charge
distinct active cells or the single edge of the row.

Call a row a **core row** of \(q\) when it is allowed and
\(r_q(t)-\gamma_q\ge1\). These rows form an interval of integers
by concavity. Let \(l_q\) be their number. In each core row there
is at least one cell of \(q\). A nonempty interval outside the
core has just one cell. Thus
\[
  P=\sum_q l_q\le F+R,\qquad
  \#\{\text{cells outside all cores}\}\le2F+R . \tag{58}
\]
The second count includes the active cells.

## 2. Gaps between selected intervals

The function \(r_q\) has at most three affine pieces. Their
slopes, when present, are \(-1/a-\theta,\ 1/d-\theta,\ -\theta\).
Each has absolute value in \([\mu,2]\). Indeed
\(\theta=\log_2(3/2)/\log_2 B>\mu\) and when \(d>0\),
\(1/d\ge\log_B3\), giving \(1/d-\theta\ge\log_B2\).

Set \(s_0=128/\mu,\ \alpha=\mu/64,\ c=\alpha/2\).
For a real scale \(s\ge s_0\) consider only cores with \(l_q\ge s\).
Let \(P_s=\sum_{l_q\ge s}l_q\) and \(E_s\) be the number of cells of
the rectangle outside these selected cores.

**Gap lemma.** At least \(P_s/2\) of the selected row intervals
are followed by a gap of at least \(\alpha s\) columns before
the next selected interval in that row, or before the row ends.
Thus
\[
                         E_s\ge c sP_s . \tag{59}
\]

**Proof.** The intervals present in any row are ordered by their
constant \(\gamma_q\)'s. Simultaneously present intervals cannot
tie at the lower end since then they share their first cell.
Use a terminal marker with parameter \(A_0\) in every row. It
plays the role of the next lower bound after the last interval.
If there are \(J\) selected cores, at most \(3J\) different ordered
adjacent pairs occur across the sweep through all rows, counting
only pairs starting in a selected core. Each core enters once and
exits once. Inserting a core in the fixed order creates at most
two pairs and deleting it creates at most one. Tied changes may
be processed by removing departures before inserting arrivals.

For any such pair \(q,q'\) its gap equals
\(\lfloor\gamma_{q'}+\theta t\rfloor-
 \lfloor r_q(t)+\theta t\rfloor\), using \(\gamma_{q'}=A_0\)
for the marker. A gap below \(\alpha s\) implies
\[
                  -1<\gamma_{q'}-r_q(t)<\alpha s+1 .
\]
This can happen on at most \(3(1+(\alpha s+2)/\mu)\) integer
rows by the slope bounds. The total of these short gaps is at
most \(9J(1+(\alpha s+2)/\mu)\le Js/2\le P_s/2\) **in number**.
The long gaps are disjoint within each row and consist of
unselected cells. This proves (59). \(\square\)

## 3. A power when 2 or 3 divides the base

Take \(R=(8/c)W=2048m W\). Apart from cores ending in the last
row if \(a>0\), or beginning in the first row if \(a=0,d>0\),
a core of positive length \(l\) has at most \(4l\) cells in
each of its rows. In the first case the row immediately after
the core is allowed by the time constraints but has
\(r_q-\gamma_q<1\). In the second case use the row immediately
before the core. The slope bound 2 gives width less than \(1+2l\)
throughout, hence at most \(4l\) integer cells per row.

For \(s_0\le s\le W\), the short cores with the indicated boundary
exception occupy at most \(\lceil s\rceil W\le2sW\) cells, since
they all lie at the same end. Hence
\[
    E_s\le 2F+R+4\sum_{0<l_q<s}l_q^2+2sW .
\]
Since each selected interval has at most \(W\) cells, we also
have \(E_s\ge RW-WP_s\). Combining with (59) gives
\[
 2F+R+4\sum_{0<l_q<s}l_q^2\ \ge\ (c/2)sP_s. \tag{60}
\]
Indeed when \(P_s\ge4W/c\) subtract \(2sW\) from (59).
Otherwise \(RW-WP_s-2sW\ge(4/c-2)W^2\ge(c/2)sP_s\).

Put \(\delta=c/32=1/(8192m)\),
\(T=\sum_q l_q\min(l_q,W)^\delta\). Multiply (60) by
\(s^{\delta-2}\) and integrate from \(s_0\) to \(W\).
On the left the constant term contributes at most \(2(2F+R)\).
An individual \(0<l<W\) contributes at most
\(4l^2\int_l^\infty s^{\delta-2}\,ds\le8l^{1+\delta}\).
The right side is at least
\[
              \frac{c}{2\delta}(T-s_0^\delta P)
               =16(T-s_0^\delta P).
\]
Since \(s_0^\delta=(256m)^{1/(8192m)}\le2\), (58) yields
\(T\le5(F+R)\).

All cores of length \(l\ge W\) have area in cells at most \(Wl\).
The shorter ones have at most \(4l^2\) except for cores at the
specified end, which together cost at most \(W^2\). Thus
\[
 RW-W^2\le 2F+R+4W^{1-\delta}T\le22 W^{1-\delta}(F+R).
\]
We have proved uniformly over \(U>0\), for \(W\ge s_0\),
\[
       F\ \ge\ (R-W)W^\delta/22-R,\qquad R=2048m W .
       \tag{61}
\]
For example \(W^\delta\ge88\) suffices for \(F\ge RW^\delta/88\).

## 4. A different bound when \(B\) is coprime to 6

Take \(R=W\). Now both time restrictions in (56) occur. A core
can have many cells even in a very short time interval, so we
use another count. For each nonempty core let \(h_q\) be the
number of cells in its first row. The upper integer cut in (57)
is constant and the lower cut is nondecreasing. Consequently
\(h_q\) bounds the cell count in **every** row of this core.
The first row is \(u=\max(0,-v_3(q))\), since the real width
is decreasing. We have
\[
                         \sum h_q\le F+W. \tag{62}
\]
Indeed the cores starting at 0 use at most \(W\) cells there.
At \(u>0\) the nearest integer \(z\) in any cell of a starting
core is indivisible by 3, since \(3\nmid B\) and \(v_3(q)+u=0\).
The preceding row in the same column has value \(2X/3\) at
distance at least \((1-2\eta)/3>\eta\) from every integer.
It lies in the strip since \(X>1-\eta\) and the upper bound
only improves. All these predecessor cells are distinct.

Let \(H=(F+W)/W\ge1,\ K_0=\lceil64 H/\alpha\rceil\). In particular
\(K_0\ge s_0\). We show that
\[
     H\ \ge\ \tfrac12(5/4)^{\lfloor\log_{K_0} W\rfloor-1}. \tag{63}
\]
If \(K_0>W\) this is immediate. Otherwise at scale \(s=W/K_0\)
the cells outside the selected cores number at most
\(2HW+(W/K_0)HW\) by (58) and (62), since each short core
has at most \(l_q h_q\) cells. This is at most \(W^2/2\):
use \(H\le\alpha K_0/64\le\alpha W/64\). Thus
\(P_{W/K_0}\ge W/2\). Here the definitions of \(P_s,E_s\)
apply for all \(s>0\), with (59) used only when \(s\ge s_0\).

Suppose \(s\ge K_0\) and \(P_s\ge W/2\).
By the gap lemma there are at least \(P_s/2\) disjoint gaps
of length at least \(\alpha s\) following selected intervals,
counted over all rows. The cells outside cores or belonging to
cores with \(l_q<s/K_0\) number at most
\[
       2HW+(s/K_0)HW
       \le 3sHW/K_0\le 3\alpha sW/64
       \le (6/64)\alpha sP_s .
\]
Fewer than \(P_s/4\) long gaps can be filled solely with these
cells. Each remaining long gap contains an interval of a core
with \(s/K_0\le l_q<s\). An interval of such a core in one row
can contribute to at most one gap, by disjointness and contiguity.
Therefore
\[
                      P_{s/K_0}\ge(5/4)P_s .
\]
Starting at \(W/K_0\) and applying this
\(\lfloor\log_{K_0} W\rfloor-1\) times proves (63) by \(P\le HW\).

We have \(2(5/4)^2H\le K_0\le8193mH\). Taking logs in (63)
gives \((\log K_0)^2\ge\log(5/4)\log W\), hence
\[
            F\ \ge\
 W\left(\frac{\exp(\sqrt{\log(5/4)\log W})}{8193m}-1\right).
             \tag{64}
\]
This estimate holds uniformly over \(U>0\). Its growth exceeds
\(W\) times every fixed power of \(\log W\) asymptotically.

## 5. From active cells to actual digits

Use \(g_t=\beta(3/2)^t\), \(g_t\le x_t\le g_t+1\),
\(7\le\beta\le8\), and the [finite test (31)](counter.md)
with threshold \(\eta\) in place of \(1/16\). The same compact
cover argument applies. Choose constants \(D,M,K\) so that
\[
         p\ge K,\qquad \|Dg_j/B^p\|\ge\eta
\]
force an occurrence in \(x_{j+v}\) at a top index \(p-u\),
\(0\le u,v\le M,\ p-u\ge|w|\). Here a word with top index \(r\)
uses positions \([r-|w|,r)\) counted from the units digit.
Only the second alternative in (31) and its real rounding
margin are used.

Write \(R=L W\), so \(L=2048m\) or 1 as above. For large \(N\)
choose
\[
 W=\lfloor N/(L+4m+1)\rfloor,\qquad
 T=S+\left\lceil(W+K)/\theta\right\rceil,\qquad U=Dg_T .
\]
Then \(T+R+M\le S+N\) for sufficiently large \(N\) since
\(\theta>1/(2m)\). The selected columns at \(j=T+t\) satisfy
\[
    \log_B(2Dg_j)-W< k\le\log_B(2Dg_j),
\]
so \(k\ge K\). Drop columns with \(k>\operatorname{len}_B(x_j)\),
at most \(\lceil\log_B(2D)\rceil\) per row, since
\(X=Dg_j/B^k<D\) on these. Every remaining active cell gives an
occurrence with \(p=k\) as above, and it fits in its row since
\(x_{j+v}\ge x_j\). Its lowest position is at least
\(k-M-|w|\). Thus its distance from the leading end, including
its whole length, is at most \(W+O_{B,w}(1)\), by
\(x_{j+v}\le(3/2)^M g_j+1\). Each occurrence is charged at most
\((M+1)^2\) times, since \(u,v\) recover the input row and column
given the output. We have proved
\[
 C_w(S,N)\ge\frac{F-R\lceil\log_B(2D)\rceil}{(M+1)^2}.
\]
Apply (61) and (64). As \(W\) is a fixed positive fraction of
\(N\) up to rounding, \(\sqrt{\log N}-\sqrt{\log W}=o(1)\).
This gives (55). \(\square\)

Both (61) and (64) count near-integer failures for arbitrary
positive real inputs. The deduction for the orbit of 8 uses
its bounded error from the real orbit. Neither estimate gives
a bound for the number of active cells in a specified single
column.

## 6. Tests

Run `python3 -B check_bands.py` for [the recorded output](bands-output.json).
[The tests](check_bands.py) compare direct nearest integers against
(56)–(57), check the time endpoints and cell budgets, and include
both equality at the activity threshold and exact integer values.
For small strips they check every cell. They also take a subset
of five labels for a binary input with widely separated bits
and check the gap lemma at scales from 256 to 1024. At this larger
size the selected intervals are obtained arithmetically from the
labels without enumerating all other cells. The gap lemma uses
only the disjointness of the selected intervals and their shapes.
These tests do not establish the asymptotic estimates.
