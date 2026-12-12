# A power bound on occurrences inside the binary counters

## Statement

Continue \(x_0=8,\ x_{t+1}=\lfloor3x_t/2\rfloor\), and put
\(b=\log_2 3=1.5849625\ldots\). Read each \(x_t\) in ordinary binary
without leading zeros. For a fixed nonempty binary word \(w\), let
\(C_w(N)\) count its occurrences in the first \(N\) rows
\(x_0,\ldots,x_{N-1}\). Overlaps count, and an occurrence must fit
in one row.

**Theorem P.** For every fixed \(w\),
\[
                       C_w(N)\gg_w N^b. \tag{42}
\]
For every three-bit word, a concrete version is
\[
 C_w(N)\ \ge\ \frac{\lfloor N/48\rfloor^b}{6348}
        \quad\text{when }\lfloor N/48\rfloor\ge 2^{24}. \tag{43}
\]
The proof gives the same order of growth in blocks of consecutive
rows starting arbitrarily far out. The result counts positions inside
the counters. It does not give this bound for separate times, or
a frequency estimate for the successive low bits.

The idea to track equal-digit runs as small residues comes from
[Jessica Liu's AI-assisted paper on binary digits of powers of 3](https://aixiv.online/pdf/2612.03224),
in particular `4–7. Here the variable being multiplied by 3 can
start from any positive real. Small residues produce a family of
triangles. The main step is a finite packing inequality from
[Eggleston's triangle theorem](https://doi.org/10.1017/S0305004100027997).
It supplies the exponent \(\log_2 3\). A separate [finite counter
test](counter.md) turns large residues into any desired binary word.
No online proof assistant output is assumed.

## 1. A finite consequence of Eggleston's theorem

In coordinates \((x,y)\) a **positive triangle** of side \(l\) is a
translate of \(x\ge0,\ y\ge0,\ x+y\le l\). A **negative triangle**
is a translate of its negative. An invertible linear map sending
the coordinate vectors to unit vectors at an angle of 60 degrees
makes these equilateral triangles of opposite orientations.

**Packing fact.** If the rectangle \([0,cW]\times[0,W]\), with
\(c\) a positive integer, is tiled by finitely many positive and
negative triangles with disjoint interiors, then
\[
             \sum_{\text{negative pieces}} l^b \ \ge\ c^{b-1} W^b.
             \tag{44}
\]
Side contacts, including partial edges, are allowed.

**Proof.** First consider a square of side \(R\). A negative triangle
of side \(2R\) can be partitioned into this square and two negative
triangles of side \(R\), by using the square at its right-angle vertex
in our coordinates. Suppose the negative tiles in the square had
sum of \(b\)-th powers less than \(R^b\). With the two corner
triangles, the total over negative pieces would be less than
\(3R^b=(2R)^b\).

Keep the positive pieces as holes and substitute the same
partition inside each negative piece, scaled and translated.
Every ratio \(r_i\) of a negative child side to its parent is at
most \(1/2\). By strict inequality and continuity there is \(1<s<b\)
with \(\sum_i r_i^s<1\). At depth \(m\) the total of the \(s\)-th
powers of remaining diameters in equilateral coordinates is at most
\((2R)^s(\sum_i r_i^s)^m\), tending to zero. Besides these remaining
pieces the residual set has at most countably many line segments
from boundaries. Thus its Hausdorff dimension is at most \(s<b\).

This contradicts the lower bound \(b\) for a packing of an
equilateral triangle by oppositely oriented equilateral triangles.
For the precise version with open holes and touching boundaries see
[Maio and Ntalampekos, introduction, p. 1, reporting Eggleston's theorem](https://arxiv.org/pdf/2010.15000#page=1)
and [Falconer, *The Geometry of Fractal Sets*, §8.3](https://mate.dm.uba.ar/~umolter/materias/referencias/1.pdf#page=146).
This proves the square bound. Stack \(c\) copies of the given
rectangle to make a square of side \(cW\). Divide the square bound
by \(c\) to obtain (44). \(\square\)

## 2. A strip of real multiples of powers of 3

Fix any real \(U>0\), an integer \(W\ge2^{16}\), \(R=64W\) and
\(n=\lfloor R/b\rfloor\). Work in rows \(0\le t<n\). The integer
columns \(k\), possibly negative, are selected by
\[
   \tfrac12\le X(t,k)= U3^t/2^k < 2^{W-1}.
\]
There are exactly \(W\) columns in each row. Call a cell active
when its distance to the nearest integer is at least \(1/16\).
Write \(F\) for the number of active cells.

**Strip lemma.** Uniformly over \(U\),
\[
                              F\ge W^b/6. \tag{45}
\]

### Inactive cells make triangles

For the geometric construction first allow **all** \(t\ge0\),
using the same column test. An inactive cell has a unique nearest
integer \(m\ge1\). Divide both \(X(t,k)\) and \(m\) by
\(3^{\min(t,v_3(m))}2^{v_2(m)}\). This goes to a cell \((u,v)\)
in an earlier or equal row and a higher or equal column.
The divided integer \(m_0\) is odd, and when \(u>0\) it is
indivisible by 3. The divided real
\(X_0=X(u,v)=m_0+\delta\) remains in the strip, since
\(m_0\ge1,\ |\delta|<1/16\). Call \((u,v)\) the origin.

All cells with this origin are precisely
\[
    (t,k)=(u+j,v-h),\qquad j,h\in\mathbb Z_{\ge0},\qquad
       bj+h<L,
       \tag{46}
\]
where
\[
 L=\min\!\left(W-1-\log_2 X_0,\ \log_2\frac1{16|\delta|}\right)
 \in(0,W].
\]
Use \(+\infty\) in the second entry if \(\delta=0\).
Indeed the two constraints on \(3^j2^h X_0\) are the upper edge
of the strip and the error distance from \(3^j2^h m_0\). The
lower edge holds automatically. Conversely these conditions make
that integer the nearest one and the division recovers the origin,
including when \(u=0\) and \(3\mid m_0\).

Use only origins with \(u<n\). They obey the budget
\[
                      \sum \lceil L\rceil\le W+F+n . \tag{47}
\]
The row of each origin contains \(\lceil L\rceil\) cells of its
triangle. At \(u=0\) these rows together cost at most \(W\).
At \(u>0\) each of these cells has a nearest integer indivisible
by 3. Its value divided by 3, in row \(u-1\) and the same column,
has distance at least \((1-1/16)/3>1/16\) from every integer.
Hence this preceding cell is active if it stays in the strip.
The only possible exception has original value less than \(3/2\),
so it is within \(1/16\) of 1. At most one such column occurs per
row, since successive values differ by a factor 2. The preceding
cells so charged are distinct. This proves (47).

### Passing to an integer grid

Put \(x=bt,\ z=-k\). The array (46) lies in the positive triangle
with lower corner \((bu,-v)\) and side \(L\) in \((x,z)\)-coordinates.
The large continuous triangles need not be disjoint. Shrink each
at its sloping edge by 3, dropping empty ones. The smaller closed
triangles are disjoint. Otherwise round an intersection point up in
\(x\) to a multiple of \(b\), and up in \(z\) to an integer.
This adds less than \(b+1<3\) to their sum, giving a common cell
in (46). This argument can use a row beyond the last observed row,
which is why the origins were defined on the whole forward array.

Let \(A=\log_2(2U)\) and use \((x,y)\) with
\(y=W-A-(x+z)\). This is area preserving and maps the strip to
\(0<y\le W\). The triangle at \((u,v)\), after shrinking, has
\[
       x\ge bu,\quad y\ge P-bu-L+3,\quad x+y\le P,
       \qquad P=W-A+v.
\]
It is still positive. Round both lower bounds up and the last
upper bound down to integers, dropping nonpositive sides. The
resulting triangle is contained in the earlier one, with side
at least \(L-6\) if this is positive. It lies in \(0\le y\le W\).
Clip at \(x=R\). Write \(\mathcal A_i\) for the clipped area
arising from origin \(i\), zero if dropped.

If origin \(i\) contributes \(c_i\) cells before time \(n\),
\[
                    b c_i\le \mathcal A_i+9L_i+2. \tag{48}
\]
Indeed at age \(j\) there are
\(\lceil(L_i-bj)_+\rceil\) cells. Before \(x=bn\) the left sums
for the decreasing width function exceed its integral by at most
\(b L_i\), and rounding up costs at most
\(b\lceil L_i/b\rceil\le L_i+b\) more. The integral is the area
of the original triangle up to this cut. Shrinking and rounding
lose at most \(6L_i\) of its full area by the side bound. Clipping
at \(R\ge bn\) cannot increase the loss relative to that integral.
This proves (48).

Consequently the uncovered area \(E\) in the rectangle is at most
\[
 E=RW-\sum_i\mathcal A_i
 \le (R-bn)W+bF+11(W+F+n)\le13(F+n+W), \tag{49}
\]
using \(\sum_i c_i=nW-F\), (47) and \(R-bn<b<2\).
Every retained edge lies on an integer coordinate line or a line
\(x+y=\text{integer}\). Thus the uncovered part can be tiled by
unit triangles of both signs, with total negative cost at most \(2E\).

### The final cut

An integer triangle crossing \(x=R\) becomes a trapezoid. Write
\(h>0\) for its horizontal width in the rectangle and \(r>0\)
for its vertical cross-section at \(R\). Both are integers.
It tiles by a positive triangle of side \(h\) and a rectangle
\(h\) by \(r\). The latter tiles with negative cost at most
\(h^b+r^b\). Indeed remove a square of the shorter side, split
it into a positive and negative triangle, and induct on \(h+r\).
For \(h\ge r\) the inequality needed is
\(r^b+(h-r)^b\le h^b\). Zero sides cost nothing.

Across the crossing triangles \(\sum r\le W\), so
\(\sum r^b\le W^b\). Arrange the widths \(h_i\) in decreasing
order. On the line \(x=R-h_i\) the first \(i\) triangles have
vertical cross-sections of length at least \(h_i\) each.
Their interiors do not overlap, so \(h_i\le W/i\) (equivalently
take the right limit at this line). Therefore
\(\sum h_i^b\le W^b(1+1/(b-1))<3W^b\).
The total extra negative cost of all clipped pieces is below \(4W^b\).

Apply (44) with \(c=64\) to the completed tiling. By (49),
\[
 (3/2)^6 W^b=64^{b-1}W^b\le26(F+n+W)+4W^b.
\]
Now \(n<43W\), \(W^{b-1}\ge(3/2)^{16}\), and
\((3/2)^6-4>7\). This gives
\(F\ge 7W^b/26-44W\ge W^b/6\), proving (45). \(\square\)

## 3. Applying the strip to the orbit of 8

Use the constant \(7\le\beta\le8\) and the even-base version of
[the finite test (31)](counter.md). Let \(D,M,K\) be its constants
for \(w\) in base 2. In particular for \(p\ge K\),
\[
   \left\|D\beta(3/2)^s/2^p\right\|\ge1/16
\]
forces an occurrence in some row \(x_{s+v}\) at top index \(p-u\),
where \(0\le u,v\le M\). An occurrence at top index \(j\) uses
digits \([j-|w|,j)\) from the low end. In that test the real
argument before multiplying by \(D\) is
\(\theta=\beta(3/2)^s/2^p\). Thus the threshold \(1/16\) here is
exactly the one in (31), without an extra rounding error.

Take any integer start \(T\ge2(W+K)\) and
\(U=D\beta(3/2)^T\). For a strip cell set \(s=T+t,\ p=k-t\).
Then
\[
 X(t,k)=D\beta(3/2)^s/2^p,\qquad
 \log_2(2D\beta(3/2)^s)-W<p\le\log_2(2D\beta(3/2)^s).
\]
In particular \(p\ge K\) since \(\log_2(3/2)>1/2\).
Discard columns for which \(p\) exceeds the actual binary length
of \(x_s\). There are at most \(\lceil\log_2(2D)\rceil\) such
columns per row by \(x_s\ge\beta(3/2)^s\). Every remaining hit
fits in its row since the states increase. Each output occurrence
can arise from at most \((M+1)^2\) input cells, because \(u,v\)
and the output row and top index determine \(t,k\).

It follows from (45) that the \(n+M\) rows beginning at \(T\)
contain at least
\[
          \frac{W^b/6-n\lceil\log_2(2D)\rceil}{(M+1)^2}
          \tag{50}
\]
occurrences. With \(W=\lfloor N/48\rfloor,\ T=2(W+K)\),
these rows fit in the first \(N\) for sufficiently large \(N\).
This proves (42), since \(b>1\). For three-bit words use
\(D\le695520,\ M=22,\ K=33\) as certified by the
[integer interval tests](counter-output.json). Then
\(\lceil\log_2(2D)\rceil\le21\) and
\(21n\le21\cdot43W\le W^b/12\) for \(W\ge2^{24}\).
Also \(T+n+M<45W+88\le48W\). This gives (43). \(\square\)

The strip estimate is independent of a typical-seed hypothesis
and of the quantitative Subspace Theorem. The use of a high digit
band is essential to this proof. The lower bound does not control
which of the time rows have a zero in the units position.
