#!/usr/bin/env python3
"""Construct comparison trees for the 125 and 295 reader parameters.

No floating-point values or tolerances. All generator outputs are proposals.
The Lean proofs use only finite inequalities and the existing window theorem.
"""
import re
import sys
from bisect import bisect_right
from pathlib import Path
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(60000)
ROOT = Path(__file__).resolve().parents[2]
TAU = (1, 1, 2, 0, 0, 0)


def geo(line):
    assert line in (125, 295)
    src = (ROOT / f"review/orbit{line}/Geo295.lean").read_text()
    def value(name):
        return int(re.search(rf"def {name} : (?:Int|Nat) := (\d+)", src)[1])
    return [value(name) for name in ("M", "P", "D3", "A", "D7", "C", "q")]


class Lin(NamedTuple):
    """Coefficients of M, P and D3 in a cut position."""
    m: int = 0
    p: int = 0
    d: int = 0

    def __add__(self, o):
        return Lin(self.m + o.m, self.p + o.p, self.d + o.d)

    def __sub__(self, o):
        return Lin(self.m - o.m, self.p - o.p, self.d - o.d)

    def __rmul__(self, a):
        return Lin(a * self.m, a * self.p, a * self.d)

    def lean(self):
        parts = []
        for k, v in zip(self, ("M", "P", "D3")):
            if k:
                parts.append(("+" if k > 0 else "-") +
                             (str(abs(k)) + "*" if abs(k) > 1 else "") + v)
        return "".join(parts).lstrip("+") or "0"


M, P, D3 = Lin(1), Lin(0, 1), Lin(0, 0, 1)
ZERO = Lin()


class Params:
    def __init__(self, line):
        self.m, self.p, self.d, self.a, self.d7, self.c, self.q = geo(line)
        self.line = line
        self.mod = 6 * self.m

    def ev(self, x):
        return x.m*self.m + x.p*self.p + x.d*self.d

    def modulo(self, x):
        return x - (self.ev(x) // self.mod) * (6*M)

    def follow(self, r, x, end, u, n, stop_on_escape=False):
        """Walk on a maximal right-hand interval from x, clipping as needed."""
        y = x
        for i in range(n):
            for b, thresholds in ((2, (D3-M, D3+M)), (1, (M,))):
                k = 1
                for cut in thresholds:
                    if self.ev(y) < self.ev(cut):
                        k += 1
                        end = min(end, x + cut - y, key=self.ev)
                t = TAU[(r+k+3*u) % 6]
                r = (r + k + 3*u + t) % 6
                y += (k+t)*M - b*P
                assert self.ev(y) >= 0
            if stop_on_escape and r == 4 and self.ev(y) >= 5*self.m:
                return end, r, y, t, i+1
        return end, r, y, t, n

    def section(self):
        """Propose the invariant graph by applying 20 pairs to one lift per key."""
        cells = []
        for j in range(6):
            x = ZERO
            while self.ev(x) < self.m:
                end, r, y, t, _ = self.follow((-j) % 6, x, M, 0, 20)
                k = self.modulo(x + j*M - 60*P)
                hi = k + end - x
                assert self.ev(end) > self.ev(x)
                if self.ev(hi) > self.mod:
                    cells.append((k, 6*M, r, y-k, t))
                    cells.append((ZERO, hi-6*M, r, y-k+6*M, t))
                else:
                    cells.append((k, hi, r, y-k, t))
                x = end
        return merge(sorted(cells, key=lambda a: self.ev(a[0])), 6*M)

    def slices(self, section):
        """Split at source, destination, modulo and intermediate comparison cuts."""
        starts = [row[0] for row in section]
        points = set(starts + [self.modulo(x + 3*P) for x in starts] + [6*M])
        cuts = sorted(points, key=self.ev)
        xs = [self.ev(x) for x in starts]
        def read(z):
            return section[bisect_right(xs, self.ev(z)) - 1][2:]
        for a, b in zip(cuts, cuts[1:]):
            while self.ev(a) < self.ev(b):
                r, h, _ = read(a)
                y = a+h
                assert self.modulo(y-r*M) == a
                z = self.modulo(a-3*P)
                end, nr, ny, nt, _ = self.follow(r, y, b+h, 0, 1)
                assert read(z) == (nr, ny-z, nt)
                assert 0 <= self.ev(y) < self.ev(end) <= 5*self.m
                assert self.ev(z + end - y) <= self.mod
                points.add(end-h)
                a = end-h
        return sorted(points - {ZERO}, key=self.ev)


    def odd_rows(self, r):
        # First escape into the high residue-4 cycle. Split before crossing the
        # threshold even if the pair's own comparisons have not changed.
        cells = []
        x = ZERO
        while self.ev(x) < 5*self.m:
            end = 5*M
            y, s = x, r
            for k in range(1, 41):
                step_end, s, ny, _, _ = self.follow(s, y, end+y-x, 1, 1)
                end = step_end-y+x
                y = ny
                if self.ev(y) >= 5*self.m:
                    assert s == 4
                    break
                end = min(end, x+5*M-y, key=self.ev)
            else:
                raise ValueError("Escape was not certified")
            assert self.ev(end) > self.ev(x)
            cells.append((x, end, 4, y-x-k*(6*M-3*P), k))
            x = end
        return merge(cells, 5*M)

    def odd_slices(self, rows, r):
        cuts = []
        for x, b, _, h, rank in rows[r]:
            while self.ev(x) < self.ev(b):
                end, s, y, _, _ = self.follow(r, x, b, 1, 1)
                want = x + h + 6*M - 3*P
                if self.ev(y) >= 5*self.m:
                    assert s == 4 and y == want and rank == 1
                else:
                    _, hi, _, h1, rank1 = next(row for row in rows[s]
                                              if self.ev(row[0]) <= self.ev(y) < self.ev(row[1]))
                    end = min(end, x + hi - y, key=self.ev)
                    assert y+h1 == want and rank1 < rank
                assert self.ev(end) > self.ev(x)
                cuts.append(end)
                x = end
        return cuts


def merge(cells, cap):
    rows = []
    for lo, hi, r, h, t in cells:
        if rows:
            assert rows[-1][1] == lo
            if rows[-1][2:] == (r, h, t):
                lo = rows.pop()[0]
        rows.append((lo, hi, r, h, t))
    assert rows[0][0] == ZERO and rows[-1][1] == cap
    return rows


def tree(cells, indent):
    if len(cells) == 1:
        _, _, r, h, t = cells[0]
        return f"(.row {r} ({h.lean()}) {t})"
    m = len(cells) // 2
    a = tree(cells[:m], indent + "  ")
    b = tree(cells[m:], indent + "  ")
    return f"(.split ({cells[m][0].lean()})\n{indent}  {a}\n{indent}  {b})"


def even_file(p):
    section = p.section()
    ends = p.slices(section)
    return f"""import EvenChart

/- Generated by charts.py. {len(section)} affine cells, {len(ends)} proof slices. -/
namespace Check295.Jump
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def evenChart : Chart :=
  {tree(section, '  ')}

def boundaries : List Int :=
  [{','.join(x.lean() for x in ends)}]

theorem even_checked : Section evenChart :=
  partition_ok (ends := boundaries) (by decide +kernel)

#print axioms even_checked
end Check295.Jump
"""


def odd_file(p):
    rows = [p.odd_rows(r) for r in range(6)]
    cuts = [p.odd_slices(rows, r) for r in range(6)]
    s = f"""import OddChart

/- Generated by charts.py. {sum(map(len,rows))} affine cells, {sum(map(len,cuts))} proof slices.
   The maximum proposed rank is {max(row[4] for cells in rows for row in cells)}. -/
namespace Check295.Jump
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def oddTable : Atlas
"""
    for r, cells in enumerate(rows):
        s += f"  | {r if r < 5 else '_'} =>\n    {tree(cells, '    ')}\n"
    for r, ends in enumerate(cuts):
        s += f"""
private theorem valid{r} : EscapesAt oddTable {r} :=
  cuts_ok (ends := [{','.join(x.lean() for x in ends)}]) (by decide +kernel)
"""
    s += """
theorem odd_checked : Escape oddTable := by
  intro r h
  have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
"""
    for r in range(6):
        s += f"  · exact valid{r}\n"
    return s + """
#print axioms odd_checked
end Check295.Jump
"""


if __name__ == "__main__":
    for name, render in (("EvenData", even_file), ("OddData", odd_file)):
        a = render(Params(125))
        assert render(Params(295)) == a
        print(name, len(a.encode()), "bytes, identical formulas for 125 and 295")
        if sys.argv[1:] == ["--write"]:
            Path(__file__).with_name(name + ".lean").write_text(a)
        else:
            assert not sys.argv[1:] and Path(__file__).with_name(name + ".lean").read_text() == a
