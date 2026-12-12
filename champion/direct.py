"""Ordinary simulator and a separate, integer-only macro implementation."""
from __future__ import annotations

from dataclasses import dataclass

TABLE = "1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE"
HEADER = "111011"
SHORT = "11"


@dataclass
class Tape:
    q: str
    pos: int
    cells: set[int]

    def run(self, ticks: int) -> None:
        """Literal one-move-at-a-time interpreter. Mutates self."""
        table = {
            (chr(ord("A")+i), b): row[3*b:3*b+3]
            for i, row in enumerate(TABLE.split("_")) for b in (0,1)
        }
        q, pos, cells = self.q, self.pos, self.cells
        for _ in range(ticks):
            if q == "Z":
                raise ValueError("predicted time extends beyond the halt")
            w, d, q = table[q, int(pos in cells)]
            if w == "1":
                cells.add(pos)
            else:
                cells.discard(pos)
            pos += 1 if d == "R" else -1
        self.q, self.pos = q, pos

    @classmethod
    def marked(cls, q: str, pos: int, origin: int, text: str) -> Tape:
        return cls(q, pos, {i for i, c in enumerate(text, origin) if c == "1"})


def digits(width: int, value: int) -> str:
    if width < 0 or not 0 <= value < 2**width:
        raise ValueError("counter does not fit")
    bits = format(value, f"0{width}b") if width else ""
    return "".join("100" if c == "1" else "111" for c in bits)


def rhs(b: int) -> str:
    return "011100" + "111"*(b+1)


def inner(prefix: str, width: int, value: int, b: int, origin: int = 0) -> Tape:
    left = prefix + digits(width,value)
    return Tape.marked("E", origin+len(left)-1, origin, left+rhs(b))


def drain(value: int, b: int = 0) -> int:
    """Time to exhaust a binary counter starting at value, suffix count b."""
    return 6*value**2 + (54+12*b)*value - 12*value.bit_count()


@dataclass(frozen=True)
class S:
    width: int
    value: int
    h: int
    b: int
    origin: int = 0
    header: str = HEADER

    def prefix(self) -> str:
        return self.header + digits(self.width, self.value) + "10010"

    def tape(self) -> Tape:
        return inner(self.prefix()+"1"*self.h, 0, 0, self.b, self.origin)

    def advance(self) -> tuple[int, S | Tape]:
        """A full increment, reset, or final halt on concrete small inputs."""
        if self.header not in (HEADER, SHORT) or min(self.width,self.value,self.h,self.b)<0:
            raise ValueError("bad S parameters")
        if self.value >= 2**self.width:
            raise ValueError("counter does not fit")
        if self.b > 100_000 and (self.value or self.h%3 == 1):
            raise OverflowError("use the symbolic evaluator for huge exponents")
        L, n, h, b = self.width, self.value, self.h, self.b
        adjust = -14 if self.header == SHORT else 0
        a, mode = divmod(h,3)
        if n:
            bp = 2**b-1
            v = (n & -n).bit_length()-1
            delay = 63 + 4*h + 3*b + 12*v + drain(bp)
            return delay, S(L, n-1, h+3*b+5, bp, self.origin, self.header)
        if mode == 2:
            raise ValueError("this macro does not cover the zero-counter mode 2 case")
        word = (2**(L+2)-1)*2**a - 1
        if mode == 1:
            bp = 2**b-1
            delay = 12*L + 12*a + 3*b + 97 + drain(bp) + adjust
            return delay, S(L+a+2, word, 3*b+2, bp, self.origin-2, self.header)
        final = self.header + digits(L+a+2, word) + "10010111"
        origin = self.origin-2
        tape = Tape.marked("Z",origin+len(final),origin,final+"1"*(3*b+2))
        return 12*L + 12*a + 60 + adjust, tape
