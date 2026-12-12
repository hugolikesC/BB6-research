"""Exact modular evaluation of the champion's symbolic time and score.

Python 3.10+. No dependencies. See PROOF.md for correctness and bounds.
The phase evaluator uses only integer modular arithmetic. No call evaluates
an enormous phase length, and a residue is never used as an actual length.
"""
from __future__ import annotations

from dataclasses import dataclass
import argparse
import json


@dataclass(frozen=True)
class Result:
    digits: int
    time: int
    score: int
    height: int
    n1: int
    n2: int
    stabilizes_by: int

    def strings(self) -> dict[str, int | str]:
        return {
            "digits": self.digits, "stabilizes_by": self.stabilizes_by,
            **{key: str(getattr(self, key)).zfill(self.digits)
               for key in ("time", "score", "height", "n1", "n2")},
        }


def powers(k: int) -> list[int]:
    """W_i = G^i(6) modulo u = 6 * 10^k, up to a self-loop at the tail."""
    if not 1 <= k <= 4000:
        raise ValueError("choose between one and 4000 decimal digits")
    u = 6 * 10**k
    values = [6 % u, 63 % u, (2**63 - 1) % u]
    # At i >= 2, W_i >= 2^63 - 1 >= v_2(u).
    # Modulo 3 * 5^k the period divides u. Lifting by u also saturates 2^v.
    for _ in range(k + 4):
        nxt = (pow(2, values[-1] + u, u) - 1) % u
        if nxt == values[-1]:
            return values
        values.append(nxt)
    raise ArithmeticError("no proven fixed point found")


def solve(k: int = 100) -> Result:
    vs = powers(k)
    u = 6 * 10**k
    fixed = len(vs) - 1

    def at(j: int) -> int:
        return vs[min(j, fixed)]

    def pow_big(x: int) -> int:
        # A residue x modulo u/3 suffices for each of the proven large exponents.
        return pow(2, x + u, u)

    # All congruences below use u. A division by 3 preserves precision u/3.
    # We do not divide a result of a previous division by 3 again.
    length, n, pop, seed, elapsed = 3, 7, 3, 6, 27965
    offsets = (0, 8, fixed)  # phase 2 is past the fixed point, no true index needed
    counters = []
    for phase, offset in enumerate(offsets):
        counters.append(n)
        h = (3 * seed + 2) % u
        units = 7 if phase == 0 else max(0, fixed - offset - 1)
        for j in range(units):
            b, bp = at(offset + 1 + j), at(offset + 2 + j)
            elapsed += 75 + 4*h - 9*b + 6*bp*bp + 54*bp
            h = (h + 3*b + 5) % u
        if phase == 0:
            b = at(8)
        else:
            # n is a residue, but n_true >= units. The number of remaining
            # increments is congruent to r. Its quadratic cost is an integer
            # polynomial, so substitution of r is valid.
            r = (n - units) % u
            b = vs[-1]
            delta = 3*b + 5
            elapsed += r*(75 + 4*h + 45*b + 6*b*b) + 2*delta*r*(r-1)
            h = (h + r*delta) % u
        elapsed = (elapsed - 12*pop) % u
        a, mode = divmod(h, 3)
        if mode != (1, 1, 0)[phase]:
            raise ArithmeticError("incorrect reset branch")
        if phase < 2:
            bp = at(9) if phase == 0 else vs[-1]
            elapsed += 12*length + 12*a + 97 - 9*b + 6*bp*bp + 54*bp
            factor = 31 if phase == 0 else pow_big(length + 2) - 1
            n = (factor * pow_big(a) - 1) % u
            length = (length + a + 2) % (u//3)
            pop = (length - 1) % (u//3)
            seed = b
        else:
            elapsed += 12*length + 12*a + 60
            score = length + a + 3*b + 16

    m = 10**k
    return Result(k, elapsed % m, score % m, (12 + sum(counters[1:])) % m,
                  counters[1] % m, counters[2] % m, fixed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("digits", type=int, nargs="?", default=100)
    print(json.dumps(solve(parser.parse_args().digits).strings(), indent=2))
