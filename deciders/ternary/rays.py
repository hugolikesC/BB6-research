"""Produce concrete arithmetic rays with a prescribed halting branch word.

These operations concern arbitrary initial counters. They make no claim that
a particular point is reached from either blank tape.
"""

from fractions import Fraction as F
from math import gcd


def advance(point, letter):
    m, n = point
    if letter == "A":
        return m - n, 3 * n
    if letter == "B":
        return 3 * m + 1, n - m
    raise ValueError(letter)


def guard(point):
    m, n = point
    if min(point) <= 0:
        raise ValueError(point)
    return "A" if m > n else "B" if n > m + 1 else "Z"


def strict_prefix(lo, hi):
    """Find a full inverse cylinder contained in a given ratio interval."""
    if not 0 <= lo < hi <= 1:
        raise ValueError((lo, hi))
    mid = (lo + hi) / 2
    # Forward map at mid gives an itinerary selecting nested cylinders.
    # At the branch boundary use the closed A cylinder.
    word = ""
    width = F(1)
    while width * 2 >= hi - lo:
        if 2 * mid >= 1:
            word += "A"
            mid = (2 * mid - 1) / (2 - mid)
        else:
            word += "B"
            mid = 3 * mid / (1 + mid)
        width *= F(3, 4)
    return word


def ray(residue, modulus, lo=F(0), hi=F(1)):
    """Return (initial point, increment, word) for all j>=0 on one ray."""
    if modulus < 1:
        raise ValueError(modulus)
    lo, hi = F(lo), F(hi)
    word = strict_prefix(lo, hi)
    m, n = residue
    for letter in word:
        m, n = advance((m, n), letter)
    # The unguarded mod-M orbit has at most M² states. The proof in
    # Vertical.lean guarantees that some positive time makes m=n mod M.
    for _ in range(modulus**2 + 1):
        m, n = advance((m, n), "B")
        m, n = m % modulus, n % modulus
        word += "B"
        if m == n:
            break
    else:
        raise ArithmeticError("Contradicts the vertical lemma")
    # Difference after the word is p*x - t*y + c.
    p, t, c = 1, 1, 0
    for letter in reversed(word):
        if letter == "A":
            t = p + 3 * t
        else:
            p, c = 3 * p + t, c + p
    if gcd(p, t) != 1:
        raise ArithmeticError("Nonprimitive row")
    m, n = residue
    delta = c + p * m - t * n
    if delta % modulus:
        raise ArithmeticError("Wrong target residue")
    target = -delta // modulus
    u = (target * pow(p, -1, t)) % t
    v = (p * u - target) // t
    origin = (m + modulus * u, n + modulus * v)
    inc = modulus * t, modulus * p
    # Move sufficiently far in the positive preimage of (1,1).
    j = 1
    while True:
        x, y = (origin[i] + j * inc[i] for i in (0, 1))
        if min(x, y) > 0 and lo < F(x, x + y) < hi:
            z = x, y
            for letter in word:
                if guard(z) != letter:
                    break
                z = advance(z, letter)
            else:
                if min(z) > 0 and z[0] == z[1]:
                    return (x, y), inc, word
        j *= 2


if __name__ == "__main__":
    for res in [(1, 9), (4, 2)]:
        print(res, "mod 12 in (1/3,2/3)", ray(res, 12, F(1, 3), F(2, 3)))
