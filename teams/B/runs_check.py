#!/usr/bin/env python3
"""Finite integer checks for the run estimates. No floating-point comparisons."""
from collections import Counter
from itertools import groupby, product
from fractions import Fraction as Q
from random import Random


def require(pred, msg):
    if not pred:
        raise AssertionError(msg)


def step(X, Y):
    if X > Y:
        return X-Y, 3*Y
    return 3*X, Y-X+1


def lift(word, d):
    """Construct a genuine integer path realizing the given word."""
    x, y, u, v = 0, d, 1, 1
    for letter in reversed(word):
        c = (-y if letter == "A" else 1-x) % 3
        x, y = x+u*c, y+v*c
        if letter == "A":
            x, y, u = x+y//3, y//3, 3*u+v
        else:
            x, y, v = (x-1)//3, y+(x-1)//3, u+3*v
    return 2*(x+u)+1, 2*(y+v)


def inspect(X, Y, word, stats, threshold=3):
    marks = []
    pos = 0
    for letter, group in groupby(word):
        r = len(list(group))
        e = int(letter == "B")
        P, c = (Y, X) if e else (X, Y)
        Z = 3**r*c
        U = P-(Z-c)//2+e*r
        for _ in range(r):
            require((X < Y) == bool(e) and X%2 and Y%2 == 0 and min(X, Y)>0,
                    ("unguarded integer path", X, Y, letter))
            X, Y = step(X, Y)
        require(((Y, X) if e else (X, Y)) == (U, Z), "run formula")
        if r >= threshold:
            require(3*(P+c) >= Z, "minor bound")
            marks.append((pos, e, r, U, Z, P, c))
        pos += r
    stats["paths"] += 1
    stats["marks"] += len(marks)
    for i in range(len(marks)-1):
        a, e, r, U, Z, P, c = marks[i]
        j, ep, rp, Up, Zp, Pp, cp = marks[i+1]
        g = j-a-r
        stats["gap "+str(min(g, 3))] += 1
        F = P+c
        if g == 0:
            require((Pp, cp, ep) == (Z, U, 1-e), "gap zero")
            require(2*F <= Pp+2*cp+c, "growth zero")
        if g == 1:
            require((Pp, cp, ep) == (3*U, Z-U+1-e, e), "one opposite letter")
            require(2*F <= Pp+cp+c, "growth one")
        if g >= 2:
            n = 3**(g-1)
            require((2*F-c)*2*n <= (n+1)*Pp+2*n*cp, "inverse bound")
        if g == 2:
            a2 = word[j-2] == word[j-1]
            rhs = (-2*(1-e)+cp) if a2 else (-1+2*e-cp)
            require(3*Z == 4*P+2*c+4*e*r+rhs, "gap two")
        if i == 0:
            continue
        x, em, rm, Um, Zm, Pm, cm = marks[i-1]
        left = a-x-rm
        if left <= 1 and g <= 1:
            diff = 3**g*Z-2*3**left*Zm
            rhs = (1-6*left)*c+6*left*(1-e)+2*e*r+2*(2*g-1)*cp-2*g*(1-e)
            require(diff == rhs and diff % 3**min(rm, r) == 0, "divisibility")
            if diff == 0:
                require(not e and left == g, "equality case")
                require(2*cp == (5*c-4 if g else c), "minor at equality")
                stats["equalities"] += 1
        if left <= 1 and g == 2:
            diff = 3*Z-4*3**left*Zm
            require(diff % 3**min(rm, r) == 0, "two-gap divisibility")
            if diff == 0:
                require(c%4 == 0 and cp == (10*(c-1) if left else 2*c-1),
                        "two-gap equality")
    return marks


def paths():
    stats = Counter()
    for x in range(50):
        for y in range(1, 51):
            X, Y = 2*x+1, 2*y
            w = ""
            for _ in range(150):
                w += "A" if X > Y else "B"
                X, Y = step(X, Y)
            inspect(2*x+1, 2*y, w, stats)
    rng = Random(468446)
    for _ in range(400):
        word = "".join(("AB"[i%2])*rng.choice((1, 2, 9, 17, 40, 60))
                       for i in range(10))
        inspect(*lift(word, rng.randrange(2)), word, stats, 8)
    print("integer samples", sorted(stats.items()))


def adversarial():
    # Both interior equalities can occur. The next seven forced moves
    # must pay for them.
    for r in (16, 32, 64, 128):
        x, y = 3**(r+1)-4, 2
        word = ("A"*r+"B")*3+"A"*r+"BAAABBB"
        stats = Counter()
        m = inspect(x, y, word, stats, 8)
        require([row[-1] for row in m] == [2,4,8,18], "double equality")
        require(stats["equalities"] == 2, "missing equality")
        for _ in word:
            x, y = step(x, y)
        require(x+y > 6*(m[3][5]+m[3][6]), "following cost")
    # A single equality with no intervening short letters is possible too.
    seen = False
    for r in range(4, 15):
        first = 3**r
        # B^r, A^r, B^(r+1), with minor coordinates 1, 2, 1.
        y = (first-1)//2-r+2
        if y%2 or y <= 0:
            continue
        stats = Counter()
        m = inspect(1, y, "B"*r+"A"*r+"B"*(r+1), stats)
        require(stats["equalities"] == 1 and m[2][6] == 1, "pure equality")
        seen = True
    require(seen, "no pure equality sample")
    print("adversarial equality examples passed, including four long runs with minors 2,4,8,18")


def inequalities():
    require(3**2 > 2**3, "gap at least two")
    # 3/4*(1+log2(18/5)) > 2+1/8, and 3/4*(3+log2(165/24)) > 4+1/8.
    require(18**6 > 2**11 * 5**6 and 165**2 > 2**5 * 24**2, "spare cost")
    for t in range(1, 22):
        T = 3**t
        for x, y in (((T-1)//2,1),(1,(T-1)//2)):
            beta = Q(2*(x+3*y),3*(x+y))
            require(beta != Q(3,2), "first ratio")
            for k in range(-4, 5):
                u = 3*beta/(Q(3)**k)
                if 2 <= u < Q(5,2):
                    c = 2/(Q(5,2)-u)
                    require(c.denominator != 1 or c%4 != 0,"second ratio")
    for k in range(-4, 5):
        for target in (Q(9,2), Q(3,2)):
            u = target/(Q(3)**k)
            require(not (Q(7,4)<=u<=2 or Q(15,2)<=u<=10), "two-letter gap")
    # Round to half-integers represented here by 0,1,2. Exhaust all
    # constraints by dynamic programming with the last two values as state.
    vals = {(x,y): x+y for x,y in product(range(3), repeat=2)}
    for n in range(1, 501):
        nxt = {}
        for (x,y), v in vals.items():
            for z in range(3):
                if max(x,y)+max(y,z) >= 2:
                    nxt[y,z] = min(nxt.get((y,z),10**9), v+z)
        vals = nxt
        require(2*min(vals.values()) >= n+1, "rounded sum")
    print("ratio exclusions through 21 letters, cost comparisons, rounded sums through 500 centers")


if __name__ == "__main__":
    paths()
    adversarial()
    inequalities()
    print("OK")
