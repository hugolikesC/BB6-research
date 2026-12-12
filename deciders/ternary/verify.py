"""Independent finite checks of theorem statements and sample arithmetic rays.

The proof of the universal statements is contained in the Lean and text
files. This diagnostic does not use the search generator or Lean semantics.
"""

import argparse
import json
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random

from rays import ray

machines = {
    446: "1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD",
    468: "1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE",
}


def check(condition, witness):
    if not condition:
        raise AssertionError(witness)


def direct(i, start, steps):
    left, q, right = start
    ones = {-j - 1 for j, b in enumerate(left) if b == "1"}
    ones.update(j for j, b in enumerate(right) if b == "1")
    head = 0
    table = machines[i].split("_")
    for t in range(1, steps + 1):
        off = 3 * int(head in ones)
        write, move, target = table[ord(q) - 65][off : off + 3]
        if target == "-":
            check(t == steps, (i, start, steps, "earlier halt", t))
            return ("", "", "")
        if write == "1":
            ones.add(head)
        else:
            ones.discard(head)
        head += 1 if move == "R" else -1
        q = target
    l = "".join(
        str(int(z in ones)) for z in range(head - 1, min(ones, default=head) - 1, -1)
    )
    r = "".join(
        str(int(z in ones)) for z in range(head, max(ones, default=head - 1) + 1)
    )
    return l, q, r


def test_raw():
    certs = json.loads(Path(__file__).with_name("certs.json").read_text())
    check(len(certs) == 19, len(certs))
    count = 0
    for i, src, actions, dst in certs:
        names = sorted(set(src[0] + src[2]) - set("01"))
        for pars in product(range(6), repeat=len(names)):
            assignment = dict(zip(names, pars))

            def expand(w):
                return "".join(
                    b if b in "01" else "1" * (assignment[b] * (1 if b == "f" else 2))
                    for b in w
                ).rstrip("0")

            def config(s):
                return expand(s[0]), s[1], expand(s[2])

            steps = sum(
                t if type(t) == int else t[4] * assignment[t[3]] for t in actions
            )
            out = direct(i, config(src), steps)
            check(out == config(dst), (i, src, pars, steps, out, config(dst)))
            count += 1
    return count


def next_pair(m, n):
    if m == 0 or n <= 1:
        return None
    if n <= m:
        return m - n, 3 * n
    return 3 * m + 1, n - m


def macro446(p, a, c):
    if not c:
        return
    if c == 1:
        if p:
            return (0, 1, a + 3)
        if a == 0:
            return (0, 7, 0)
        return (1, 8, a - 1)
    d = c - 2
    if d >= a + 3:
        return (p, 1 + p + 3 * (a + 3), d - a - 3)
    return 1 - p, 2 + 2 * p + 3 * d, a + 2 - d


def macro468(p, a, b):
    if a >= b + 2:
        return p, a - b - 2, 3 * b + p + 4
    if a == b + 1:
        return (0, 3 * b + 5, 0) if p else (1, 3 * b + 2, 2)
    if b <= a + 1:
        return
    if b == a + 2:
        return (1, 3 * a + 5, 2) if p else (0, 3 * a + 5, 0)
    return 1 - p, b - a - 3, 3 * a + 2 * p + 5


def coord(i, p, a, b):
    if i == 446:
        return (a + 5, b + 1) if p else (b, a + 5)
    return (b + 2, a + 3) if p else (a + 2, b + 2)


def test_compression():
    count = 0
    for i, p, a, b in product(machines, [0, 1], range(80), range(80)):
        raw = (macro446 if i == 446 else macro468)(p, a, b)
        x = coord(i, p, a, b)
        y = next_pair(*x)
        if raw is None:
            check(y is None or next_pair(*y) is None, (i, p, a, b, raw, x, y))
        else:
            z = coord(i, *raw)
            check(y and (y == z or next_pair(*y) == z), (i, p, a, b, raw, x, y, z))
        count += 1
    return count


def test_rays():
    rng = Random(20261212)
    count = 0
    for modulus in range(1, 51):
        for _ in range(5):
            res = (rng.randrange(modulus), rng.randrange(modulus))
            a, b = sorted(rng.sample(range(50), 2))
            lo, hi = F(a, 49), F(b, 49)
            (s, t), (ds, dt), word = ray(res, modulus, lo, hi)
            for j in range(4):
                x, y = s + j * ds, t + j * dt
                check((x % modulus, y % modulus) == res, (res, modulus, j))
                check(lo < F(x, x + y) < hi, (lo, hi, x, y))
                for letter in word:
                    check(min(x, y) > 0 and y - x not in (0, 1), (x, y, word))
                    check((letter == "A") == (x > y), (x, y, letter))
                    x, y = next_pair(x, y)
                check(x == y and x > 0, (x, y, word))
                count += 1
    return count


def horizon(initial, n):
    x, y = initial
    trace = sha256()
    nA = 0
    for i in range(n):
        check(y - x not in (0, 1) and min(x, y) > 0, (initial, i, "halt"))
        if x > y:
            x, y = x - y, 3 * y
            trace.update(b"A")
            nA += 1
        else:
            x, y = 3 * x + 1, y - x
            trace.update(b"B")
    return dict(
        start=initial,
        updates=n,
        A=nA,
        B=n - nA,
        m_bits=x.bit_length(),
        n_bits=y.bit_length(),
        m_mod_1000000007=x % 1000000007,
        n_mod_1000000007=y % 1000000007,
        branch_sha256=trace.hexdigest(),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--steps", type=int, default=100_000)
    args = parser.parse_args()
    check(args.steps >= 0, args.steps)
    print("raw replays", test_raw())
    print("counter samples", test_compression())
    print("halting ray instances", test_rays())
    for initial in [(1, 9), (4, 2)]:
        print(json.dumps(horizon(initial, args.steps)))
