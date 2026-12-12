#!/usr/bin/env python3
"""Replay saved arithmetic prefixes. orbits.predict is an untrusted proof searcher.

The trusted batch check uses the scaled INVERSE action in coordinates (2*m+1, 2*n)
and a separate size test. No matrices or guard checks from the searcher are trusted.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

try:
    from gmpy2 import mpz as Integer
except ImportError:
    Integer = int


def verify(ok, message):
    if not ok:
        raise ArithmeticError(message)


def inverse(seq):
    # A batch ending at (x,y) began at ((ux+vy-p)/h, (rx+sy-q)/h).
    if len(seq) < 144:
        u, v, p, r, s, q, h = 1, 0, 0, 0, 1, 0, 1
        for step in reversed(seq):
            h *= 3
            if step == ord("A"):
                u, v, p = 3*u+r, 3*v+s, 3*p+q
            elif step == ord("B"):
                r, s, q = u+3*r, v+3*s, p+3*q+h
            else:
                raise ValueError(step)
        return tuple(map(Integer, (u, v, p, r, s, q, h)))
    mid = len(seq)//2
    a, b, c, d, e, f, g = inverse(seq[:mid])
    j, k, l, m, n, o, w = inverse(seq[mid:])
    return (a*j+b*m, a*k+b*n, a*l+b*o+c*w,
            d*j+e*m, d*k+e*n, d*l+e*o+f*w, g*w)


def check_batch(before, seq, after):
    u, v, p, r, s, q, h = inverse(memoryview(seq))
    x, y = 2*after[0]+1, 2*after[1]
    verify(x >= 3*h and y >= 4*h, "inadequate endpoint margin")
    verify(u*x + v*y - p == h*(2*before[0]+1), "first inverse mismatch")
    verify(r*x + s*y - q == h*(2*before[1]), "second inverse mismatch")


def fingerprint(z, report):
    n = z.bit_length()
    verify(report["bits"] == n, "wrong bit length")
    b = int(z).to_bytes((n + 7) // 8, byteorder="big")
    verify(report["sha256"] == sha256(b).hexdigest(), "wrong endpoint")
    verify(int(report["hi64"], 16) == z >> max(0, n-64), "bad high bits")
    verify(int(report["lo64"], 16) == z % (1 << 64), "bad low bits")


def replay(start, report, steps):
    from orbits import predict
    check = sha256()
    i = nb = batches = singles = 0
    x, y = map(Integer, start)
    while i < steps:
        k = min(steps-i, max(x.bit_length(), y.bit_length())//2)
        if k >= 80:
            seq = bytearray()
            a, b, c, d, e, f = predict(x, y, k, seq)
            new = a*x-b*y+e, d*y-c*x-f
            verify(len(seq) == k, "bad candidate count")
            check_batch((x, y), seq, new)
            x, y = new
            check.update(seq)
            nb += seq.count(b"B")
            batches += 1
            i += k
        else:
            if x-y >= 1:
                x -= y
                y += 2*y
                check.update(b"A")
            else:
                verify(y-x >= 2, "hit during direct checks")
                y -= x
                x += 2*x+1
                check.update(b"B")
                nb += 1
            i += 1
            singles += 1
    verify(y-x not in (0, 1) and report["hit_at_end"] is None, "terminal hit")
    verify(i == report["steps"] == steps, "wrong step count")
    verify(check.hexdigest() == report["word_sha256"], "wrong word")
    verify(nb == report["B"], "wrong B count")
    fingerprint(x, report["m"])
    fingerprint(y, report["n"])
    print(start, i, "verified by", singles, "direct moves and", batches, "inverse products", flush=True)
    return x, y


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("power", type=int, choices=[20, 26], nargs="?", default=20)
    args = ap.parse_args()
    saved = json.loads(Path(__file__).with_name(f"prefix{args.power}.json").read_text())
    for line, xy in (("446", (1, 9)), ("468", (4, 2))):
        x, y = replay(xy, saved[line], 2**args.power)
        if args.power == 26:
            # At a later hit x+y < 2*t + delta, delta <=1.
            cap = 6190027 if line == "446" else 6190250
            exponent = 12973698 if line == "446" else 12974166
            verify(2*Integer(10)**cap+1 < x+y, "bad decimal lower bound")
            verify(2*Integer(3)**exponent+1 < x+y, "bad ternary lower bound")
            print("later t exceeds 10^%d and 3^%d" % (cap, exponent), flush=True)


if __name__ == "__main__":
    main()
