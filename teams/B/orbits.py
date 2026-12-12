#!/usr/bin/env python3
"""Exact accelerated guarded orbits. Only Python is required, gmpy2 speeds large runs.

A product is (a,b,c,d,e,f): (x,y) -> (a*x-b*y+e,d*y-c*x-f).
All coefficients are nonnegative. An approximate predictor may fail. Only accept
a batch after checking an exact sandwich on the original, untruncated pair.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

SEEDS = {446: (1, 9), 468: (4, 2)}
TABLES = {
    446: "1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD",
    468: "1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE",
}


def check_snapshot():
    """The public source archive may omit the external snapshot.

    With BB6_515 set, the requested external check is always mandatory.
    The orbit calculation itself only needs the two printed tables above.
    """
    path = Path(os.environ.get("BB6_515", Path(__file__).resolve().parents[2] / "sources/515.txt"))
    if "BB6_515" not in os.environ and not path.exists():
        print("External 515 snapshot absent. Using embedded IDs. "
              "Set BB6_515 to require the two ID checks.", file=sys.stderr)
        return
    data = path.read_text().splitlines()
    if len(data) != 515:
        raise ValueError("Expected the 515-row input")
    for line, table in TABLES.items():
        if data[line - 1] != table:
            raise ValueError("515 snapshot ID mismatch")


def one(x, y):
    if x > y:
        return x - y, 3 * y, b"A"
    if y > x + 1:
        return 3 * x + 1, y - x, b"B"
    raise StopIteration((x, y))


def compose(left, right):
    """Concatenate two products, executing left first."""
    a, b, c, d, e, f = left
    A, B, C, D, E, F = right
    return (A*a + B*c, A*b + B*d, C*a + D*c, C*b + D*d,
            A*e + B*f + E, C*e + D*f + F)


def linear(M, x, y):
    a, b, c, d, _, _ = M
    return a*x-b*y, d*y-c*x


def product(word):
    """Direct calculation used in tests."""
    a, b, c, d, e, f = 1, 0, 0, 1, 0, 0
    for letter in word:
        if letter == 65:
            a, b, c, d, e, f = a+c, b+d, 3*c, 3*d, e+f, 3*f
        elif letter == 66:
            a, b, c, d, e, f = 3*a, 3*b, c+a, d+b, 3*e+1, f+e
        else:
            raise ValueError(letter)
    return a, b, c, d, e, f


def predict(x, y, k, word):
    """Speculate on homogeneous coordinates with bounded-size products."""
    trim = max(x.bit_length(), y.bit_length()) - (k * 5 // 4 + 64)
    if trim > 0:
        x >>= trim
        y >>= trim
    if k <= 96:
        x, y = int(x), int(y)
        a, b, c, d, e, f = 1, 0, 0, 1, 0, 0
        for _ in range(k):
            if x > y:
                x, y = x-y, 3*y
                word.append(65)
                a, b, c, d, e, f = a+c, b+d, 3*c, 3*d, e+f, 3*f
            else:
                x, y = 3*x, y-x
                word.append(66)
                a, b, c, d, e, f = 3*a, 3*b, c+a, d+b, 3*e+1, f+e
        return (Z(a), Z(b), Z(c), Z(d), Z(e), Z(f))
    h = k // 2
    left = predict(x, y, h, word)
    xx, yy = linear(left, x, y)
    right = predict(xx, yy, k - h, word)
    return compose(left, right)


def accept(M, x, y):
    """Two strict tests imply every intermediate affine state has m>=1, n>=2."""
    X, Y = linear(M, x, y)
    _, _, c, _, e, f = M
    if X > 0 and Y > c:
        return X + e, Y - f
    return None


def execute(start, length, visit=None, limit=None):
    x, y = map(Z, start)
    if x < 1 or y < 2 or length < 0:
        raise ValueError((start, length))
    i = 0
    digest = hashlib.sha256()
    bcount = direct = batches = rejected = 0
    while i < length:
        k = min(length - i, max(x.bit_length(), y.bit_length()) * 3 // 4)
        if limit is not None:
            k = min(limit, k)
        while k >= 32:
            letters = bytearray()
            P = predict(x, y, k, letters)
            end = accept(P, x, y)
            if end is not None:
                if visit:
                    visit(i, x, y, letters, end, P)
                batches += 1
                digest.update(letters)
                bcount += letters.count(66)
                x, y = end
                i += k
                break
            rejected += 1
            k //= 2
        else:
            try:
                xx, yy, letter = one(x, y)
            except StopIteration:
                break
            if visit:
                visit(i, x, y, letter, (xx, yy), None)
            direct += 1
            bcount += letter == b"B"
            digest.update(letter)
            x, y = xx, yy
            i += 1
    info = {"steps": i, "B": bcount, "word_sha256": digest.hexdigest(),
            "hit_at_end": int(y-x) if y-x in (0, 1) else None,
            "m": fingerprint(x), "n": fingerprint(y),
            "direct": direct, "batches": batches, "rejected": rejected}
    return info, (x, y)


def fingerprint(x):
    size = x.bit_length()
    return {"bits": size, "hi64": "%016x" % (x >> max(0, size-64)),
            "lo64": "%016x" % (x & ((1 << 64) - 1)),
            "sha256": hashlib.sha256(x.to_bytes((size+7)//8, "big")).hexdigest()}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("steps", type=int, nargs="?", default=65536)
    ap.add_argument("--line", type=int, choices=SEEDS)
    ap.add_argument("--limit", type=int, help="max steps per product, 1 for reference loop")
    ap.add_argument("--compare", type=Path, help="check saved JSON fingerprints")
    args = ap.parse_args()
    check_snapshot()
    saved = json.loads(args.compare.read_text()) if args.compare else None
    reports = {}
    for line, xy in SEEDS.items():
        if args.line and args.line != line:
            continue
        info, _ = execute(xy, args.steps, limit=args.limit)
        if saved is not None:
            for key in ("steps", "B", "word_sha256", "hit_at_end", "m", "n"):
                if info[key] != saved[str(line)][key]:
                    raise ValueError((line, key, info[key], saved[str(line)][key]))
        reports[str(line)] = info
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
