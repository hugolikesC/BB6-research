#!/usr/bin/env python3
"""Check the chart shortcut against *all* recorded arithmetic endpoints.

This is a differential check, separate from Lean. No import of any other
research script is needed. It never expands a long homogeneous run.
"""
import argparse
import json
import re
import time
from collections import deque
from hashlib import sha256
from zipfile import ZipFile

from charts import ROOT
from closed import Closed


def numbers(v):
    assert v[0] == "[" and v[-1] == "]"
    return tuple(int(x, 0) for x in v[1:-1].split(",") if x)


def cursor(value):
    if value == ".reached":
        return None
    assert value.startswith(".more ⟨") and value.endswith("⟩")
    return tuple(int(x, 0) for x in value[7:-1].split(","))


def point(v):
    assert v.startswith("⟨⟨") and v.endswith("⟩")
    ctrl, rest = v[2:-1].split("⟩,", 1)
    ns = ctrl.split(",", 5)
    state = tuple(int(x, 0) for x in ns[:5]) + (numbers(ns[-1]),)
    cur, i = rest.rsplit(",", 1)
    return state, cursor(cur), int(i, 0)


def produce(c, added, count):
    """Local translation of Bell295.Writer.Control.next, including failure guards."""
    margin = 1 << 13000
    n, a, b, x, p, front = c
    q = deque(front + added)
    out = []
    for _ in range(count):
        z = 2*b + a + 4
        g = (a+b+1) % 2
        assert 16*z <= margin
        if b+2 <= x <= margin:
            out.append((1, (p+x+1) % 2))
            n, a, b, x, p = n+1, b, a+b+2, x-b-1, (x+1) % 2
        elif 2 <= x <= b-2:
            k = (b-x)//2
            out.extend(((2, (p+b+x+1) % 2), (1, g), (-k, g)))
            x, p = x+2+2*k, (x+a) % 2
        else:
            v = q.popleft()
            if x == b+1 and v <= margin:
                out.append((1, (p+z) % 2))
                x, p = v+b+3, (z+v) % 2
            else:
                assert x == 1
                q.appendleft(v+1)
                x = 2
                if v < b:
                    out.extend(((2, (p+b) % 2), (1, g)))
                elif b+2 <= v <= z-2:
                    out.extend(((1, p), (2, (a+1) % 2)))
                else:
                    assert z+1 <= v <= 2*z-2
                    out.extend(((1, p), (1, (b+1) % 2), (3, 1), (1, g)))
                    x = 4
                p = a % 2
    return (n, a, b, x, p, tuple(q)), out


class Bundle:
    def __init__(self, line):
        self.line = line
        name = f"BB6-{line}-proof"
        self.z = ZipFile(ROOT / "certificates" / (name+".zip"))
        self.prefix = name + "/"
        self.meta = json.loads(self.z.read(self.prefix + "manifest.json"))
        assert self.meta["line"] == line

    def get(self, rel):
        b = self.z.read(self.prefix + "src/" + rel)
        assert sha256(b).hexdigest() == self.meta["files"]["src/" + rel]
        return b.decode()

    def pieces(self, subset=False):
        assert self.line == 125
        prev = None
        for pack in ([0, 21, 42] if subset else range(43)):
            if subset:
                prev = None
            s = self.get(f"blocks/Pack{pack:03d}.lean")
            for i in range(8*pack, 8*pack+8):
                block = f"Block{i:03d}"
                body = s.split("namespace "+block+"\n", 1)[1].split("end "+block, 1)[0]
                lines = re.findall(r"^def p(\d+) : Point := (.+)$", body, re.M)
                points = [point(v) for _, v in lines]
                consumed = [numbers(v) for v in re.findall(r"^def q\d+ : List Nat := (.+)$", body, re.M)]
                counts = [int(k) for k in re.findall(r":= checked (\d+) \(by decide \+kernel\)", body)]
                assert len(consumed) == len(counts) == len(points)-1 == (1 if i == 343 else 3)
                assert prev is None or prev == points[0]
                for j, (added, k) in enumerate(zip(consumed, counts), 1):
                    yield block, j, points[j-1], points[j], added, k
                prev = points[-1]

    def chunks(self):
        assert self.line == 295
        pos = self.get("jumps/Cursors295.lean")
        cursors = [cursor(v) for v in re.findall(r"^def pos\d+ : Result := (.+)$", pos, re.M)]
        src = self.get("writer/Chunks.lean")
        chunks = re.findall(r"^def chunk(\d+) : List Batch := \[([^\]]*)\]", src, re.M)
        assert len(chunks) == 196 == len(cursors)-1
        for i, (num, body) in enumerate(chunks):
            assert int(num) == i
            batches = []
            for tok in body.split(","):
                typ, b, u = tok.strip().split()
                assert typ in (".one", ".pairs")
                batches.append((int(b) * (1 if typ == ".one" else -1), int(u)))
            yield i, cursors[i], cursors[i+1], batches


def drive(reader, pos, batches):
    length = 0
    for b, u in batches:
        assert b and u in (0, 1)
        length += 1 if b > 0 else -2*b
        if pos is None:
            continue
        if b > 0:
            pos, _ = reader.tick(pos, b, u)
        else:
            pos, _ = reader.run(pos, u, -b)
    return pos, length


def check(line, subset):
    start = time.process_time()
    reader = Closed.line(line)
    bundle = Bundle(line)
    leaves = rows = batches = inputs = 0
    if line == 125:
        for block, j, p, q, old, k in bundle.pieces(subset):
            c, xs = produce(p[0], old, k)
            assert c == q[0], (block, j)
            r, n = drive(reader, p[1], xs)
            assert r == q[1] and p[2]+n == q[2], (block, j)
            leaves += 1
            batches += len(xs)
            inputs += len(old)
            rows += k
        if not subset:
            assert (leaves, rows, batches, inputs) == (1030, 55462, 102195, 8615)
        assert r is None
    else:
        for i, p, q, xs in bundle.chunks():
            r, _ = drive(reader, p, xs)
            assert r == q, i
            leaves += 1
            batches += len(xs)
        assert (leaves, batches) == (196, 6241)
        assert r is None
    bundle.z.close()
    print(line, "PASS", leaves, "leaves", batches, "batches", dict(reader.work),
          f"{time.process_time()-start:.3f} CPU seconds", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sample", action="store_true",
                        help="three of 43 packed 125 modules, plus all of 295")
    opt = parser.parse_args()
    for line in (295, 125):
        check(line, opt.sample)
