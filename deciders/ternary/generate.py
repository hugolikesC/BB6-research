"""Search for finite sweep certificates and emit Lean proofs of the raw rules.

The search uses a breadth-first queue of exact symbolic tape words. Source and
destination prefixes of a transfer are literal bits. A suffix marker @ can never
be popped during a primitive transfer. Powers of ones slide past literal ones.
Correctness does not depend on the search, since Lean checks the emitted proofs.
"""

import collections
import json

machines = {
    446: "1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD",
    468: "1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE",
}


def trans(s, x):
    l, q, r = x
    if not q or not (r or "0")[0] in "01":
        return
    j = 7 * (ord(q) - 65) + 3 * int((r or "0")[0])
    w, d, y = s[j : j + 3]
    if w == "-":
        return ("", "", "")
    if d == "R":
        return ((w + l).rstrip("0"), y, r[1:])
    if (l or "0")[0] in "01":
        return l[1:], y, ((l or "0")[0] + w + r[1:]).rstrip("0")


def normal(s):
    return "0".join("".join(sorted(w)) for w in s.split("0")).rstrip("0")


def norm(x):
    l, q, r = x
    return normal(l), q, normal(r)


def ctxs(s):
    p = ""
    for w in s.split("0"):
        ones = w.count("1")
        for i in range(ones + 1):
            yield p + "1" * i
        if len(w) > ones:
            break
        p += w + "0"


def spills(s):
    p = ""
    for w in s.split("0"):
        ones = w.count("1")
        syms = set(w) - {"1"}
        if syms:
            for i in range(ones + 1):
                for var in sorted(syms):
                    yield p + "1" * i, var
            break
        p += w + "0"


def remove(s, p, var):
    # s = p+var+u (mod 1 sliding)
    pre = p.rstrip("1")
    tail = s[len(pre) :].replace("1", "", len(p) - len(pre)).replace(var, "", 1)
    assert normal(s) == normal(p + var + tail)
    return tail


def possibilities(m, x):
    # Try transporting one (11)^n while preserving visible guards,
    # or advance by one ordinary transition.
    l, q, r = x
    for side, L, R in [("L", l, r), ("R", r, l)]:

        def config(a, b):
            return (a, q, b) if side == "L" else (b, q, a)

        for a, v in spills(L):
            for b in ctxs(R + "000000"):
                if len(a) + len(b) > 7:
                    continue
                start = config(a + "11@", b + "@")
                end = config(a + "@", b + "11@")
                y = start
                for steps in range(1, 16):
                    y = trans(m, y)
                    if y is None or not y[1]:
                        break
                    if y == end:
                        yield (
                            norm(config(a + remove(L, a, v), b + v + R[len(b) :])),
                            (side, a, b, v, steps),
                        )
                        break
    if y := trans(m, x):
        yield norm(y), 1


def path(i, x, y, budget=260):
    m = machines[i]
    x = norm(x)
    y = norm(y)
    paths = {x: []}
    qs = collections.deque([x])
    while qs:
        st = qs.popleft()
        if st == y:
            out = []
            for a in paths[st]:
                if a == 1 and out and isinstance(out[-1], int):
                    out[-1] += 1
                else:
                    out.append(a)
            return out
        if len(paths[st]) >= budget:
            continue
        for tar, a in possibilities(m, st):
            if tar in paths:
                continue
            paths[tar] = paths[st] + [a]
            qs.append(tar)
    print(
        "failed",
        i,
        x,
        y,
        "furthest",
        max(paths, key=lambda x: len(paths[x])),
        len(paths),
    )


def unit(k):
    return "11" * k if type(k) == int else k


def P(a, b, c):
    return (
        "1" * (a % 2) + "11" + ("11" * (a // 2)),
        "E",
        "11" + unit(b) + "011" + unit(c),
    )


def E(a, b, c, p=0):
    return "1" * p + "11" + unit(a), "E", "11" + unit(b) + "011" + unit(c)


def D(k, m, f):
    return ("0" + unit(m) + "0" + unit(k)).rstrip("0"), "D", "1" + f


def rules():
    yield 446, ("", "A", ""), P(8, 0, 1)
    yield 468, ("", "A", ""), D(3, 1, "11")
    h = ("", "", "")
    for p in [0, 1]:
        yield 446, E("a", 0, 0, p), h
        yield 446, E("a", 0, 1, p), E(1, 0, "a111111") if p else E(2, 2, "a11", 1)
        yield 446, E("a", 0, "d1111", p), E(1 + p, "a111111", "d", p)
        yield 446, E("a", "b11", 0, p), E("a" + "11" * (1 + p), 0, "b", 1 - p)
        yield 446, E("a", "b11", "c11", p), E("a111111", "b", "c", p)
    yield 468, D("k11", "m1111", "f"), D("k", "m11", "f111111")
    yield 468, D("k11", 1, "f"), D(0, "k11", "f111")
    yield 468, D(0, 1, "f"), h
    for p in [0, 1]:
        yield (
            468,
            D(0, 2, "j" + "1" * (4 + p)),
            D("j" + "11" * (4 - p), 1 + 2 * p, "1" * (2 + 3 * p)),
        )
        yield (
            468,
            D(0, "v111111", "j" + "1" * (4 + p)),
            D("v11", "j" + "11" * (4 + p), "1" * (5 - 3 * p)),
        )


def raw(m, x):
    # Do not drop blank padding here. Its exact form is used in generated proofs.
    l, q, r = x
    if not q or not (r or "0")[0] in "01":
        return
    j = 7 * (ord(q) - 65) + 3 * int((r or "0")[0])
    w, d, y = m[j : j + 3]
    if w == "-":
        return ("", "", "")
    if d == "R":
        return w + l, y, r[1:]
    if (l or "0")[0] in "01":
        return l[1:], y, (l or "0")[0] + w + r[1:]


def show(s):
    t = "nilT"
    for x in reversed(s):
        if x in ("$", "@"):
            assert t == "nilT"
            t = "l" if x == "$" else "r"
        elif x in "01":
            t = f"(t{x} {t})"
        elif x == "f":
            t = f"(ones f {t})"
        else:
            t = f"(ones (2 * {x}) {t})"
    return t


def cfg(l, q, r):
    if not q:
        return "halt"
    return f"(go {show(l)} {q} {show(r)})"


def spell(x):
    return cfg(*x)


sweeps = {}


def make_sweep(i, q, side, a, b, steps):
    key = i, q, side, a, b, steps
    if key in sweeps:
        return sweeps[key][0]
    name = f"sweep{len(sweeps)}"

    def ctx(left, right):
        l, r = (a + left, b + right) if side == "L" else (b + right, a + left)
        return cfg(l + "$", q, r + "@")

    src = ctx("n", "")
    dst = ctx("", "n")
    src1 = ctx("11n", "")
    mid = ctx("n", "11")
    t = "(t1 (t1 l)) r" if side == "R" else "l (t1 (t1 r))"
    script = f"""
private theorem {name} (n : Nat) (l r : Tape) :
    R m{i} {src} ({steps} * n) {dst} := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    have h : R m{i} {src1} {steps} {mid} := by rfl
    have k := h.trans (ih {t})
    have j := k.cost (show {steps} + {steps} * n = {steps} * (n + 1) by omega)
    simpa only [slide, Nat.mul_succ, ones] using j
"""
    sweeps[key] = (name, script)
    return name


names = [
    "entry446",
    "entry468",
    "even00",
    "even01",
    "even02",
    "even10",
    "even11",
    "odd00",
    "odd01",
    "odd02",
    "odd10",
    "odd11",
    "drain",
    "boundary",
    "stopOne",
    "twoEven",
    "largeEven",
    "twoOdd",
    "largeOdd",
]


def make_rule(i, x0, y, p, name):
    m = machines[i]
    x = norm(x0)
    args = sorted(set(x[0] + x[2]) - set("01"))
    prefix = f" ({' '.join(args)} : Nat)" if args else ""
    code = []
    cnt = 0
    cost = {v: 0 for v in args}

    def add(start, dest, steps, h):
        code.append(
            f"  have h{len(code)} : R m{i} {spell(start)} {steps} {spell(dest)} := by\n    {h}"
        )

    for action in p:
        if isinstance(action, int):
            cnt += action
            n = 0
            z = x
            while n < action:
                t = raw(m, z)
                if t is None:
                    assert n and z != norm(z)
                    h = f"(show R m{i} {spell(x)} {n} {spell(z)} by rfl)"
                    add(x, norm(z), n, f"simpa only [slide, pad0] using {h}")
                    x = norm(z)
                    z = x
                    action -= n
                    n = 0
                    continue
                z = t
                n += 1
            if z == norm(z):
                add(x, z, n, "rfl")
            else:
                h = f"(show R m{i} {spell(x)} {n} {spell(z)} by rfl)"
                add(x, norm(z), n, f"simpa only [slide, pad0] using {h}")
            x = norm(z)
        else:
            side, a, b, v, steps = action
            assert v != "f"
            cost[v] += steps
            l, q, r = x
            L, R = (l, r) if side == "L" else (r, l)
            newL = remove(L, a, v)
            rem = R[len(b) :]
            tar = norm(
                (a + newL, q, b + v + rem)
                if side == "L"
                else (b + v + rem, q, a + newL)
            )
            tail1, tail2 = (newL, rem) if side == "L" else (rem, newL)
            lemma = make_sweep(i, q, side, a, b, steps)
            h = f"{lemma} {v} {show(tail1)} {show(tail2)}"
            add(x, tar, f"({steps} * {v})", f"simpa only [slide, pad0] using {h}")
            x = tar
    assert x == norm(y)
    coststr = " + ".join([str(cnt)] + [f"{n} * {v}" for v, n in cost.items() if n])
    term = "h0"
    for j in range(1, len(code)):
        term = f"({term}.trans h{j})"
    code.append(f"  exact {term}.cost (by omega)")
    return (
        f"\ntheorem {name}{prefix} :\n    R m{i} {spell(norm(x0))} ({coststr}) {spell(norm(y))} := by\n"
        + "\n".join(code)
        + "\n"
    )


if __name__ == "__main__":
    certs = []
    bodies = []
    for (i, x, y), name in zip(rules(), names, strict=True):
        p = path(i, x, y)
        if not p:
            raise RuntimeError((i, x, y))
        certs.append([i, x, p, y])
        bodies.append(make_rule(i, x, y, p, name))
    with open("certs.json", "w") as out:
        out.write(json.dumps(certs, indent=1) + "\n")
    with open("Sweeps.lean", "w") as f:
        f.write(
            "/- Generated by generate.py. Recheck using Lean kernel. -/\nimport Machine\nnamespace Ternary\nopen Q Cfg\nset_option maxRecDepth 4000\nset_option maxHeartbeats 2500000\n"
        )
        for name, s in sweeps.values():
            f.write(s)
        for s in bodies:
            f.write(s)
        f.write("\nend Ternary\n")
