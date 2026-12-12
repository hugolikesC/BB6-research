"""Independent finite checks for accelerate144.py. Standard library only."""

from itertools import product, groupby

import accelerate144 as fast
from accelerate144 import X, Y, Z
from checks import Machine, TM144, ones


def run_to_next(machine, limit):
    # Detect the first return one cell to the left. Then take the
    # fixed blank-edge steps to the next checkpoint in D.
    start = machine.pos
    assert machine.state == "D"
    while machine.pos >= start:
        assert machine.time < limit and machine.state != "H"
        machine.move()
    assert machine.state in ("E", "A")
    state = machine.state
    machine.run(3 if state == "E" else 10)
    assert machine.state == "D"
    return state


def matches(machine, word):
    assert machine.state == "D"
    assert machine.tape == {machine.pos - 1} | ones(word.bits(), machine.pos)


def check_seed():
    m = Machine(TM144)
    m.run(9)
    for _ in range(8):
        run_to_next(m, 1_828_818)
    assert (m.time, m.pos, len(m.tape)) == (1_828_818, -22, 92)
    matches(m, fast.seed())
    print("Epoch 8 agrees with 1,828,818 raw transitions from blank.")


def encode(k):
    return [sum(1 if c == "P" else -1 for c in g) for _, g in groupby(k)]


def slow_e(k):
    if k.endswith("PP"):
        return k[:-2] + "Q"
    if k.endswith("Q"):
        return slow_e(k[:-1]) + "PP"
    if k.endswith("QP"):
        return slow_j(k[:-2]) + "QP"
    raise fast.Blocked()


def slow_j(k):
    if k.endswith("P"):
        return slow_e(k[:-1]) + "P"
    if k.endswith("Q"):
        return slow_j(slow_j(k[:-1])) + "Q"
    raise fast.Blocked()


def check_decrements():
    checked = 0
    for n in range(11):
        for frames in product("PQ", repeat=n):
            k = "".join(frames)
            stack = encode(k)
            a, e = fast.capacities(stack)
            for side, fn, limit in (("E", slow_e, e), ("J", slow_j, a // 2)):
                old = k
                for count in range(min(8, limit) + 1):
                    work = stack.copy()
                    fast.decrement(work, count, side)
                    assert work == encode(old)
                    new_a, new_e = fast.capacities(work)
                    assert (new_e == e-count if side == "E" else new_a == a-2*count)
                    assert sum(x if x > 0 else -2*x for x in work) == n + k.count("Q")
                    checked += 1
                    if count < limit:
                        old = fn(old)
                try:
                    fast.decrement(stack.copy(), limit + 1, side)
                except fast.Blocked:
                    pass
                else:
                    raise AssertionError((k, side, limit))
    print(f"{checked} stack decrements matched the single-step definitions.")


def increment(w):
    # One carry on a literal suffix. S_k passes 2^k carries farther in.
    if w in ("", "1"):
        return Y + w
    if w.startswith(Z):
        return Y + w[4:]
    assert w.startswith(Y)
    tail = w[4:]
    if not tail.startswith(X):
        return Z + increment(tail)
    n = 0
    while tail.startswith(X):
        tail = tail[4:]
        n += 1
    return Y + X*n + add(tail, 1 << (n-1))


def add(w, n):
    for _ in range(n):
        w = increment(w)
    return w


def literal_fold(k, row, tag):
    if row:
        state, w = "E", ("1" if tag else Y)
    else:
        state, w = "C", Y + ("1" if tag else "")
    for letter in reversed(k):
        if letter == "Q":
            if state == "E":
                row += 1
            elif state == "C":
                w = Z + w
            else:
                w = Y + X*row + w
                row, state = 0, "C"
        elif state == "E":
            state = "A"
        elif state == "C":
            state, row = "E", 1
        else:
            w = add(w, 1 << (row-1))
            state, row = "E", row + 1
    if state == "C":
        raise fast.Blocked()
    if state == "E":
        w = add(w, 1 << (row-1))
    return "1"*(4*row+6) + w


def check_folds():
    count = 0
    for n in range(1, 8):
        for frames in product("PQ", repeat=n):
            k = "".join(frames)
            if k.count("P") % 2 == 0:
                continue
            for row, tag in [(0, False), (0, True), (1, False), (2, True), (2, False)]:
                exit_state = fast.Exit(encode(k), row, tag)
                if row and k[0] == "Q":
                    try:
                        fast.fold(exit_state)
                    except fast.Blocked:
                        continue
                    raise AssertionError(k)
                word = fast.fold(exit_state)
                expected = literal_fold(k, row, tag)
                assert word.bits() == expected, (k, row, tag)
                assert word.length() == len(expected)
                count += 1
    print(f"{count} compressed folds agree with individual P and Q operations.")


def check_raw():
    hits = blocked = 0
    for h in range(1, 4):
        for n in range(4):
            for v, tag in product(range(1 << n), [False, True]):
                for pre in ([], [(0, 0, 0)], [(0, 0, 1)], [(1, 1, 0)]):
                    word = fast.Word(h, pre + [(n, v, None)], tag)
                    try:
                        ex = fast.sweep(word)
                        successor = fast.fold(ex)
                    except fast.Blocked:
                        blocked += 1
                        continue
                    m = Machine(TM144, "D", word.bits(), left="1")
                    first = run_to_next(m, 2_000_000)
                    assert (first == "E") == (ex.row == 0)
                    if first == "E":
                        assert run_to_next(m, 2_000_000) == "A"
                    matches(m, successor)
                    hits += 1
    print(f"{hits} synthetic returns passed the raw test. {blocked} cases were outside the algorithm.")


def check_orbit():
    lengths = [147, 250, 430, 774, 1430, 2319, 3754, 6911, 12291, 19114,
               34374, 62662, 110647, 188466, 357311]
    w = fast.seed()
    for i, length in enumerate(lengths):
        if i:
            w = fast.fold(fast.sweep(w))
        assert w.length() == length
    print(f"Regression test passed through {len(lengths)-1} shifts.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_seed()
    check_decrements()
    check_folds()
    check_raw()
    check_orbit()
