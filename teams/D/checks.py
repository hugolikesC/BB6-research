"""Executable cross-checks for lines 144 and 400. Standard library only.

The transition executor uses absolute integer cells and explicit writes.
The tests are finite supplements to the Lean proofs.
"""
from itertools import product
from pathlib import Path

import renewal400 as model

TM144 = "1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD"
TM400 = "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA"


def ones(w, start=0):
    return {i for i, bit in enumerate(w, start) if bit == "1"}


class Machine:
    def __init__(self, table, state="A", word="", left=""):
        self.actions = {}
        for s, row in zip("ABCDEF", table.split("_")):
            for b in range(2):
                action = row[3*b:3*b + 3]
                ink, direction, dst = "1RH" if action == "---" else action
                self.actions[s, b] = ink == "1", 1 if direction == "R" else -1, dst
        self.pos = self.time = 0
        self.tape = ones(word) | ones(left, -len(left))
        self.state = state

    def move(self):
        write, dx, self.state = self.actions[self.state, self.pos in self.tape]
        if write:
            self.tape.add(self.pos)
        else:
            self.tape.discard(self.pos)
        self.pos += dx
        self.time += 1

    def run(self, steps):
        for _ in range(steps):
            self.move()


def snapshot():
    # A standalone distribution works without the source snapshot.
    path = Path(__file__).resolve().parents[2] / "sources" / "515.txt"
    if path.exists():
        lines = path.read_text().splitlines()
        assert lines[143] == TM144 and lines[399] == TM400
        print("Both one-based line numbers match the local 515 snapshot.")


X, Y, Z = "1111", "0001", "0000"


def return144(w):
    """Inductive local rules. Encountering a missing rule fails the test."""
    if not w.startswith("1"):
        return "E", "1" + w[1:]
    if w.startswith("11"):
        tag, v = return144(w[2:])
        if tag == "E":
            return "A", v
        tag, v = return144(v)
        return tag, (Z if tag == "A" else X) + v
    assert not w.startswith("101")
    tag, v = return144(w[3:])
    if tag == "E":
        return "A", "1" + v
    return "E", X + "1" + v


def local144(w):
    m = Machine(TM144, "D", w, left="1")
    tag, v = return144(w)
    while m.pos >= 0:
        assert m.time < 300_000 and m.state != "H"
        m.move()
    expected = v if tag == "E" else "00" + v
    assert (m.pos, m.state, m.tape) == (-1, tag, {-1} | ones(expected))
    m.run(3 if tag == "E" else 10)
    nxt = ("11" if tag == "E" else "11111") + v
    p = -2 if tag == "E" else -3
    assert (m.pos, m.state, m.tape) == (p, "D", {p-1} | ones(nxt, p))
    return nxt.rstrip("0")


def check144():
    machine = Machine(TM144)
    machine.run(9)
    assert (machine.pos, machine.state, machine.tape) == (-1, "D", set(range(-2, 4)))
    samples = ["", Y, Z + Y, Y + "1", Y + X, Y + X + "1", Y + X + Y, Y + Z + Y]
    count = 0
    for length in range(3):
        for prefix in product([X, Y, Z], repeat=length):
            for bit, tail in product("01", samples):
                local144("111" + "".join(prefix) + bit + tail)
                count += 1
    # The safeEra input grammar is not closed under the epoch map.
    assert local144("1"*10 + Z + Y) == "1"*5 + Z + "1"*15
    # A nearby excluded pattern actually halts, even with a blank left side.
    halt = Machine(TM144, "D", "10101")
    halt.run(5)
    assert halt.state == "H"
    print(f"144 passed {count} full local returns and two boundary cases.")


def raw400(seed):
    """Match whole configurations at the first two ordinary checkpoints."""
    machine = Machine(TM400)
    for t, pos, w in [(2727, -15, seed), (73121, -27, model.checked_epoch(*seed))]:
        machine.run(t - machine.time)
        state, word = model.active(*w)
        assert (machine.pos, machine.state, machine.tape) == (pos, state, ones(word, pos + 1))
    print("400 raw checkpoints agree at steps 2727 and 73121.")


def check_excursion(word, tag, result):
    machine = Machine(TM400, word=word, left="101")
    while machine.pos >= 0:
        assert machine.time < 400_000 and machine.state != "H"
        machine.move()
    expected = ("11" if tag == "D" else "") + result
    assert (machine.pos, machine.state, machine.tape) == (-1, tag, {-3, -1} | ones(expected))


def small_words():
    """Every combination in a finite grid of digits and separators."""
    for j in [1, 2, 3]:
        yield (model.Z(j),)
        for m in range(1, 5):
            for v in range(1 << m):
                yield (model.B(m, v), model.Z(j))
                for k in range(3):
                    yield (model.S(k), model.B(m, v), model.Z(j))


def check400():
    raw400(model.SEED)
    count = 0
    for w in small_words():
        for power in [1, 2, 4, 8, 17]:
            assert model.potential(model.carry(w, power)) == model.potential(w) + power
        check_excursion("01" + model.encode(w), "D", model.encode(model.carry(w, 1)))
        count += 1
    print(f"400 passed {count} raw ordinary carries and {5*count} value checks.")

    # Directly test the contact countdown with both choices of inserted bit.
    contacts = calls = 0
    for bit, length, k in product(range(2), range(4), range(3)):
        for value in range(1 << length):
            w = (model.S(k), model.Z(1))
            marked = model.Mixed(length, value, bit, w)
            j, pair = model.contact(marked)
            word = model.encode((model.B(length, value),)) + str(bit) + model.encode(w)
            for _ in range(j):
                machine = Machine(TM400, word="010" + word)
                while machine.pos >= 0:
                    assert machine.time < 400_000 and machine.state != "H"
                    machine.move()
                assert machine.state == "D" and {0, 1, 2} <= machine.tape
                word = "".join("1" if i in machine.tape else "0"
                               for i in range(3, max(machine.tape) + 1))
            check_excursion("010" + word, "C", model.encode(pair))
            contacts += 1
            calls += j + 1
    print(f"400 passed {contacts} contact tests with {calls} raw excursions.")

    # At zero value the short-prefix proviso is necessary for this proof.
    example = (model.B(5, 31), model.S(1), model.Z(1))
    assert model.potential(example) == 0 and not model.invariant(2, example)
    n, u = model.clear(2, example)
    assert n == 6 and model.contact(u)[0] == 23
    assert 23 >= 1 << ((n + 1) // 2)

    tests = 0
    for w in small_words():
        for n in range(2, 14, 2):
            if model.invariant(n, w):
                model.checked_epoch(n, w)
                tests += 1
    state = model.SEED
    for _ in range(100):
        state = model.checked_epoch(*state)
    print(f"400 passed {tests} admissible synthetic renewals and 100 blank-orbit cycles.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require Python assertions.")
    snapshot()
    check144()
    check400()
