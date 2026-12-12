"""Independent finite differential audit. Python >= 3.10, a C++17 compiler."""
from __future__ import annotations
import argparse
import json
import os
from dataclasses import dataclass, replace
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CH = "1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE"
AH = "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"
A1 = AH.replace("---", "1RZ")
# State, time, head, left/right extrema, population, last expansions, rule mask.
# This small regression fixture also works without the full project data files.
CHECKPOINT = ("A", 10_000_000, 2824, -31, 4402, 4431, 7111045, 9995696, 3071)
REGRESS = [
    ("1RZ1RZ", 1, 1),
    ("1RB1LB_1LA1RZ", 6, 4),
    ("1RB1RZ_1LB0RC_1LC1LA", 21, 5),
    ("1RB1LB_1LA0LC_1RZ1LD_1RD0RA", 107, 13),
    ("1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA", 47176870, 4098),
]


@dataclass(frozen=True)
class Picture:
    q: str
    head: int
    start: int
    bits: str

    def trim(self):
        s = self.bits.strip("0")
        return Picture(self.q, self.head, self.start + self.bits.find("1") if s else 0, s)


BLANK = Picture("A", 0, 0, "")


class Driver:
    def __init__(self, proc):
        self.proc = proc
        self.requests = 0
        self.samples = 0
        self.total_steps = 0
        self.transitions = {CH: 0, A1: 0}

    def ask(self, machine, start, times):
        assert times and sorted(times) == times and times[0] >= 0
        print(machine, start.q, start.head, start.start, start.bits or "-", len(times), *times,
              file=self.proc.stdin, flush=True)
        self.requests += 1
        rows = []
        for _ in times:
            line = self.proc.stdout.readline()
            if not line:
                raise RuntimeError("interpreter did not supply every checkpoint")
            t, q, h, lo, hi, tl, tr, mask, l, bits = line.split()
            if machine in self.transitions:
                self.transitions[machine] |= int(mask)
            rows.append((int(t), Picture(q, int(h), int(l), "" if bits == "-" else bits),
                         tuple(map(int, (lo, hi, tl, tr, mask)))))
        self.samples += len(times)
        self.total_steps += rows[-1][0]
        return rows

    def check(self, machine, start, targets):
        times = sorted(targets)
        # Ask past the predicted halt too. The interpreter reports the first halt.
        extra = int(targets[times[-1]].q == "Z")
        rows = self.ask(machine, start, times + ([times[-1]+1] if extra else []))
        for t, (actual, picture, _) in zip(times, rows):
            expected = targets[t].trim()
            assert (actual, picture) == (t, expected), (machine, start, t, actual, expected, picture)
        if extra:
            assert rows[-1] == rows[-2]
        return rows[-1][2]


def hyd(a, b, h, tail=0):
    return Picture("E", h, h-b-a-1, "1"*a+"0"+"1"*b+"0"+"1"*tail)


def odd_failure(x, h, action):
    # F0 before writing: all ones to the right, except the third cell.
    j = (x-1)//2
    assert x == 2*j+1 and j >= 3
    t = 3*j*(j-1)-6
    p = h-x+2
    right = "110"+"1"*(3*j-6)
    f = Picture("F", p, p, "0"+right)
    z = Picture("Z", p+(1 if action[1] == "R" else -1), p, action[0]+right)
    assert z.bits.count("1") == 3*j-4+int(action[0])
    return {t-1: f, t: z}


def ah_round(x, a):
    u, odd = divmod(x, 2)
    assert x >= 6 and (not odd or a)
    return x+u, a+2-3*odd, 3*u*u+(-7 if odd else 2*a-1)


def ah_tests(driver):
    starts = {11: hyd(0, 4, 1), 12: Picture("F", 0, -3, "11111")}
    x, a, clock = 8, 0, 11
    for n in range(1, 21):
        x, a, dt = ah_round(x, a)
        clock += dt
        starts[clock] = hyd(a, x-4, x-7-n)
    trace = driver.check(A1, BLANK, starts)
    actual, pic, meta = driver.ask(A1, BLANK, [10_000_000])[0]
    assert (pic.q, actual, pic.head, *meta[:2], pic.bits.count("1"), *meta[2:]) == CHECKPOINT
    # Exercise both parities, all four completions, k=0, and long sparse credits.
    ok = fails = strips = 0
    for x0 in list(range(6, 100)) + [128, 129, 260, 261, 1024, 1025]:
        for a0 in (*range(8), 31, 91):
            h = 5-a0
            src = hyd(a0, x0-4, h)
            if x0 % 2 and a0 == 0:
                for action in ("0LZ", "1LZ", "0RZ", "1RZ"):
                    driver.check(AH.replace("---", action), src, odd_failure(x0, h, action))
                    fails += 1
            else:
                y, b, t = ah_round(x0, a0)
                driver.check(A1, src, {t: hyd(b, y-4, h+y-x0-1)})
                ok += 1
    for a0 in (0, 1, 2, 5, 19):
        for b0 in range(4, 14):
            for tail in (*range(16), 33, 97):
                driver.check(A1, hyd(a0,b0,-4,tail),
                             {2*tail+12: hyd(a0,b0-2,-6,tail+3)})
                strips += 1
    return dict(startup_E=11, startup_F=12, last_round=n, x=x, balance=a, time=clock,
                head=x-7-n, ones=x+a-4, mask_from_blank=trace[-1],
                frontier_match_at=actual, rounds=ok, failing_rounds=fails, strips=strips)


def digits(width, n):
    assert 0 <= n < 2**width
    return "".join("100" if n >> i & 1 else "111" for i in reversed(range(width)))


def cs(left, b, origin):
    return Picture("E", origin+len(left)-1, origin, left+"011100"+"1"*(3*(b+1)))


def block(width, n):
    return "111011"+digits(width, n)+"10010"


def setup(width, n, h, b, origin=0):
    return cs(block(width, n)+"1"*h, b, origin)


def finish(width, a, b, origin=0):
    left = "111011"+"100"*(width+1)+"111"+"100"*a+"10010111"
    return Picture("Z", origin-2+len(left), origin-2, left+"1"*(3*b+2))


def v2(n):
    assert n > 0
    return (n & -n).bit_length()-1


def factorial_v2(n):
    # Legendre sum, deliberately independent of popcount.
    return sum(n >> i for i in range(1, n.bit_length()))


def drain(n, j, b=0):
    assert 0 <= j <= n
    return 12*((4+b)*j + j*(j-1)//2 + factorial_v2(n)-factorial_v2(n-j))


def tailwork(b):
    return 3*b + 32 + drain(2**b-1, 2**b-1)


def advance(width, n, h, b, origin=0):
    # Count disjoint pieces, using factorial valuations for the inner loop.
    if n:
        dt = (3*h+17) + (4+12*v2(n)) + (5+(h+3)+2) + tailwork(b)
        return dt, setup(width, n-1, h+3*b+5, 2**b-1, origin)
    a, r = divmod(h, 3)
    assert r in (0,1)
    dt = (3*h+17) + 9*width + 24 + 3*(width+2) + 6 + 3*a
    if r == 1:
        fresh = (2**(width+2)-1)*2**a-1
        return dt+9+tailwork(b), setup(width+a+2, fresh, 3*b+2, 2**b-1, origin-2)
    final = finish(width,a,b,origin)
    assert final.bits.count("1") == width+a+3*b+16
    return dt+7, final


def ch_tests(driver):
    cp = {}
    for j in range(64):
        cp[821+drain(63,j)] = cs(block(3,7)+"11"+digits(6,63-j), j, -10)
    t0 = 821+drain(63,63)
    assert t0 == 27965 and cp[t0] == setup(3,7,20,63,-10)
    # Open the next 63-bit counter and predict full tape through 8192 decrements.
    pre = t0 + (3*20+17) + 4 + (5+23+2) + 3*63+32
    big = (1<<63)-1
    for j in (*range(65), 127, 128, 255, 256, 512, 1024, 2048, 4096, 8191, 8192):
        cp[pre+drain(big,j)] = cs(block(3,6)+"1"*25+digits(63,big-j),j,-10)
    trace = driver.check(CH, BLANK, cp)
    last = cp[max(cp)]
    tests = dict(increment=0, reset=0, halt=0, phases=0, drain=0)
    for width in range(1, 7):
        for n in range(1, 2**width):
            for h in (0, 1, 2, 3, 7, 21):
                for b in (0,1,2,3,5):
                    dt, dst = advance(width, n, h, b)
                    driver.check(CH, setup(width,n,h,b), {dt: dst})
                    tests["increment"] += 1
    for width in (0,1,2,3,6,10,19):
        for a in (*range(8), 20):
            for b in (0,1,2,3,4,5,7):
                for r in (0,1):
                    h = 3*a+r
                    dt, dst = advance(width, 0, h, b)
                    tests["reset" if r else "halt"] += 1
                    pred = {dt: dst}
                    if not r:
                        pred[dt-1] = replace(dst,q="B",head=dst.head-1)
                    driver.check(CH, setup(width,0,h,b), pred)
    # All intermediate counters including leading zeroes and nonzero tail offsets.
    for width in range(8):
        for n in range(2**width):
            b = n % 7
            left = "1110110"
            cases = {drain(n,j,b): cs(left+digits(width,n-j),b+j,-2) for j in range(n+1)}
            driver.check(CH, cases[0], cases)
            tests["drain"] += len(cases)
    # Whole phases include many carries. b=0,1 are fixed points, so long
    # outer counters are tractable. Also test small nonconstant tails.
    for s, stop in ((0,128), (1,128), (2,3)):
        for n in range(1,stop):
            if n % 3 == 0:
                continue
            width = n.bit_length()+1
            h, b, t = 3*s+2, 2**s-1, 0
            src = setup(width,n,h,b,-40)
            for i in range(n):
                # Deduct all initial outer carries once below.
                t += 63+4*h+3*b+tailwork(b)-3*b-32
                h, b = h+3*b+5, 2**b-1
            t += 12*factorial_v2(n)
            samples = {t: setup(width,0,h,b,-40)}
            # Avoid an infeasible reset after growing through 127.
            if b <= 7 or h % 3 == 0:
                elapsed, dst = advance(width,0,h,b,-40)
                samples[t+elapsed] = dst
            driver.check(CH, src, samples)
            tests["phases"] += 1
    return dict(first_drain=t0, next_drain=pre, largest_time=max(cp), head=last.head,
                ones=last.bits.count("1"), sample_count=len(cp), mask_from_blank=trace[-1],
                **tests)


def distinguish(driver, table, special):
    """Reject every one-instruction substitution at its first use.

    Choose each witness with an independent set-of-coordinates interpreter.
    The two halt slots need constructed (off-blank) starting tapes.
    """
    seen = {}
    for src in (BLANK, special):
        cells = {src.start+i for i,c in enumerate(src.bits) if c == "1"}
        h, q = src.head, src.q
        for t in range(1, 27966):
            slot = 7*(ord(q)-65) + 3*int(h in cells)
            v, d, q = table[slot:slot+3]
            (cells.add if v == "1" else cells.discard)(h)
            h += 1 if d == "R" else -1
            if slot not in seen:
                a, b = min(cells or {0}), max(cells or {0})
                bits = "".join("1" if i in cells else "0" for i in range(a,b+1))
                seen[slot] = (src,t,Picture(q,h,a,bits).trim())
            if q == "Z" or len(seen) == 11 and src == BLANK:
                break
    assert len(seen) == 12 and sum(src != BLANK for src,_,_ in seen.values()) == 1
    rejected = 0
    for slot,(src,t,expected) in seen.items():
        driver.check(table, src, {t:expected})
        for write in "01":
            for direction in "LR":
                for dest in "ABCDEFZ":
                    alt = table[:slot]+write+direction+dest+table[slot+3:]
                    if alt == table:
                        continue
                    actual, picture, _ = driver.ask(alt, src, [t])[0]
                    assert actual == t and picture != expected, (slot, alt, expected, picture)
                    rejected += 1
    assert rejected == 324
    return rejected


def references():
    """Compare project inputs when present. No downloads are required."""
    checked = []
    brief = ROOT/"BRIEF.txt"
    if brief.is_file():
        text = brief.read_text(encoding="utf-8")
        assert AH in text and CH in text
        checked.append("tables")
    snapshot = ROOT/"sources/515.txt"
    if snapshot.is_file():
        rows = snapshot.read_text(encoding="utf-8").splitlines()
        assert len(rows) == 515 and rows[32] == AH
        checked.append("holdout row")
    frontier = ROOT/"frontier/tested.tsv"
    if frontier.is_file():
        row = frontier.read_text(encoding="utf-8").splitlines()[32].split("\t")
        assert row[0] == AH
        assert (row[2], *(int(row[i]) for i in (1,3,4,5,6,7,8,10))) == CHECKPOINT
        checked.append("frontier row")
    print("Optional project inputs matched" if checked else "No optional project inputs found",
          ", ".join(checked), file=sys.stderr)


def verify():
    temp = HERE/".work"
    temp.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=temp) as work:
        exe = Path(work)/"literal"
        env = {**os.environ, "TMPDIR":work}
        if sys.platform == "darwin" and not env.get("SDKROOT"):
            env["SDKROOT"] = subprocess.check_output(["xcrun","--show-sdk-path"], text=True).strip()
        subprocess.run([env.get("CXX") or "c++", "-std=c++17", "-O3", "-Wall", "-Wextra",
                        str(HERE/"literal.cpp"), "-o", str(exe)], check=True, env=env)
        with subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
            d = Driver(proc)
            try:
                for m, t, ones in REGRESS:
                    actual, p, _ = d.ask(m, BLANK, [t+1])[0]
                    assert (actual,p.q,p.bits.count("1")) == (t,"Z",ones)
                result = {"BB1_to_BB5": [v[1:] for v in REGRESS],
                          "antihydra":ah_tests(d), "champion":ch_tests(d)}
                assert d.transitions == {CH:4095,A1:4095}
                result["rejected_mutants"] = {
                    "champion": distinguish(d,CH,setup(0,0,0,0)),
                    "antihydra": distinguish(d,A1,hyd(0,3,0)),
                }
                result.update(requests=d.requests,samples=d.samples,raw_transitions=d.total_steps,
                              all_12_rules_exercised=True)
            finally:
                proc.stdin.close()
            assert proc.wait() == 0
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--references", action="store_true",
                        help="also compare the optional project data files if present")
    if parser.parse_args().references:
        references()
    print(json.dumps(verify(),sort_keys=True,indent=2))
