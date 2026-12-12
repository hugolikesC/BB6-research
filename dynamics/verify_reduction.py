#!/usr/bin/env python3
"""Independent absolute-coordinate differential checks for Antihydra. Python >=3.9."""
import argparse
import json

TABLE = "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_1RZ0RA"
RULES = {(chr(65+i), b): row[3*b:3*b+3]
         for i, row in enumerate(TABLE.split("_")) for b in (0, 1)}


def raw(state, head, tape, steps):
    """Single-cell program. Halt is a genuine final step, never a self-loop."""
    tape = set(tape)
    for _ in range(steps):
        v, d, state = RULES[state, int(head in tape)]
        if v == "1":
            tape.add(head)
        else:
            tape.discard(head)
        head += 1 if d == "R" else -1
    return state, head, tape


def P(a, b, t=0, head=0):
    # Ordered left to right: 1^a 0 1^b [E0] 1^t
    return "E", head, {*range(head-b-a-1, head-b-1), *range(head-b, head),
                       *range(head+1, head+t+1)}


def expected(a, b, h):
    k, odd = divmod(b-2, 2)
    if not odd:
        return 3*k*k+18*k+2*a+26, P(a+2, 3*k+5, 0, h+k+2)
    if a:
        return 3*k*k+18*k+20, P(a-1, 3*k+6, 0, h+k+2)
    fhead = h - 2*k - 5
    tape = {fhead+1, fhead+2, *range(fhead+4, fhead+7+3*k)}
    return 3*k*k+15*k+11, ("F", fhead, tape)


def differential():
    state, head, tape = raw("A", 0, set(), 11)
    assert (state, head, tape) == P(0, 4, 0, head)
    start = head
    rounds, strips, final = 0, 0, 0
    for a in range(13):
        for b in range(2, 72):
            h = a-2*b
            t, end = expected(a, b, h)
            direct = raw(*P(a, b, 0, h), t)
            assert direct == end, (a, b, t, direct, end)
            rounds += 1
            if end[0] == "F":
                assert end[1] not in end[2]
                assert raw(*end, 1) == ("Z", end[1]+1, end[2] | {end[1]})
                final += 1
            if b >= 4:
                for l in (0, 1, 2, 5, 19):
                    assert raw(*P(a, b, l, h), 2*l+12) == P(a, b-2, l+3, h-2)
                    strips += 1
    tm = 11
    a, b = 0, 4
    initial = [(tm, head, a, b)]
    while b < 1300:
        delay, end = expected(a,b,head)
        state, head, tape = raw(state, head, tape, delay)
        assert (state, head, tape) == end
        tm += delay
        a += 2 if b%2 == 0 else -1
        b = 3*b//2+2
        assert (state, head, tape) == P(a,b,0,head)
        initial.append((tm, head, a, b))
    return dict(startup_head=start, main_rounds=rounds, strip_rounds=strips,
                final_actions=final, prefix_clock_head_credit_run=initial)


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def pair(x):
    assert x >= 2 and x % 2 == 0
    r = v2(x)
    y = 3**r * (x >> r)
    s = v2(y-1)
    z = 3**s * ((y-1) >> s) + 1
    return r, y, s, z


def paired_checks():
    for x in range(2, 100002, 2):
        r, y, s, z = pair(x)
        a = x
        for _ in range(r):
            assert a%2 == 0
            a = 3*a//2
        assert a == y
        for _ in range(s):
            assert a%2 == 1
            a = 3*a//2
        assert a == z and z % 2 == 0
    x = 8
    endpoints = []
    n = credit = 0
    for _ in range(30):
        r, y, s, z = pair(x)
        n += r+s
        credit += 2*r-s
        endpoints.append([n,r,s,z,credit])
        x = z
    assert endpoints[0] == [4,3,1,40,5]
    return dict(pairs_checked=50000, first_endpoints_n_r_s_z_credit=endpoints)


def literal(x, n):
    score = minimum = 0
    for _ in range(n):
        score += 2 if x%2 == 0 else -1
        minimum = min(minimum, score)
        x = (3*x)//2
    return x, score, minimum


def fast(n, x=8):
    """Block splitting after Kuperberg, with exact prefix minima and sums."""
    if n <= 128:
        return literal(x, n)
    k = n//2
    a, s1, lo1 = fast(k, x % (1 << k))
    v = (x >> k) * 3**k + a
    j = n-k
    b, s2, lo2 = fast(j, v % (1 << j))
    return (v >> j)*3**j + b, s1+s2, min(lo1,s1+lo2)


def prefix_check(exponent):
    for x in (1, 2, 3, 8, 17, 127, 2**2027+149):
        for n in (0,1,2,4,127,128,129,153,255,256,257,513,3000,8000):
            assert fast(n,x) == literal(x,n)
    n = 1 << exponent
    y, score, low = fast(n)
    assert low >= 0
    # Include the starting value of this extension as a spot checkable checksum.
    return dict(n=n, credit=score, minimum_including_zero=low,
                final_bitlength=y.bit_length(), final_mod_2_128=y % (1<<128))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    p = argparse.ArgumentParser()
    p.add_argument("--exponent", type=int, default=20)
    args = p.parse_args()
    result = dict(table=TABLE, literal=differential(), arithmetic=paired_checks(),
                  block_prefix=prefix_check(args.exponent))
    print(json.dumps(result, indent=2))
