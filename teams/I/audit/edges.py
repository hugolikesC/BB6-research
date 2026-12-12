"""Independent checks of cut geometry and bounded interval simulators."""
import argparse
from pathlib import Path
import subprocess

if not __debug__:
    raise SystemExit('Run with assertions enabled')

ROOT = Path(__file__).resolve().parents[3]
TABLES = (ROOT/'sources/515.txt').read_text().splitlines()


def geometry():
    # Enumerate every legal entry in the variable-radius recurrence.
    arcs = 0
    for b in range(2, 7):
        for k in range(2, 257):
            for off in range(1-k, k):
                for p in (off*b-1, off*b):
                    # C++ integer division truncates toward zero.
                    got = (p+1)//b if p >= 0 else -((-p)//b)
                    assert got == off
                radii = range(1, k) if not off else {k-abs(off), min(abs(off), k-abs(off))}
                for r in radii:
                    assert 1 <= r < k and abs(off)+r <= k
                    assert off-r == -k or abs(off-r) < k
                    assert off+r == k or abs(off+r) < k
                    arcs += 2
    # Explicitly test both edges of every possible mask used by arches.
    for w in range(1, 65):
        word = (1 << w)-1
        for touched in range(w+1):
            left = word ^ ((1 << (w-touched))-1)
            right = (1 << touched)-1
            assert left == sum(1 << k for k in range(w-touched, w))
            assert right == sum(1 << k for k in range(touched))
    print('Checked variable-radius outgoing arcs', arcs, 'and 64 bit-mask widths')


def expected(table, start, budget):
    if budget == 1 << 60:
        # A two-cell oscillator from blank, including the first two writes.
        assert table in ('1RB1RB_1LA1LA', '1LB1LB_1RA1RA')
        lo = -int(table[1] == 'L')
        return [str(x) for x in (budget, 'A', 0, lo, lo+1, 2, 15, '11')]
    rules = [x[i:i+3].replace('---', '1RZ') for x in table.split('_') for i in (0, 3)]
    tape, q = set(), start.upper()
    lo = hi = p = t = mask = 0
    while t < budget and q != 'Z':
        key = 2*'ABCDEF'.index(q)+int(p in tape)
        mask |= 1 << key
        mark, move, q = rules[key]
        (tape.add if mark == '1' else tape.discard)(p)
        p += 1 if move == 'R' else -1
        lo, hi = min(lo, p), max(hi, p)
        t += 1
    full = ''.join('01'[j in tape] for j in range(lo, hi+1))
    return [str(x) for x in (t, q, p, lo, hi, len(tape), mask, full)]


def invoke(args, text='', valid=True):
    p = subprocess.run(list(map(str, args)), input=text, text=True, capture_output=True)
    if valid:
        assert p.returncode == 0, (args, p.stderr)
        return [line.split('\t') for line in p.stdout.splitlines()]
    assert p.returncode == 2 and not p.stdout, (args, text, p.returncode)


def test(arches, halo):
    queries = []
    for table in ('1RA1RA', '1RA---', '0LA---', '1LA0RA', '1RB0LA_0LA1RZ'):
        for budget in (0, 1, 2, 63, 64, 65, 127, 128, 129, 1535, 1536, 1537):
            queries.append((table, 'a', budget))
    for table in ('1RB1RB_1LA1LA', '1LB1LB_1RA1RA'):
        queries.append((table, 'A', 1 << 60))
    for i in (2, 25, 94, 136, 144, 395, 446):
        for start in 'AF':
            queries.append((TABLES[i-1], start, 4097))
    for a in ('---', '0LZ', '0RZ', '1LZ', '1RZ'):
        queries.extend([(a+'1RA', 'A', 1), ('1RB1RA_'+a+'1RA', 'A', 2)])
    lines = ''.join(f'{i} {t} {q} {n}\n' for i, (t, q, n) in enumerate(queries))
    truth = [[str(i), *expected(*x)] for i, x in enumerate(queries)]
    configs = [(arches, 1, 0, 0), (arches, 1, 6, 1), (arches, 64, 0, 1),
               (arches, 3, 4, 1), (halo, 2, 1, 1, 1, 0), (halo, 6, 256, 1, 1, 0),
               (halo, 3, 7, 0, 1, 1), (halo, 4, 8, 7, 0, 1)]
    partial = cross = 0
    for binary, width, *extra in configs:
        rows = invoke([binary, width, 500000, 'full', *extra], lines)
        assert len(rows) == len(truth)
        for got, want in zip(rows, truth):
            assert got[:9] == want, (binary, width, extra, got[:9], want)
            assert sum(int(got[i]) for i in (10, 11, 13)) == int(got[1])
            partial += int(got[18])
            cross += int(got[16])
    assert partial and cross
    print('Compared complete tapes', len(configs)*len(queries),
          'partial hits', partial, 'steps reused across tables', cross)
    rejected = 0
    for binary, width, extra in ((arches, 1, [0]), (halo, 2, [1])):
        cmd = [binary, width, 20, 'full', *extra]
        rows = invoke(cmd, '1 1RA1RA A 100000\n2 1RZ--- A 1\n3 1RA1RA A 1\n')
        assert rows[0][1] == 'LIMIT'
        for got, table in zip(rows[1:], ('1RZ---', '1RA1RA')):
            assert got[1:9] == expected(table, 'A', 1)
        for q in ('1 1RA1RA A', '1 1RB1RA A 0', '1 1RA--- Z 1', '1 1RA--- A -1',
                  '1 1RA--- A 1152921504606846977', '1 1RA--- A 18446744073709551616',
                  '1 1RA--- AA 1', '1 1RA---:1RB--- A 1', '1 0XR--- A 1'):
            invoke(cmd, q+'\n', valid=False)
            rejected += 1
    for binary, params in ((arches, [(0,), (65,), (64, 1, 'sample', 1), (1, 1, 'sample', 64)]),
                           (halo, [(1,), (7,), (2, 1, 'sample', 0), (2, 1, 'sample', 257),
                                   (2, 1, 'sample', 8, 9), (2, 1, 'sample', 8, 1, 1, 2)])):
        for args in params:
            invoke([binary, *args], valid=False)
            rejected += 1
    print('Rejected malformed inputs', rejected, 'and reset after both resource limits')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('arches', type=Path)
    parser.add_argument('halo', type=Path)
    args = parser.parse_args()
    geometry()
    test(args.arches.resolve(), args.halo.resolve())
