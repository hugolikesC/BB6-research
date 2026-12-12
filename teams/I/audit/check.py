"""Adversarial checks for strips1 run interpolation, Python 3.9+."""
import argparse
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import Cursor, Table, verify  # noqa: E402

if not __debug__:
    raise SystemExit("This audit needs Python assertions enabled")


def differences(first, last):
    """Nonzero differences in physical order and total left difference."""
    assert first.controls() == last.controls()
    d = [[b[1]-a[1] for a, b in zip(x, y)] for x, y in zip(first.tape, last.tape)]
    return [k for k in d[0]+d[1][::-1] if k], sum(d[0])


def transport(first, last, before):
    sequence, left = before
    after, now = differences(first, last)
    assert len(after) <= len(sequence)
    if len(after) == len(sequence):
        assert after == sequence
        assert last.cut-first.cut == first.m.width*(now-left)
        return True
    return False


class Exit:
    """Abstract an already certified nonhalting first exit, width one."""
    start = 0
    width = 1
    macros = 0

    def __init__(self, side, write, repeat):
        self.side, self.write, self.repeat = side, write, repeat

    def first(self, word, q, side, limit):
        assert limit is None and q == 0
        # The retained word is 0. A changed state suppresses grouping.
        x = 2 if self.side else -1
        return 5, int(not self.repeat), self.write << (1-self.side), x, min(side, x), max(side, x), 1


def midpoint_cases():
    # Abstract exits include local actions that need not occur on a real table.
    # This tests the stack transformation for a larger family of controls.
    checked = split = fixed = infinite = 0
    for direction, write, incoming, repeat in product(range(2), repeat=4):
        m = Exit(direction, write, repeat)
        for ns, nd in product(range(4), range(3)):
            if repeat and ns == 0 and incoming == 0:
                infinite += 1
                continue
            for lengths in product((1, 3), repeat=2*(ns+nd)):
                start, middle, end = [Cursor(m) for _ in range(3)]
                for i, c in enumerate((start, middle, end)):
                    c.side = direction
                    c.reg[direction] = incoming
                    c.p = c.lo = c.hi = direction-1
                    for j, size in enumerate((ns, nd)):
                        for k in range(size):
                            # Two words, canonical stacks, implicit zero tails.
                            n = lengths[2*(j*ns+k):2*(j*ns+k)+2]
                            c.tape[direction ^ j].append((1-k%2, (n[0]*(2-i)+n[1]*i)//2))
                before = differences(start, end)
                a, b, c = start.move(), middle.move(), end.move()
                if start.controls() != end.controls():
                    split += 1
                    continue
                checked += 1
                fixed += int(transport(start, end, before))
                assert start.controls() == middle.controls()
                for j in (0, 1):
                    for x, y, z in zip(start.tape[j], middle.tape[j], end.tape[j]):
                        assert x[1]+z[1] == 2*y[1]
                    assert a[j]+c[j] == 2*b[j]
                for f in ('time', 'cut', 'p'):
                    assert getattr(start, f)+getattr(end, f) == 2*getattr(middle, f)
    print('Equal controls', checked, 'intact slope count', fixed,
          'exhaustion branches distinguished', split, 'infinite shapes excluded', infinite)


def transcript(path, selected):
    lines = []
    for line in path.read_text().splitlines():
        if line.startswith('strips1 '):
            keep = not selected or line.split()[1] in selected
        if keep:
            lines.append(line)
    endpoints = applications = 0
    for line in lines:
        kind, *fields = line.split()
        if kind == 'strips1':
            budget = int(fields[3])
            source = Cursor(Table(fields[1], fields[2], int(fields[4])))
        elif kind == 'batch':
            when, period, copies, *delta = map(int, fields)
            source.until(when, budget)
            first, last = source.shift(delta, 0), source.shift(delta, copies-1)
            before = differences(first, last)
            for _ in range(period):
                first.move()
                last.move()
                assert transport(first, last, before)
                applications += 1
            assert last.cut == first.cut
            assert differences(first, last) == before
            source.batch(period, copies, delta, budget)
            endpoints += 1
        else:
            assert kind == 'end'
            source.until(int(fields[0]), budget)
            assert source.conclusion() == list(map(int, fields))
    assert endpoints > 0
    print('Verified constant displacement on', endpoints, 'batches and', applications, 'group pairs')


def corruptions(path):
    records = path.read_text().splitlines()
    i = next(i for i, x in enumerate(records) if x.startswith('strips1 431 '))
    j = next(j for j in range(i+1, len(records)) if records[j].startswith('end '))
    sample = records[i:j+1]
    assert len(list(verify(sample))) == 1
    batch = sample[1].split()
    cases = [sample[:-1], [sample[0], 'limit'], [sample[0], 'unknown'], [sample[0], 'end 0']]
    for k in range(4, len(batch)):
        b = batch[:]
        b[k] = str(int(b[k])+1)
        cases.append([sample[0], ' '.join(b), *sample[2:]])
    for bad in cases:
        try:
            list(verify(bad))
        except ValueError:
            pass
        else:
            raise AssertionError(bad)
    print('Rejected', len(cases), 'corrupted or incomplete transcripts')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cert', type=Path, default=HERE.parents[2]/'review/strips/prefixes.cert')
    parser.add_argument('--all', action='store_true', help='check every stored batch')
    args = parser.parse_args()
    midpoint_cases()
    transcript(args.cert, set() if args.all else {'1', '431', '446', '468'})
    corruptions(args.cert)
