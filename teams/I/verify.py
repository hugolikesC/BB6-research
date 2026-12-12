"""Check strips1 prefix certificates using integer endpoint interpolation.

The verifier has no dependency on the C++ implementation, the search heuristic,
the snapshot or stored first exits. Python 3.9+, standard library only.
"""
import argparse
import re
import sys

STATES = "ABCDEFZ"
MAX = 1 << 60


def require(condition, why):
    if not condition:
        raise ValueError(why)


class Table:
    def __init__(self, table, start, width):
        rows = table.split('_')
        require(1 <= len(rows) <= 6 and start in list(STATES[:len(rows)]), 'invalid states')
        self.start = STATES.index(start)
        self.rule = []
        for row in rows:
            require(len(row) == 6, 'invalid row')
            for aa in (row[:3], row[3:]):
                a = '1RZ' if aa == '---' else aa
                require(re.fullmatch('[01][LR]['+STATES[:len(rows)]+'Z]', a), 'invalid rule')
                self.rule.append((int(a[0]), 1 if a[1] == 'R' else -1, STATES.index(a[2])))
        require(1 <= width <= 16, 'unsupported block size')
        self.width = width
        self.cache = {}
        self.raw = self.macros = self.batches = 0

    def first(self, word, q, side, limit):
        """Interpret the entire *pair* one action at a time, with a cycle shortcut."""
        key = word, q, side
        hit = self.cache.get(key)
        if hit and (limit is None or hit[0] <= limit):
            return hit
        x = low = high = self.width - 1 + side
        n = mask = 0
        snapshot = None
        checkpoint = 0
        while 0 <= x < 2*self.width and q != 6 and n != limit:
            if (word, q, x) == snapshot:
                require(limit is not None, 'cycle inside claimed exit')
                length = n - checkpoint
                n += (limit - n) // length * length
                if n == limit:
                    break
            if not n or n >= 2*checkpoint+1:
                checkpoint, snapshot = n, (word, q, x)
            bit = (word >> x) & 1
            index = 2*q + bit
            mask |= 1 << index
            put, move, q = self.rule[index]
            word ^= (bit ^ put) << x
            x += move
            n += 1
            self.raw += 1
            low, high = min(low, x), max(high, x)
        answer = n, q, word, x, low, high, mask
        if q == 6 or x < 0 or x >= 2*self.width:
            if len(self.cache) >= 16384:
                self.cache.clear()
            self.cache[key] = answer
        return answer


class Cursor:
    def __init__(self, machine):
        self.m = machine
        self.q = machine.start
        self.side = 1
        self.tape = [[], []]  # (word, length), nearest last
        self.reg = [0, 0]
        self.cut = self.p = self.lo = self.hi = self.time = self.mask = 0

    def controls(self):
        return (self.q, self.side, self.reg,
                [[w for w, _ in stack] for stack in self.tape])

    def shift(self, delta, i):
        """Start a translated copy of the current configuration at cut 0."""
        c = Cursor(self.m)
        c.q, c.side, c.reg = self.q, self.side, self.reg[:]
        c.p = c.lo = c.hi = self.side - 1
        k = 0
        for j, stack in enumerate(self.tape):
            for w, n in stack:
                n += delta[k]*i
                require(n > 0, 'nonpositive endpoint run')
                c.tape[j].append((w, n))
                k += 1
        return c

    def move(self, limit=None):
        """With no time limit, require an entire finite nonhalting group."""
        self.m.macros += 1
        require(self.q != 6 and (limit is None or limit > 0), 'late move')
        w = self.m.width
        dt, state, word, x, low, high, mask = self.m.first(
            self.reg[0] + (self.reg[1] << w), self.q, self.side, limit)
        self.mask |= mask
        out = [word % (1 << w), word >> w]
        lo, hi = self.cut-w+low, self.cut-w+high
        if state == 6 or dt == limit:
            require(limit is not None, 'terminal exit inside batch')
            self.reg, self.p, self.q = out, self.cut-w+x, state
            self.time += dt
        else:
            require(x in (-1, 2*w), 'bad exit')
            side = int(x == 2*w)
            source, dest = self.tape[side], self.tape[1-side]
            reps = 1
            if (side, state, out[side]) == (self.side, self.q, self.reg[1-side]):
                if source and source[-1][0] == self.reg[side]:
                    u, n = source.pop()
                    extra = n if limit is None else min(n, limit//dt-1)
                    reps += extra
                    if extra != n:
                        source.append((u, n-extra))
                elif not source and self.reg[side] == 0:
                    require(limit is not None, 'infinite run in batch')
                    reps = limit//dt
            if source:
                front, count = source.pop()
                if count > 1:
                    source.append((front, count-1))
            else:
                front = 0
            write = out[1-side]
            if dest and dest[-1][0] == write:
                dest.append((write, dest.pop()[1]+reps))
            elif write or dest:
                dest.append((write, reps))
            self.reg[side], self.reg[1-side] = front, out[side]
            self.q, self.side = state, side
            self.time += reps*dt
            self.cut += (2*side-1)*w*reps
            self.p = self.cut-1+side
            if side:
                hi += (reps-1)*w
            else:
                lo -= (reps-1)*w
        self.lo, self.hi = min(self.lo, lo), max(self.hi, hi)
        return lo, hi

    def until(self, target, budget):
        while self.time < target and self.q != 6:
            self.move(budget-self.time)
        require(self.time == target, 'bad or unreachable macro time')

    def batch(self, period, copies, delta, budget):
        """Two equal-control paths certify every integer interpolation."""
        require(1 <= period <= 4096 and 2 <= copies <= budget-self.time, 'bad batch size')
        require(sum(map(len, self.tape)) == len(delta), 'bad slope list')
        first = self.shift(delta, 0)
        last = self.shift(delta, copies-1)
        extents = []
        for _ in range(period):
            extents.append((first.move(), last.move()))
            require(first.controls() == last.controls(), 'different run branches')
        for c, i in ((first, 1), (last, copies)):
            target = self.shift(delta, i)
            require(c.controls() == target.controls() and c.tape == target.tape, 'false induction')
        require(first.mask == last.mask, 'mask mismatch')

        def dif(x, y):
            q, r = divmod(y-x, copies-1)
            require(not r, 'nonintegral slope')
            return q

        duration = first.time + last.time
        require((duration*copies) % 2 == 0, 'nonintegral clock')
        self.time += duration*copies//2
        require(self.time <= budget, 'past budget')
        self.mask |= first.mask
        motion = dif(first.cut, last.cut)

        def translate(i):
            return self.cut + first.cut*i + motion*(i*(i-1)//2)

        for one, final in extents:
            for side in (0, 1):
                # Quadratic trajectory through copies. Check the endpoints
                # and the integer neighbours of the real extremum.
                slope = dif(one[side], final[side])
                points = [0, copies-1]
                if motion:
                    center = (motion - 2*(slope+first.cut)) // (2*motion)
                    points.extend((center, center+1))
                for i in points:
                    if 0 <= i < copies:
                        p = translate(i) + one[side] + slope*i
                        if side:
                            self.hi = max(self.hi, p)
                        else:
                            self.lo = min(self.lo, p)
        self.cut = translate(copies)
        self.p = self.cut-1+self.side
        self.tape = last.tape
        self.m.batches += 1

    def conclusion(self):
        ones = sum(bin(w).count('1') for w in self.reg)
        ones += sum(n*bin(w).count('1') for stack in self.tape for w, n in stack)
        fields = [self.time, self.q, self.p, self.lo, self.hi, ones, self.mask,
                  self.cut, self.reg[0], self.reg[1]]
        for stack in self.tape:
            fields.append(len(stack))
            for pair in stack:
                fields.extend(pair)
        return fields

    def sample(self, mirror):
        w = self.m.width

        def read(x):
            j = int(x >= self.cut)
            k = (x-self.cut if j else self.cut-1-x)//w
            if not k:
                word = self.reg[j]
            else:
                for word, n in reversed(self.tape[j]):
                    if k <= n:
                        break
                    k -= n
                else:
                    return '0'
            return str((word >> ((x-self.cut) % w)) & 1)

        def bits(start, end):
            return ''.join(read(k) for k in range(max(self.lo, start), min(self.hi, end)+1))
        if self.hi-self.lo < 192:
            return bits(self.lo, self.hi)
        return '..'.join([bits(self.lo, self.lo+47), bits(self.p-48+mirror, self.p+47+mirror),
                          bits(self.hi-47, self.hi)])


def verify(lines):
    """Yield ID, table, start state, budget, checked cursor and mirror convention."""
    iterator = iter(lines)
    for header in iterator:
        kind, name, text, start, budget, width, mirror = header.split()
        budget, width, mirror = int(budget), int(width), int(mirror)
        require(kind == 'strips1' and 0 <= budget <= MAX and mirror in (0, 1), 'bad header')
        c = Cursor(Table(text, start, width))
        for line in iterator:
            kind, *args = line.split()
            numbers = list(map(int, args))
            if kind == 'batch':
                when, period, count, *delta = numbers
                require(0 <= when < budget, 'invalid start')
                c.until(when, budget)
                c.batch(period, count, delta, budget)
            elif kind == 'end':
                require(numbers and 0 <= numbers[0] <= budget, 'invalid end')
                c.until(numbers[0], budget)
                require(c.time == budget or c.q == 6, 'early cutoff')
                require(c.conclusion() == numbers, 'false final configuration')
                yield name, text, start, budget, c, mirror
                break
            else:
                raise ValueError('incomplete or unknown certificate record')
        else:
            raise ValueError('truncated transcript')


def row(name, c, mirror):
    t, q, p, lo, hi, ones, mask = c.conclusion()[:7]
    return list(map(str, [name, t, STATES[q], p, lo, hi, ones, mask, c.sample(mirror)]))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file', type=argparse.FileType('r'), nargs='?', default=sys.stdin)
    args = parser.parse_args()
    count = 0
    for name, table, start, budget, c, mirror in verify(args.file):
        count += 1
        print(*row(name, c, mirror), table, start, budget, c.m.raw, c.m.macros, c.m.batches, sep='\t')
    require(count, 'no certificates')
