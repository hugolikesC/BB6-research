"""Independent verifier for path1 straight-line programs of raw instructions."""
from argparse import ArgumentParser, FileType
from sys import stdin
from typing import NamedTuple

STATES = 'ABCDEFZ'


def require(ok, why):
    if not ok:
        raise ValueError(why)


class Path(NamedTuple):
    start: int
    final: int
    ticks: int
    dx: int
    left: int
    right: int
    pre: int
    post: int
    mask: int


def actions(table):
    rows = table.split('_')
    require(1 <= len(rows) <= 6, 'invalid number of states')
    result = [None]*13
    for q, row in enumerate(rows):
        require(len(row) == 6, 'invalid state row')
        for b in range(2):
            index = q*2+b
            a = row[3*b:3*b+3]
            bit, direction, state = '1RZ' if a == '---' else a
            require(bit in '01' and direction in 'LR' and state in STATES[:len(rows)]+'Z',
                    'invalid action')
            result[index+1] = Path(q, STATES.index(state), 1, 1 if direction == 'R' else -1,
                                   0, 0, b, int(bit), 1 << index)
    return result


def compose(a, b, budget, max_cells):
    """The domain is the set of cells read, excluding a fresh landing."""
    require(a is not None and b is not None and a.final == b.start, 'incompatible states')
    ticks = a.ticks + b.ticks
    require(ticks <= budget, 'clock overrun')
    left = min(a.left, a.dx+b.left)
    right = max(a.right, a.dx+b.right)
    require(right-left < max_cells, 'read interval too long')
    i, j = a.left-left, a.dx+b.left-left
    amask = ((1 << (a.right-a.left+1))-1) << i
    bmask = ((1 << (b.right-b.left+1))-1) << j
    require((amask | bmask) == (1 << (right-left+1))-1, 'gap in read interval')
    written = a.post << i
    needed = b.pre << j
    require((written ^ needed) & amask & bmask == 0, 'incompatible intermediate bits')
    before = (a.pre << i) | (needed & ~amask)
    after = (b.post << j) | (written & ~bmask)
    return Path(a.start, b.final, ticks, a.dx+b.dx, left, right, before, after, a.mask | b.mask)


def observation(path):
    return (path.ticks, path.final, path.dx, min(path.left, path.dx), max(path.right, path.dx),
            bin(path.post).count('1'), path.mask)


def row(name, path, mirror=0, full=False):
    t, q, p, lo, hi, ones, mask = observation(path)

    def bits(start, end):
        left, right = max(start, lo), min(end, hi)
        length = right-left+1
        shift = left-path.left
        x = path.post >> shift if shift >= 0 else path.post << -shift
        return format(x & ((1 << length)-1), f'0{length}b')[::-1]

    tape = bits(lo, hi) if full or hi-lo < 192 else '..'.join((
        bits(lo, lo+47), bits(p-48+mirror, p+47+mirror), bits(hi-47, hi)))
    return list(map(str, (name, t, STATES[q], p, lo, hi, ones, mask, tape)))


def verify(lines, max_cells=(1 << 22), max_nodes=249999, storage=64000000):
    """Yield ID, table, original start, budget, verified macro, mirror bit and DAG size."""
    src = iter(lines)
    for header in src:
        tag, name, table, start, budget, mirror = header.split()
        budget, mirror = int(budget), int(mirror)
        dag = actions(table)
        require(tag == 'path1' and 0 <= budget <= 1 << 60 and mirror in (0, 1), 'invalid header')
        require(len(start) == 1 and start in STATES[:len(table.split('_'))], 'invalid seed')
        cost = 0
        q = STATES.index(start)
        for line in src:
            parts = line.split()
            if len(parts) == 2:
                i, j = map(int, parts)
                require(0 < i < len(dag) and 0 < j < len(dag) and len(dag) <= max_nodes,
                        'invalid or too many operands')
                path = compose(dag[i], dag[j], budget, max_cells)
                # A conservative charge for the tuple, small integer fields
                # and the two potentially large tape integers. Do not accept
                # an arbitrarily long list of near-cap-width summaries.
                cost += 416 + (path.right - path.left + 1)//3
                require(cost <= storage, 'verifier storage limit')
                dag.append(path)
            elif len(parts) == 9 and parts[0] == 'end':
                root = int(parts[1])
                require(0 <= root < len(dag), 'bad proof root')
                if root:
                    path = dag[root]
                    require(path is not None and path.start == q and path.pre == 0, 'wrong input')
                    require(path.ticks <= budget and (path.final == 6 or path.ticks == budget),
                            'incomplete or late stop')
                else:
                    require(budget == 0, 'empty proof at positive time')
                    path = Path(q, q, 0, 0, 0, 0, 0, 0, 0)
                require(observation(path) == tuple(map(int, parts[2:])), 'wrong conclusion')
                yield name, table, start, budget, path, mirror, len(dag)-13
                break
            else:
                raise ValueError('invalid or incomplete record')
        else:
            raise ValueError('missing end record')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('file', nargs='?', type=FileType('r'), default=stdin)
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    count = 0
    for name, table, start, budget, path, mirror, size in verify(args.file):
        print(*row(name, path, mirror, args.full), table, start, budget, size, sep='\t')
        count += 1
    require(count, 'no certificates')
