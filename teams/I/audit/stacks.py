"""Check selected path1 proofs via two-stack prefix cancellation.

This program has no dependency on check_path.py or returns_check.py.
Its input is the snapshot plus the recipes and endpoint claims in returns.tsv.
"""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
from typing import NamedTuple

BASE = Path(__file__).resolve().parent.parent
CLOCK = 1 << 60
NAMES = 'ABCDEFZ'


def need(test, issue):
    if not test:
        raise ValueError(issue)


class Node(NamedTuple):
    start: int
    final: int
    ticks: int
    mask: int
    leftward: bool
    take_left: bytes
    take_right: bytes
    put_left: bytes
    put_right: bytes


def leaves(table):
    rows = table.split('_')
    need(1 <= len(rows) <= 6, 'state count')
    nodes = [None]*13
    for q, row in enumerate(rows):
        need(len(row) == 6, 'row size')
        for bit in range(2):
            slot = 2*q+bit
            step = row[3*bit:3*bit+3]
            w, direction, target = '1RZ' if step == '---' else step
            need(w in '01' and direction in 'LR' and target in NAMES[:len(rows)]+'Z', 'bad rule')
            left = direction == 'L'
            out = w.encode('ascii')
            nodes[1+slot] = Node(q, NAMES.index(target), 1, 1 << slot, left,
                                 b'', bytes([48+bit]), b'' if left else out, out if left else b'')
    return nodes


def cancel(take_a, put_a, take_b, put_b):
    """Compose prefix rewrites on one nearest-first stack."""
    if put_a.startswith(take_b):
        return take_a, put_b+put_a[len(take_b):]
    need(take_b.startswith(put_a), 'conflicting cell at a join')
    return take_a+take_b[len(put_a):], put_b


def join(a, b):
    need(a is not None and b is not None and a.final == b.start, 'state mismatch')
    ticks = a.ticks+b.ticks
    need(ticks <= CLOCK, 'clock overflow')
    left, right = b.take_left, b.take_right
    if a.leftward:
        # Move the head bit from B's canonical right input to the left.
        left, right = right[:1]+left, right[1:]
    x, u = cancel(a.take_left, a.put_left, left, b.put_left)
    y, v = cancel(a.take_right, a.put_right, right, b.put_right)
    need(y and len(x)+len(y) == len(u)+len(v), 'invalid tape geometry')
    return Node(a.start, b.final, ticks, a.mask | b.mask, b.leftward, x, y, u, v)


def endpoint(node):
    need(node.start == 0 and node.ticks == CLOCK and node.final != 6, 'wrong execution')
    need(b'1' not in node.take_left and b'1' not in node.take_right, 'requires nonblank input')
    lo, hi = -len(node.take_left), len(node.take_right)-1
    head = lo+len(node.put_left)-int(node.leftward)
    bits = node.put_left[::-1]+node.put_right
    if head < lo:
        lo -= 1
        bits = b'0'+bits
    if head > hi:
        hi += 1
        bits += b'0'
    need(lo <= head <= hi and len(bits) == hi-lo+1, 'invalid landing')
    return (node.ticks, node.final, head, lo, hi, bits.count(b'1'), node.mask), bits


def check(program, entry, table):
    idx = entry['line']
    cmd = [program, entry['history'], entry['work_cap'], 'sample', entry['learn'],
           entry['rank'], entry['arity'], entry['restart'], 'audit']
    p = subprocess.run(cmd, input=f'{idx} {table} A {CLOCK}\n'.encode('ascii'),
                       capture_output=True, check=True)
    need(len(p.stderr) == int(entry['proof_bytes']) and
         sha256(p.stderr).hexdigest() == entry['proof_sha256'], 'certificate identity')
    text = p.stderr.decode('ascii').splitlines()
    need(text[0].split() == ['path1', idx, table, 'A', str(CLOCK), '0'], 'certificate header')
    nodes, cost = leaves(table), 0
    for pair in text[1:-1]:
        i, j = map(int, pair.split())
        need(0 < i < len(nodes) and 0 < j < len(nodes) and len(nodes) < 250000, 'bad operand')
        path = join(nodes[i], nodes[j])
        cost += 512 + 2*(len(path.take_left)+len(path.take_right))
        need(cost <= 64000000, 'verification storage cap')
        nodes.append(path)
    op, root, *claim = text[-1].split()
    root = int(root)
    need(op == 'end' and 0 < root < len(nodes) and nodes[root] is not None, 'bad root')
    answer, bits = endpoint(nodes[root])
    need(tuple(map(int, claim)) == answer, 'certificate endpoint')
    want = (int(entry['steps']), NAMES.index(entry['state']), int(entry['head']),
            int(entry['minimum']), int(entry['maximum']), int(entry['ones']), int(entry['visited_mask']))
    need(want == answer and int(entry['tape_hex'], 16) == int(bits[::-1], 2), 'ledger endpoint')
    need(len(nodes)-13 == int(entry['joins']), 'join count')
    return len(nodes)-13, len(bits)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('returns', type=Path)
    ap.add_argument('--lines', type=int, nargs='+', default=[223, 395, 478])
    ap.add_argument('--all', action='store_true')
    args = ap.parse_args()
    snapshot = (BASE.parents[1]/'sources/515.txt').read_bytes()
    need(sha256(snapshot).hexdigest() == '7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca',
         'snapshot identity')
    source = snapshot.decode('ascii').splitlines()
    checks, total, cells = set(), 0, 0
    with (BASE/'returns.tsv').open() as f:
        for entry in csv.DictReader(f, delimiter='\t'):
            i = int(entry['line'])
            if not args.all and i not in args.lines:
                continue
            need(1 <= i <= len(source) and i not in checks and source[i-1] == entry['table'], 'snapshot row')
            joins, size = check(args.returns.resolve(), entry, source[i-1])
            total += joins
            cells += size
            checks.add(i)
    need(checks and (args.all or checks == set(args.lines)), 'missing records')
    print('Two-stack replay verified', len(checks), 'tables through', CLOCK,
          'steps each, with', total, 'joins and', cells, 'visited cells at endpoints')
