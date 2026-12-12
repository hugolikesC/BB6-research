"""Short independent endpoint and path-composition tests for path1."""
import argparse
from itertools import product
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit('Run with assertions enabled')

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check_path as verifier  # noqa: E402
from edges import TABLES, expected  # noqa: E402


def parse(table):
    values = [row[i:i+3] for row in table.split('_') for i in (0, 3)]
    return [(int(w), 1 if d == 'R' else -1, 'ABCDEFZ'.index(q))
            for w, d, q in (s.replace('---', '1RZ') for s in values)]


def execute(rules, slots):
    """Read the named raw instructions on arbitrary tape with sparse cells."""
    assert slots
    start = q = slots[0]//2
    before, after = {}, {}
    p = mask = 0
    for slot in slots:
        x, bit = divmod(slot, 2)
        if q != x or after.get(p, bit) != bit:
            return None
        before.setdefault(p, bit)
        after[p], move, q = rules[slot]
        mask |= 1 << slot
        p += move
    lo, hi = min(before), max(before)

    def pack(tape):
        return int(''.join(str(tape[i]) for i in range(hi, lo-1, -1)), 2)
    return start, q, len(slots), p, lo, hi, pack(before), pack(after), mask


def composition():
    accepted = rejected = 0
    for table in ('1RA1LA', '1LB0RA_1RA1RZ', '1RB1RB_1LA1LA', TABLES[394], TABLES[143]):
        rules = parse(table)
        parts = []
        for length in range(1, 4):
            for slots in product(range(len(rules)), repeat=length):
                out = execute(rules, slots)
                if out is not None:
                    parts.append((slots, verifier.Path(*out)))
        for (x, a), (y, b) in product(parts, repeat=2):
            true = execute(rules, x+y)
            try:
                got = verifier.compose(a, b, 6, 6)
            except ValueError:
                assert true is None, (table, x, y)
                rejected += 1
            else:
                assert got == true, (table, x, y)
                accepted += 1
    print('Sparse join checks', accepted, 'accepted and', rejected, 'rejected')


def flatten(records):
    """Expand each short node and rederive its summary from the slot list."""
    nodes = steps = 0
    for line in records:
        op, *rest = line.split()
        if op == 'path1':
            table = rest[1]
            rules = parse(table)
            tape = [b'']+[bytes([i]) for i in range(12)]
            dag = verifier.actions(table)
            for i in range(len(rules)):
                assert dag[1+i] == execute(rules, tape[1+i])
        elif op == 'end':
            root, count = map(int, rest[:2])
            assert len(tape[root]) == count
        else:
            i, j = int(op), int(rest[0])
            assert len(tape[i])+len(tape[j]) <= 16384
            seq = tape[i]+tape[j]
            summary = verifier.compose(dag[i], dag[j], 16384, 16384)
            assert summary == execute(rules, seq)
            nodes += 1
            steps += len(seq)
            tape.append(seq)
            dag.append(summary)
    return nodes, steps


def run(binary, queries, options, mode='full'):
    length, probe, rank, arity, timeout = options
    cmd = [binary, length, 500000, mode, probe, rank, arity, timeout, 'audit']
    lines = ''.join(f'{i} {t} {q} {n}\n' for i, (t, q, n) in enumerate(queries))
    p = subprocess.run(list(map(str, cmd)), input=lines, text=True, capture_output=True, check=True)
    out = [s.split('\t') for s in p.stdout.splitlines()]
    proof = p.stderr.splitlines()
    checked = list(verifier.verify(proof))
    assert len(checked) == len(out) == len(queries)
    for i, ((t, q, n), row, got) in enumerate(zip(queries, out, checked)):
        name, table, start, budget, path, mirror, _ = got
        assert (name, table, start, budget, mirror) == (str(i), t, q.upper(), n, int(q.islower()))
        assert row[:9] == verifier.row(name, path, mirror, full=mode == 'full')
        assert int(row[10])+int(row[11]) == int(row[1])
        if mode == 'full':
            assert row[1:9] == expected(t, q, n)
    return proof, out


def simulator(binary):
    starts = [('1RZ---', 'A', 0), ('1RZ---', 'A', 10), ('0LZ1RZ', 'A', 1),
              ('1RB1RB_1RB1RB', 'A', 257), ('1LB1LB_1LB1LB', 'A', 257)]
    starts.extend((TABLES[i-1], q, 1025) for i in (2, 94, 136, 144, 395, 446) for q in 'Af')
    nodes = steps = resets = cached = 0
    configs = [(1, 1, 0, 2, 2), (16, 16, 1, 8, 0), (2, 32, 2, 3, 8), (12, 64, 3, 5, 32)]
    for cfg in configs:
        proof, results = run(binary, starts, cfg)
        x, y = flatten(proof)
        nodes += x
        steps += y
        resets += sum(int(row[18]) for row in results)
        cached += sum(int(row[11]) for row in results)
    assert resets and cached
    print('Matched', len(starts)*len(configs), 'full tapes with', resets, 'restarts and', cached,
          'reused steps. Expanded', nodes, 'nodes covering', steps, 'raw actions.')
    baseline = (12, 8192, 0, 2, 2048)
    _, wide = run(binary, [('1RA1RA', 'a', 65537), ('1LA1LA', 'A', 65537)], baseline, 'sample')
    for sign, x in zip((1, -1), wide):
        assert int(x[3]) == sign*65537 and int(x[6]) == 65537
    for arity in (2, 3, 8):
        run(binary, [('1RB1RB_1LA1LA', 'A', 1 << 60), ('1LB1LB_1RA1RA', 'A', 1 << 60)],
            (16, 32, 0, arity, 2048))
    print('Matched both 65537-cell writers and both 2^60 oscillators at arities 2, 3, 8')


def malformed():
    good = ['path1 p 1RB1RB_1LA1LA A 4 0', '1 3', '2 4', '13 14', 'end 15 4 0 0 0 1 2 15']
    assert len(list(verifier.verify(good))) == 1
    bad = [good[:-1], good[:1]+['limit'],
           ['path1 p 1RA1RA A 1 0', 'end 2 1 0 1 0 1 1 2'],
           ['path1 p 1RZ--- A 2 0', '1 1', 'end 13 2 6 2 0 2 2 1'],
           ['path1 p 1RA1RA A 1 0', 'end 0 0 0 0 0 0 0 0']]
    for i, value in ((0, 'path1 p 1RB1RB_1LA1LA B 4 0'), (1, '-1 3'), (1, '0 3'),
                     (1, '13 3'), (1, '1 11'), (1, '1 1'), (2, '1 3'), (3, '13 13'),
                     (3, '14 13'), (3, '14 14'), (4, 'end 16 4 0 0 0 1 2 15')):
        bad.append(good[:i]+[value]+good[i+1:])
    for k in range(2, 9):
        fields = good[-1].split()
        fields[k] = str(1+int(fields[k]))
        bad.append(good[:-1]+[' '.join(fields)])
    cases = [(record, {}) for record in bad]
    cases += [(good, {key: limit}) for key, limit in [('max_cells', 1), ('max_nodes', 14), ('storage', 1024)]]
    for record, kw in cases:
        try:
            list(verifier.verify(record, **kw))
        except ValueError:
            continue
        raise AssertionError((record, kw))
    print('Rejected', len(bad), 'invalid proofs and 3 over-limit proofs')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('returns', type=Path)
    args = parser.parse_args()
    composition()
    malformed()
    simulator(args.returns.resolve())
