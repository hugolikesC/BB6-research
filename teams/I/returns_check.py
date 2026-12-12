"""Produce and independently verify full prefixes with raw instruction DAGs."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
from check_path import verify, require, row

HERE = Path(__file__).resolve().parent
SNAPSHOT = HERE.parents[1] / 'sources' / '515.txt'
HORIZON = 1 << 60
HEADER = ('line table history work_cap learn rank arity restart steps state head minimum maximum '
          'ones visited_mask tape_hex work raw cache_hits stored_records joins proof_bytes proof_sha256').split()


def examine(binary, index, table, recipe, save=None):
    history, cap, learn, rank, arity, timeout = recipe
    cmd = [binary, history, cap, 'sample', learn, rank, arity, timeout, 'audit']
    query = f'{index} {table} A {HORIZON}\n'
    result = run(list(map(str, cmd)), input=query.encode('ascii'), capture_output=True, check=True)
    data = result.stdout.decode('ascii').splitlines()
    require(len(data) == 1, 'wrong number of answers')
    fields = data[0].split('\t')
    require(fields[1] != 'LIMIT', 'incomplete search')
    transcript = result.stderr.decode('ascii')
    checked = list(verify(transcript.splitlines()))
    require(len(checked) == 1, 'wrong number of certificates')
    name, source, start, budget, path, mirror, joins = checked[0]
    require((name, source, start, budget, mirror) == (str(index), table, 'A', HORIZON, 0),
            'wrong certificate header')
    require(fields[:9] == row(name, path), 'raw proof does not match reported endpoint')
    require(path.ticks == HORIZON and path.final != 6, 'unexpected early stop or terminal state')
    require(path.ticks == int(fields[10])+int(fields[11]), 'bad accounting')
    tape = path.post << (path.left-int(fields[4]))
    if save:
        (save / f'{index}.path').write_bytes(result.stderr)
    return [index, table, *recipe, *fields[1:8], format(tape, 'x'),
            fields[9], fields[10], fields[14], fields[20], joins,
            len(result.stderr), sha256(result.stderr).hexdigest()]


def check(binary, recipes, save=None):
    text = SNAPSHOT.read_bytes()
    require(sha256(text).hexdigest() == '7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca',
            'unexpected snapshot')
    tables = text.decode('ascii').splitlines()
    results = [HEADER]
    for index, recipe in sorted(recipes.items()):
        require(1 <= index <= len(tables) and len(recipe) == 6, 'invalid recipe')
        results.append(examine(binary, index, tables[index-1], recipe, save))
    return ''.join('\t'.join(map(str, data))+'\n' for data in results)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary', nargs='?', type=Path, default=HERE/'.work'/'returns')
    parser.add_argument('--save', type=Path, help='optional directory for the generated instruction DAGs')
    parser.add_argument('--only', type=int, nargs='+')
    args = parser.parse_args()
    if args.save:
        args.save.mkdir(parents=True, exist_ok=True)
    lines = (HERE/'returns.tsv').read_text().splitlines()
    require(lines and lines[0].split() == HEADER, 'bad result file')
    recipes = {}
    selected = [lines[0]]
    for line in lines[1:]:
        fields = line.split('\t')
        i = int(fields[0])
        if args.only and i not in args.only:
            continue
        require(i not in recipes, 'duplicate machine')
        recipes[i] = tuple(map(int, fields[2:8]))
        selected.append(line)
    require(recipes and (not args.only or set(args.only) == set(recipes)), 'missing machines')
    actual = check(args.binary.resolve(), recipes, args.save)
    require(actual == '\n'.join(selected)+'\n', 'results differ')
    print('Verified complete blank starts', len(recipes), 'each through', HORIZON)
    print('Ordered raw joins', sum(int(line.split('\t')[-3]) for line in selected[1:]))
    print('All endpoint fields, proof hashes and complete tape integers match.')
