"""Replay a fixed set of large finite prefixes from the table file and fresh source builds."""
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import defaultdict
from hashlib import sha256
import argparse, subprocess, importlib.util, csv

if not __debug__: raise SystemExit("Run without python -O")
here = Path(__file__).resolve().parent
root = here.parent.parent
src = root / 'teams' / 'I'
spec = importlib.util.spec_from_file_location('strip_verifier',src/'verify.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
inputs = (root / 'sources/515.txt').read_text().splitlines()
assert len(set(inputs)) == len(inputs) == 515
target = 1 << 60

def transform(work, width, lines, budget):
    request = ''.join(f'{i} {inputs[i-1]} A {budget}\n' for i in lines)
    p = subprocess.run([str(work/'strips'), str(width), '2500000', 'sample', '2', 'audit'],
                       input=request, capture_output=True, text=True, check=True)
    rows = [r.split('\t') for r in p.stdout.splitlines()]
    assert len(rows) == len(lines) and all(r[1] != 'LIMIT' for r in rows)
    return p.stderr, rows

def replay(proof, widths, rows=None):
    result = []
    seen = set()
    for j,(id_,table,start,budget,c,mirror) in enumerate(checker.verify(proof.splitlines())):
        i = int(id_)
        assert 1 <= i <= len(inputs) and i not in seen and widths[i] == c.m.width
        assert (table, start, budget, mirror) == (inputs[i-1], 'A', target, 0)
        seen.add(i)
        assert c.q != 6 and c.time == target
        row = checker.row(id_, c, 0)
        if rows is not None: assert rows[j][:9] == row
        state = ' '.join(map(str, c.conclusion()))
        result.append([i,widths[i],*row[1:8],c.m.batches,sha256(state.encode('ascii')).hexdigest()])
    assert seen == set(widths)
    return sorted(result)

def capture(work, widths):
    pieces = []
    data = defaultdict(list)
    for i,w in sorted(widths.items()): data[w].append(i)
    for w, lines in sorted(data.items()):
        proof, rows = transform(work, w, lines, target)
        replay(proof,dict.fromkeys(lines,w),rows)
        pieces.append(proof)
        print(f'Width {w} confirmed on {len(lines)} distinct rows.',flush=True)
    return ''.join(pieces)

def reject_corruption(proof):
    start = proof.index('strips1 431 ')
    end = proof.find('\nstrips1 ',start)
    records = proof[start:end if end>0 else len(proof)].splitlines()
    assert records[-1].startswith('end ') and records[1].startswith('batch ')
    # Incorrect clock, run length, head, population and terminal state.
    for index,pos in [(1,1),(1,3),(-1,-2),(-1,3),(-1,6),(-1,2)]:
        mutant = list(records)
        line = mutant[index].split()
        line[pos] = str(int(line[pos])+1)
        mutant[index] = ' '.join(line)
        try: list(checker.verify(mutant))
        except ValueError: continue
        raise AssertionError((index,pos))
    print('Line 431 rejected six corrupt transcripts.')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--capture',action='store_true',help='replace local test fixtures after regenerating and checking')
    parser.add_argument('--rebuild',action='store_true',help='compile from source and compare recomputed results')
    args = parser.parse_args()
    widths = {}
    for r in (here/'widths.tsv').read_text().splitlines():
        i,w = map(int,r.split())
        assert i not in widths and 1 <= i <= len(inputs) and 1 <= w <= 16
        widths[i]=w
    assert len(widths)>=87
    proofpath = here/'prefixes.cert'
    if args.capture or args.rebuild:
        with TemporaryDirectory() as temp:
            work = Path(temp)
            subprocess.run([str(root/'build-cxx'),str(src/'strips.cpp'),'-o',str(work/'strips')],check=True)
            generated = capture(work,widths)
        if args.capture:
            proofpath.write_text(generated)
    proof = proofpath.read_text()
    summary = replay(proof,widths)
    if args.rebuild: assert replay(generated,widths)==summary
    reject_corruption(proof)
    header = 'line width steps state head min max ones visited_mask batches compressed_sha256'.split()
    output = '\t'.join(header)+'\n'+''.join('\t'.join(map(str,r))+'\n' for r in summary)
    if args.capture: (here/'checked.tsv').write_text(output)
    assert output == (here/'checked.tsv').read_text()
    print('Verified',len(widths),'distinct blank starts at',target,'transitions each.')
    print('Sum of individual clocks',target*len(widths))
    print('All endpoint fields and compressed final tape runs matched.')
    print('No inference beyond the checked prefix.')

if __name__=='__main__': main()

