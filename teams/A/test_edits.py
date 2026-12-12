#!/usr/bin/env python3
"""Independent controls for relabelled and edited backward copies."""
from itertools import product

if not __debug__:
    raise SystemExit('Run without -O')


def align(u, v, flip, gap=None):
    """Minimum cost with an optimal list of free matches (source, target)."""
    n = len(u)
    assert len(v) == n
    table = [[(i+j, ()) for j in range(n+1)] for i in range(n+1)]
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            cost, matches = table[i][j]
            options = [(cost+1, matches)]
            for x,y in ((i,j+1),(i+1,j)):
                c, pairs = table[x][y]
                options.append((c+1, pairs))
            if (a ^ flip) == b and (gap is None or gap+j > i):
                options.append((cost, matches+((i,j),)))
            table[i+1][j+1] = min(options)
    return table[-1][-1]


def check(w, k, budget, data):
    n = len(w)
    radius = budget//2
    hit = {}
    for j in range(n-k+1):
        for i in range(j-radius):
            for flip in (0,1):
                cost, matches = data[i,j,flip]
                if cost <= budget:
                    assert len(matches) >= k-budget
                    assert all(abs(a-b) <= radius and i+a < j+b for a,b in matches)
                    hit[j] = i, flip, {b:a for a,b in matches}
                    break
            if j in hit:
                break

    union = {pos for j in hit for pos in range(j,j+k)}
    keep = []
    for j in hit:
        while len(keep) >= 2 and keep[-2]+k >= j:
            keep.pop()
        keep.append(j)
    assert len(keep)*k <= 2*n
    assert {pos for j in keep for pos in range(j,j+k)} == union
    out = []
    cost = copies = flips = 0
    for j in keep:
        i, flip, free = hit[j]
        while len(out) < j:
            out.append(w[len(out)])
            cost += 1
        last = None
        while len(out) < j+k:
            b = len(out)-j
            if b in free:
                distance = j+b-i-free[b]
                assert 0 < distance <= len(out)
                if distance != last:
                    copies += 1
                    flips += flip
                out.append(out[-distance] ^ flip)
                last = distance
            else:
                out.append(w[len(out)])
                cost += 1
                last = None
    cost += n-len(out)
    out.extend(w[len(out):])
    assert tuple(out) == w and copies <= (budget+1)*len(keep)
    assert n-len(union) <= cost <= n-len(union)+budget*len(keep)
    if hit:
        assert cost <= n-k+1-len(hit)+budget*len(keep)
    clean = [j for j in range(n-k+1) if j not in hit]
    chosen = []
    for j in clean:
        if not chosen or j-chosen[-1] > radius:
            chosen.append(j)
    assert (1+radius)*len(chosen) >= len(clean)
    for j in chosen:
        for i in chosen:
            if i < j:
                assert j-i > radius and min(data[i,j,f][0] for f in (0,1)) > budget
    return int(bool(hit)), len(hit), len(keep), copies, flips


def edits():
    counts = [0]*5
    checks = 0
    for n in range(1,9):
        for w in product((0,1),repeat=n):
            for k in range(1,n+1):
                data = {(i,j,f):align(w[i:i+k],w[j:j+k],f)
                        for j in range(n-k+1) for i in range(j) for f in (0,1)}
                for h in range(5):
                    counts = [a+b for a,b in zip(counts,check(w,k,h,data))]
                    checks += 1
    assert checks == 17930 and counts == [11424,38408,31600,27068,6256]
    print('Words, lengths and budgets, cases with a match, marks, cover, copies, flips:',
          checks, *counts)
    w = (0,0,1,0,0,1,1)
    ordinary, backward = [[align(w[:6],w[1:],f,gap)[0] for f in (0,1)]
                          for gap in (None,1)]
    assert ordinary == [2,3] and backward == [3,3]
    print('Edit cost with and without the strict earlier-position rule:',
          min(backward), min(ordinary))


def weight(w, p, q):
    """p^len(w) times the rational weight."""
    z, b = 0, 1
    for letter in w:
        z, b = p*z+b*letter, b*q
    return z


def relabel():
    checks = 0
    for alphabet,p,q in [((-1,0),3,2),((-2,0,1),5,3),((-2,0,1),7,6)]:
        for images in product(alphabet,repeat=len(alphabet)):
            f = dict(zip(alphabet,images))
            maps, seen, g = [], {}, images
            while g not in seen:
                seen[g] = len(maps)
                maps.append(g)
                g = tuple(f[x] for x in g)
            pre, period = seen[g], len(maps)-seen[g]
            for d in range(1,4):
                for u in product(alphabet,repeat=d):
                    # Relabelled copy at distance d, overlapping several cycles.
                    length = (pre+4*period)*d+1
                    out = list(u)
                    for j in range(length):
                        out.append(f[out[-d]])
                    parts = [tuple(dict(zip(alphabet,s))[x] for x in u) for s in maps]
                    periodic = parts[:pre]+parts[pre:]*5
                    assert out[d:] == [x for v in periodic for x in v][:length]
                    v = parts[0]
                    ones = (p**d-q**d)//(p-q)
                    assert weight(v,p,q) == images[0]*ones+sum(
                        (f[x]-images[0])*weight([int(c==x) for c in u],p,q)
                        for x in alphabet[1:])
                    checks += 1
    print('Relabelled overlapping powers and scaled weights:', checks)


if __name__ == '__main__':
    edits()
    relabel()
