#!/usr/bin/env python3
"""Small exact tests for asynchronous.md, separate from the infinite proofs."""
from collections import Counter, deque
from itertools import product
import json

from check import direct, v2
from check_certificates import lift_to_loss
from check_counter import ELL, K, PARAMETERS
from check_packing import floor_log, orbit


def next_mask(edges, mask):
    out = 0
    for i in range(2):
        if mask & (1 << i):
            out |= (edges >> (2*i)) & 3
    return out


def close(empty_edges, mask):
    while True:
        old = mask
        mask |= next_mask(empty_edges, mask)
        if old == mask:
            return mask


def free_graph(eps, zero, one):
    return tuple(tuple(close(eps, next_mask(edges, close(eps, state)))
                       for state in range(4)) for edges in (zero, one))


def shortest_absent(graph):
    queue = deque([(3,())])
    seen = {3}
    while queue:
        mask, word = queue.popleft()
        if mask == 0:
            return word
        for d in (0,1):
            nxt = graph[d][mask]
            if nxt not in seen:
                seen.add(nxt)
                queue.append((nxt, word+(d,)))
    return None


def check_graphs():
    # All two-state graphs with empty moves, reading from all states and
    # ending anywhere. Test the charging inequality on distinct closures.
    graphs = Counter(free_graph(*spec) for spec in product(range(16), repeat=3))
    killed = tests = longest = 0
    for graph, multiplicity in graphs.items():
        w = shortest_absent(graph)
        if w is None:
            continue
        killed += multiplicity
        assert 1 <= len(w) <= 3
        longest = max(longest, len(w))
        for n in range(8):
            for text in product((0,1), repeat=n):
                # A paid edge may consume a digit and jump to any state.
                # A paid gap before that digit cannot be more permissive.
                costs = {3:0}
                for d in text:
                    new = {3:1+min(costs.values())}
                    for state, cost in costs.items():
                        nxt = graph[d][state]
                        if nxt:
                            new[nxt] = min(new.get(nxt,n+1),cost)
                    costs = new
                occ = sum(text[j:j+len(w)] == w for j in range(n))
                assert occ <= len(w)*min(costs.values())
                if n < len(w):
                    assert min(costs.values()) == 0
                if text == w:
                    assert min(costs.values()) == 1
                tests += 1
    assert killed and longest == 3
    return dict(graphs=sum(graphs.values()), distinct_closures=len(graphs),
                empty_subset_reached=killed, longest_shortest_absent=longest,
                charging_tests=tests)


def adversarial_exits():
    tests = 0
    for base in (2,4,6,10,14,18):
        for length in range(1,5):
            scale = base**length
            k = v2(scale)
            for prefix in [0,1,scale//2,scale-1]:
                # Different possible final states can complete with
                # different fixed auxiliary words, hence different credit.
                completions = [(0,0),(1,2),(base*base+1,17),(base+3,5)]
                bound = max(c for tail,c in completions)
                z,m = lift_to_loss(prefix,k,bound,scale >> k)
                length2 = (m+v2(base)-1)//v2(base)
                assert z < base**length2
                for tail,credit in completions:
                    x = prefix + scale*(z + base**length2*tail)
                    bits,_,total,_,_ = direct(x,k+m)
                    assert bits[k:] == b"\x01"*m
                    assert credit + total < 0
                    tests += 1
    return tests


def carries(x, y, base, extra):
    maybe = {0,-1}
    while x or y or extra:
        if x == y == 0:
            extra -= 1
        x,u = divmod(x,base)
        y,v = divmod(y,base)
        new = set()
        for c in maybe:
            q,r = divmod(c+3*u-2*v,base)
            if not r:
                assert -3 <= q <= 3
                new.add(q)
        maybe = new
    return 0 in maybe


def test_preimages():
    trials = chains = 0
    for base in (2,3,4,6,10,17):
        for x,y in product(range(70), range(106)):
            for extra in (0,2):
                assert carries(x,y,base,extra) == (3*x//2 == y)
                trials += 1
        for x in range(100):
            y = x
            for g in range(8):
                assert carries(y,3*y//2,base,0)
                y = 3*y//2
                bits,succ,_,low,_ = direct(x,g+1)
                assert len(bits) == g+1 and succ == y
                assert low >= -g-1
                chains += 1
    return trials, chains


def check_resets():
    totals = Counter()
    for S,N in [(0,112),(83,192),(3007,112)]:
        end = S+N
        xs = orbit(end)
        # g_i is a finite endpoint approximation, with the same error
        # at all i <= end by the telescoping formula.
        def maxidx(t,D):
            return floor_log((D*xs[end]) << (end-t),3**(end-t))
        for word,(M,D) in enumerate(PARAMETERS):
            paid = Counter()
            s = S
            for p in range(max(K,maxidx(S,D)+1), maxidx(S+N//2,D)+1):
                while maxidx(s,D) < p:
                    s += 1
                assert s > S and maxidx(s-1,D) < p and s <= S+N//2
                scale = 1 << p
                realnum, realden = (D*xs[end]) << (end-s), 3**(end-s)*scale
                assert realden <= realnum and 2*realnum < 3*realden
                z = [(D*x+scale//2)//scale for x in xs[s:end+1]]
                nearby = None
                for j in range(end-s-1,-1,-1):
                    y = xs[s+j]
                    assert 1 <= z[j] and (z[j] << j) <= 3**(j+1)
                    digit = 3*z[j] - 2*z[j+1]
                    assert abs(digit) <= 2
                    totals["reset_steps"] += 1
                    u = next((h for h in range(M+1)
                              if ((y >> (p-h-ELL)) & 7) == word), None)
                    if u is not None:
                        nearby = j
                        if (D << j) <= 3**j:
                            assert y >= scale
                            assert y.bit_length()-(p-u-ELL) <= N
                            paid[s+j,p-u] += 1
                    if digit and j+M+1 < end-s:
                        assert nearby is not None and nearby <= j+M+1
                        totals["nonzero_lookahead"] += 1
                totals["arrival_columns"] += 1
            assert max(paid.values(),default=0) <= M+1
            totals["hits_one_per_row_and_column"] += sum(paid.values())
            totals["distinct_leading_occurrences"] += len(paid)
    return dict(totals)


if __name__ == "__main__":
    assert __debug__
    edges, chains = test_preimages()
    print(json.dumps(dict(automata=check_graphs(), variable_credit_exits=adversarial_exits(),
                          carry_checks=edges, composed_steps=chains, reset_clock=check_resets()),
                     indent=2))
