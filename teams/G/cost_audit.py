#!/usr/bin/env python3
"""Cross-check the proof paths used in the time estimate in SIZE.md.

This is a source inventory and a test of the cost identities. It does not
parse Lean proofs or replace the analytic bounds. No Lean process is started.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import re

ROOT = Path(__file__).resolve().parents[2]/'proof295'
FILES = ('Streams295','Bounce295','Last295','Front295','Rows295')
RECURSIVE = {'sARB_sweep_encBlocks', 'sEL1_r1_4_sweep_revL_step',
             'climbTk_pass', 'eatStream_list_aux', 'sARA_sweep_Q',
             'sARA_drain_from_r12', 'hub_drain_list_aux', 'sEL1_10_flush_revL'}
# Call sites across all alternatives. The first column counts normal hub
# repetitions, the second subhub repetitions.
REPETITIONS = {
    'climbTk_pass': (0,2), 'eatStream_base': (1,0), 'eatStream_step': (1,0),
    'hub_drain_list_aux': (1,0), 'hub_drain_list': (1,0),
    'finish_hub_climb': (1,0), 'sEL1_01_to_Z_finish_cons': (1,0),
    'bounce_S_eq_mid': (0,1), 'bounce_S_mid': (0,1),
    'bounce_S_x1_climb_mid': (0,1), 'bounce_S_x1_lt': (0,1),
    'bounce_M1_climb_mid': (0,2), 'bounce_M1_mid': (1,4),
    'bounce_M2_halt_gt': (0,1), 'bounce_M2_mid': (1,1),
}


def decls(filename):
    text = (ROOT/(filename+'.lean')).read_text()
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    text = re.sub(r'--[^\n]*', '', text)
    for term in re.split(r'(?m)^(?:private )?(?:theorem|def|abbrev) ',text)[1:]:
        head = term.split()[0]
        yield head, term[len(head):]


def norm(text):
    return ''.join(text.split())


def inventory(verbose=False):
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    hub = dict(decls('Hub295'))
    assert norm('ReachesIn tm (c*(50*(a+ms.sum)+44*ms.length+93)+50*c*c)') in norm(hub['hub_multi_bounce'])
    assert norm('ReachesIn tm (k*(50*(a+ms.sum)+44*ms.length+39)+50*k*k)') in norm(hub['subhub_multi_bounce'])
    assert norm('ReachesIn tm (50*(A+ms.sum)+44*ms.length+42)') in norm(hub['universal_bounce_core'])
    atoms = dict(decls('Atoms295'))
    for name, body in atoms.items():
        if 'ReachesIn tm' in body:
            n = int(re.search(r'ReachesIn\s+tm\s+(\d+)',body)[1])
            assert n < 1024
    assert 'ReachesIn tm 15' in atoms['sARA_one_Q']
    helpers = {}
    for f in FILES:
        for name, body in decls(f):
            if 'BR ' in body or 'ReachesIn tm' in body:
                helpers[name] = body
    tokens = {k:Counter(re.findall(r'\b[\w]+\b',s)) for k,s in helpers.items()}
    graph = {k:{v:n for v,n in t.items() if v in helpers} for k,t in tokens.items()}
    rec = {k for k,t in graph.items() if k in t}
    assert rec == RECURSIVE, rec
    for k in rec:
        assert graph[k].pop(k) == 1
    rep = {k:(t['hub_multi_bounce'], t['subhub_multi_bounce'])
           for k,t in tokens.items() if t['hub_multi_bounce'] or t['subhub_multi_bounce']}
    assert rep == REPETITIONS, rep
    @lru_cache(None)
    def depth(k):
        return 1+max((depth(v) for v in graph[k]), default=0)
    h = max(map(depth,graph))
    assert h <= len(graph) < 100
    assert max(sum(t.values()) for t in tokens.values()) < 10000
    if verbose:
        print('Higher-level helpers',len(graph),'maximum nonrecursive dependency depth',h)
        print('Recursive helper names', ', '.join(sorted(rec)))
        print('Multi-bounce sites',sum(x+y for x,y in rep.values()))
        print('    containing helper                 hub  subhub')
        for k,(x,y) in rep.items():
            print(f'    {k:32} {x:4} {y:6}')


def hub(c,a,s,j):
    return c*(50*(a+s)+44*j+93)+50*c*c


def identities():
    # At the jth stream item (j previous), P is the sum of previous items.
    for j in range(12):
        for P in ([0] if j == 0 else [j,j+8,10**20]):
            for a in (1,2,3,5,19,10**8):
                u = max(a-2,0)
                eat = hub(u,P,P+2,j+1)
                main = 50*((P+a)**2-P**2)
                assert abs(eat-main) <= 1024*(j+1)*(P+a+1)
                for H in (0,1,19,10**7):
                    drain = hub(a,2*H+P,P,j+1)
                    main = 50*((H+P+a)**2-(H+P)**2)
                    assert drain-main == (44*(j+1)+93)*a
    for d,coeffs in [(1,[1]),(3,[1,2]),(7,[1,2,4])]:
        assert 3*sum(k*k for k in coeffs) == (d+1)**2-1
    assert 50+3*(50+200+800) == 3200


if __name__=='__main__':
    inventory(True)
    identities()
    print('PASS: path inventory, leading-term identities and finite tests.')
