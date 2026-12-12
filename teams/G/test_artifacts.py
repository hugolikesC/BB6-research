"""Cross-check the posted Lean candidates and the closed packet expression."""
from collections import deque
from pathlib import Path
import re
import unittest
from unittest.mock import patch

from aging import warm
from source import B, SEED
from verify import check
import write_chunks
import write_hit
import write_low


def scaled_sum(i, bits):
    """One modular evaluation from the second anchor using no packet data.

    Each update is the reduced form of a whole row. In particular, a large
    row drops and restores its front internally. Those temporary operations
    are never counted as extra permanent takes.
    """
    m = 1 << bits
    s = warm()
    live = 49*s.q % m
    # The warm queue has lost the original values of its seven permanent
    # takes. Recreate those original values by literal emission.
    state = type(s)(1,4,SEED)
    original = 49*sum(SEED)
    for _ in range(1546):
        _, nxt, _, add = state.step()
        original += 49*sum(nxt.Q[-add:])
        state = nxt
    assert state == s
    original %= m
    j, n, x, front = 3072, s.n, s.x, deque(s.Q)
    for _ in range(3420):
        a,b,z = B(n-1),B(n),B(n+2)
        removed = raised = 0
        if x >= b+2:
            inc, new = 1, 2*live+49*(x-1)
            n,x = n+1,x-b-1
        elif 2 <= x <= b:
            k = (b-x)//2+1
            h = 7*(2*b+a+3*x-4)+6
            inc, new = 2*k, pow(2,3*k,m)*(live+h)-h-42*k
            x += 2*k
        elif x == b+1:
            removed = front.popleft()
            inc, new = 1, 2*live + 49*(z-removed)
            x = removed+b+3
        else:
            assert x == 1
            v = front[0]
            front[0] += 1
            raised = 1
            if v < b:
                inc, new = 2, 8*live + 49*(2*b+a-4*v)
                x = 2
            elif b+2 <= v <= z-2:
                inc, new = 2, 8*live + 49*(a-2*v)
                x = 2
            else:
                assert z+1 <= v <= 2*z-2
                inc, new = 4, 64*live + 49*(a-14*b-8*v-22)
                x = 4
        j += inc
        original = (original + new - live + 49*(removed-raised)) % m
        live = new % m
    assert (j+2,n,x) == (i,1199,1)
    assert B(n+2)+1 <= front[0] <= 2*B(n+2)-2
    return (original + 3*live - 49*(B(n)+1)) % m


class ArtifactTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.i,cls.e,cls.n,_ = check(False)

    def test_certified_labels(self):
        path = Path(__file__).with_name('gscore').joinpath('Prefix.lean')
        labels = dict((a,int(b)) for a,b in re.findall(
            r'def (hit\w+) : Nat := (\d+)',path.read_text()))
        self.assertEqual(labels,dict(hitIndex=self.i, hitExponent=self.e-1536, hitLevel=self.n))
        self.assertEqual(self.n,write_hit.level)

    def test_two_anchor_agreement(self):
        d = write_low.residues()
        self.assertEqual(scaled_sum(self.i,3072),d['massLow'])
        self.assertEqual((49*d['inv49']) % (1<<3072),1)
        self.assertEqual((d['scoreLow']%2,d['massLow']%2),(1,0))
        self.assertNotEqual((d['powerLow']+10)%(1<<3071),0)

    def test_repeatable_generation(self):
        paths = set()
        def compare(path, content):
            self.assertEqual(path.read_text(),content,path.name)
            paths.add(path.name)
            return len(content)
        with patch.object(Path,'write_text',compare):
            for module in (write_chunks,write_hit,write_low):
                module.generate()
        self.assertEqual(paths,{'Chunks.lean','Prefix.lean','Exponent.lean',
                                'Replay.lean','LowCheck.lean'})


if __name__ == '__main__':
    unittest.main(verbosity=2)
