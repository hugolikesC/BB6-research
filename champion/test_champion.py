"""Differential and cross-formula tests. Run with python3 -m unittest -v."""
import unittest

from closed import closed_decimal
from direct import HEADER, SHORT, S, Tape, drain, inner
from moments import moments_decimal
from residues import solve


class ChampionTests(unittest.TestCase):
    def test_start(self):
        # Alternate start states are displayed after applying their state renaming.
        for q, ticks, origin, header in (
            ("A",27965,-10,HEADER), ("B",27959,-10,HEADER),
            ("D",27895,-8,SHORT), ("F",27895,-8,SHORT), ("E",27896,-9,SHORT)):
            with self.subTest(q=q):
                t = Tape(q, 0, set())
                t.run(ticks)
                self.assertEqual(t, S(3,7,20,63,origin,header).tape())

    def test_drains(self):
        for w in range(6):
            for n in range(1<<w):
                for b in range(4):
                    for prefix in ("", "00101", "1110100"):
                        t = inner(prefix,w,n,b,-41)
                        t.run(drain(n,b))
                        self.assertEqual(t, inner(prefix,w,0,b+n,-41))

    def test_full_macros(self):
        count = 0
        for prefix in (HEADER,SHORT):
            for w in range(5):
                for n in range(1<<w):
                    for b in range(5):
                        for h in range(10):
                            s = S(w,n,h,b,-20,prefix)
                            if not n and h%3 == 2:
                                with self.assertRaises(ValueError):
                                    s.advance()
                                continue
                            t = s.tape()
                            dt,result = s.advance()
                            t.run(dt)
                            self.assertEqual(t, result.tape() if isinstance(result,S) else result)
                            if t.q == "Z":
                                self.assertEqual(len(t.cells), w+h//3+3*b+(16 if prefix==HEADER else 13))
                                with self.assertRaises(ValueError):
                                    t.run(1)
                            count += 1
        self.assertEqual(count,2950)

    def test_bad_time(self):
        for s in (S(0,0,0,0), S(5,16,7,4), S(2,0,10,1)):
            dt,y = s.advance()
            x = s.tape()
            x.run(dt-1)
            self.assertNotEqual(x, y.tape() if isinstance(y,S) else y)

    def test_suffixes(self):
        for k in [*range(1,21),32,63,64,85,100,128]:
            with self.subTest(k=k):
                r = solve(k)
                self.assertEqual((r.time,r.score), moments_decimal(k))
                self.assertEqual((r.time,r.score), closed_decimal(k))
        self.assertEqual((solve(20).time,solve(20).score),
                         (30729390191074641105,18545775832646112690))


if __name__ == "__main__":
    unittest.main()
