"""Infer an odometer on each side of an A return by bounded word experiments."""
from itertools import product
import json

CODE = '1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD'


class Search:
    def __init__(self, code=CODE, inward='A'):
        self.inward = inward
        self.rules = {(chr(65+i), b): row[3*int(b):3*int(b)+3].replace('---','1RZ')
                      for i, row in enumerate(code.split('_')) for b in '01'}

    def travel(self, x, p, q='A', stop=None):
        """Reject when a trial would inspect an exterior cell or a stop."""
        bits = list(x)
        lo = p
        for n in range(129):
            if q == 'Z':
                break
            if n == stop or not (0 <= p < len(x)):
                if stop is None or n == stop:
                    return ''.join(bits), p, q, n, lo
                break
            lo = min(lo, p)
            a = self.rules[q, bits[p]]
            bits[p] = a[0]
            p += 1 if a[1] == 'R' else -1
            q = a[2]

    def exit_to(self, x, p, q='A', right=True, out='A'):
        a = self.travel(x, p, q)
        if a and a[1:3] == (len(x) if right else -1, out):
            return a[0], a[3]

    def through(self, x):
        a = self.exit_to(x, 0)
        if a:
            b = self.exit_to(a[0], len(x)-1, self.inward, False, self.inward)
            if b:
                return b[0], a[1], b[1]

    def right_words(self, limit=13):
        """Search a prefix code of right digits and transparent separators."""
        result = []
        def visit(x):
            a = self.through(x)
            if a:
                y, f, r = a
                if y == x:
                    result.append([x, f, r])
                    return
                z = self.exit_to(y, 0, 'A', False, self.inward)
                if z and z[0] == x:
                    result.append([y, x, z[1], f, r])
                    return
            if len(x)<limit and not self.exit_to(x, 0, 'A', False, self.inward):
                visit(x+'0')
                visit(x+'1')
        visit('0')
        visit('1')
        return sorted(result, key=lambda r:(len(r[0]),r[0]))

    def split(self, z, o, g):
        """Prove the left substitution by finding a short buffer and two sweeps."""
        d = len(z)
        a = self.travel(g, len(g)-1, self.inward)
        if not a or a[1]!=-1:
            return
        rest, _, back, drain, _ = a
        for u in range(len(g)+1):
            prefix, w = rest[:u], rest[u:]
            a = self.exit_to(o+prefix, d-1, back, False, back)
            if not a or not a[0].startswith(prefix):
                continue
            x, pump = a[0][u:], a[1]
            for ticks in range(1,33):
                zpath = self.travel(z+prefix, d-1, back, ticks)
                if not zpath:
                    break
                v, p, q, _, low = zpath
                j = p-d
                if not v.startswith(o) or not 0 <= j <= u:
                    continue
                v = v[d:]
                a = self.exit_to(v+w, j, q)
                if not a or a[0]!=g:
                    continue
                for steps in range(1,33):
                    trial = self.travel(v+x, j, q, steps)
                    if not trial:
                        break
                    if trial[:3] == (z+v, d+j, q):
                        return [z, o, g, u, j, low, drain, pump, ticks, steps, a[1]]

    def left_words(self, lengths=range(2,6)):
        """Propose a binary digit after seeing its first two short carries."""
        result = []
        for length in lengths:
            for d in range(1,5):
                for bits in product('01',repeat=length+d):
                    z, g = ''.join(bits[:d]), ''.join(bits[d:])
                    a = self.exit_to(z+g, length+d-1, self.inward)
                    if not a or a[0][d:]!=g:
                        continue
                    o = a[0][:d]
                    if sum(i!=j for i,j in zip(z,o))!=1:
                        continue
                    b = self.exit_to(z+o+g, length+2*d-1, self.inward)
                    if b and b[0] == o+z+g:
                        witness = self.split(z, o, g)
                        if witness:
                            result.append(witness)
        return result

primary = Search()
left_words = primary.left_words
right_words = primary.right_words


if __name__ == '__main__':
    print(json.dumps(dict(table=CODE, left=left_words(), right=right_words()), indent=1))
