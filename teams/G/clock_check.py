#!/usr/bin/env python3
"""Exact polynomial identities for line 295's time formulas.

The ring variables a,b,c,d,l,m,q,x,v stand for adjacent Fibonacci cutoffs,
adjacent climb times, queue length and moment, sum, register, front.
Representative values are used only to choose a branch in the clock code.
Equality compares every coefficient, after imposing the stated boundary
substitutions. See CLOCK.md for the derivation from the literal machine.
"""
import re
from itertools import product
import subprocess
import sys
from pathlib import Path

from clock295 import Level, Summary, row


# Each monomial is written as its letters in alphabetical order.
FORM = {
    'up': '44lx 50qq 100qx 50xx 20a -17b 1d 12l 44m 57q 57x 84',
    'take': '50aa 150ab 44al 100aq 150bb 88bl 200bq 50qq 426a 803b '
            '1c 1d 232l 44m 557q 1174',
    'pair': '50aa 100ab 44al 400aq 200ax 50bb 44bl 600bq 300bx 44lx '
            '1050qq 900qx 200xx 64a -75b 1c 1d 156l 132m 155q 221x 208',
    'small': '50aa 100ab 44al 400aq -200av 50bb 44bl 600bq -300bv -88lv '
             '1050qq -1200qv 350vv 264a 225b 1c 1d 200l 132m 1055q -346v 645',
    'mid': '50aa 44al 400aq -100av -50bb 44bl 200bq -88lv 1050qq -800qv '
           '150vv 264a 21b 1c 1d 156l 132m 811q -20v 795',
    'large': '50aa -900ab 88al 3600aq -400av 2800bb 88bl -28600bq 3800bv '
             '-88lv 68250qq -17600qv 1150vv -631a 7240b 2c 2d 488l 264m '
             '-34393q 4782v 6651',
    'gate': '150aa 600ab -44al -400aq 750bb -132bl -1400bq 1050qq '
            '1317a 2635b 1c 1d -88l 132m -1221q 4037',
}


class Poly:
    """Sparse integer polynomial and a separate value for tests in row()."""
    def __init__(self, coefficients, value):
        self.terms = {k:c for k,c in coefficients.items() if c}
        self.value = value

    @staticmethod
    def lift(b):
        if isinstance(b, int):
            return Poly({'': b},b)
        return b

    def __add__(self, other):
        b = self.lift(other)
        result = self.terms.copy()
        for k,c in b.terms.items():
            result[k] = result.get(k,0)+c
        return Poly(result,self.value+b.value)

    def __mul__(self, other):
        b = self.lift(other)
        result = {}
        for k,c in self.terms.items():
            for j,d in b.terms.items():
                key = ''.join(sorted(k+j))
                result[key] = result.get(key,0)+c*d
        return Poly(result,self.value*b.value)

    __radd__ = __add__
    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return (-self)+b

    def __pow__(self, e):
        assert e == 2
        return self*self

    def __eq__(self,b):
        return self.value == self.lift(b).value

    def __lt__(self,b):
        return self.value < self.lift(b).value

    def __gt__(self,b):
        return self.value > self.lift(b).value

    def __ge__(self,b):
        return self.value >= self.lift(b).value

    def __le__(self,b):
        return self.value <= self.lift(b).value


def formula(kind, F, A, x, v):
    vals = dict(a=F.a,b=F.b,c=F.previous,d=F.climb,l=A.length,m=A.moment,q=A.q,x=x,v=v)
    result = 0
    for term in FORM[kind].split():
        coeff, mon = re.fullmatch(r'(-?\d+)([a-z]*)',term).groups()
        item = int(coeff)
        assert len(mon)<=2 and abs(item)<100000
        for name in mon:
            item *= vals[name]
        result += item
    return result


def var(name, value):
    return Poly({name:1},value)


def polynomial_check():
    a,b,c,d,l,m,q = [var(k,u) for k,u in zip('abcdlmq',(19,32,412,723,17,501,5235))]
    F = Level(6,a,b,c,d)
    A = Summary(q,l,m)
    z = F.z
    cases = [
        ('up',var('x',68),var('v',4)),
        ('take',b+1,var('v',4)),
        ('pair',var('x',4),var('v',4)), ('pair',b,var('v',4)),
        ('small',1,var('v',5)), ('small',1,b-1),
        # x_M1 = v-b. Test x_M1 < b, b, b+1, b+2, (b+2,c), c.
        ('mid',1,var('v',40)), ('mid',1,2*b), ('mid',1,2*b+1),
        ('mid',1,2*b+2), ('mid',1,var('v',67)), ('mid',1,z-2),
        ('large',1,var('v',88)), ('large',1,2*z-2),
        ('gate',1,var('v',200)),
    ]
    for kind,x,v in cases:
        actual = row(F,A,x,v)[3]
        reference = formula(kind,F,A,x,v)
        assert actual.terms == reference.terms, (kind,(actual-reference).terms)
    for kind,text in FORM.items():
        assert len(text.split()) <= 32
        lead = {'up':50,'take':50,'pair':1050,'small':1050,
                'mid':1050,'large':68250,'gate':1050}[kind]
        assert f'{lead}qq' in text.split()
    print('PASS: all 15 polynomial branches, including the six M1 cases.')


def parity_check():
    """Every residue of the independent variables in the seven forms."""
    for a,b,l,m,q,x,v in product((0,1), repeat=7):
        F = Level(6,a,b,a+1,b+1)
        A = Summary(q,l,m)
        tail = q-v
        u = 3*q+b+x-3
        small = 3*tail+b+v-2
        enter = tail+q+v-b-1
        exit2 = 7*(tail+q+enter)+b+3*v-6
        outputs = {
            'up': q+x-1,
            'take': q+F.z,
            'pair': u+q+u+x+a+2,
            'small': small+q+1+small+a+2,
            'mid': q+3*(tail+q)+F.c+v-b-3,
            'large': q+enter+exit2+q+1+q+enter+exit2+a+4,
            'gate': q+1,
        }
        for name,total in outputs.items():
            assert (formula(name,F,A,x,v)-total)%2 == 0, (name,a,b,l,m,q,x,v)
    print('PASS: 896 clock parity identities across all seven rows.')


def compare_output(text):
    seen = 0
    assert 'start  53561 steps  170 ones' in text
    for line in text.splitlines():
        if ' | ' not in line:
            continue
        data,initial = line.split(' | ')
        n,x,*Q = map(int,initial.split())
        F = Level()
        while F.n<n:
            F = F.up()
        literal = int(data.split(' steps')[0].split()[-1])
        w = Summary.fifo(Q)
        U,S,y,dt = row(F,w,x,Q[0])
        assert dt == literal, (line,dt)
        assert ('steps into Z' in line) == (U is None)
        if U is None:
            score = 16*sum(Q)+len(Q)-3*F.b+F.a+n+n%2+21
        else:
            score = 3*(S.q+S.length+y)+1+U.c+U.n+U.n%2+2
        assert score == int(data.split()[-2]), (score,line)
        seen += 1
    assert seen == 73
    print('PASS: startup and all 73 literal durations and resulting counts of ones.')


def sample_module(text):
    """Lean input fixtures from the C++ machine, independent of prices."""
    rows = []
    for line in text.splitlines():
        if ' | ' not in line:
            continue
        data,initial = line.split(' | ')
        n,x,*queue = map(int,initial.split())
        duration = int(data.split(' steps')[0].split()[-1])
        score = int(data.split()[-2])
        halted = 'true' if 'steps into Z' in data else 'false'
        rows.append(f'    (⟨{n},{queue},{x}⟩, {duration}, {score}, {halted})')
    assert len(rows) == 73
    return """import gtime.Bill
import score.Score295

/-! Literal C++ sample paths. Reconstruct with clock_check.py and raw_check.cpp.
Each datum specifies the starting queue, raw time, final count of ones and
whether the row entered Z. These tests are independent of the path proofs. -/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

private def examples : List (Queue × Nat × Nat × Bool) :=
  [
""" + ',\n'.join(rows) + """
  ]

private def visible (s : Queue) :=
  3*(s.Q.sum+s.Q.length+s.x) + 1 + fibB (s.n+1) + s.n + s.n%2 + 2

private def matchesExample : Queue × Nat × Nat × Bool → Bool
  | (s,n,z,h) =>
    let (cost,next) := row s
    let score := match next with
      | some t => visible t
      | none => queueScore s
    (n == cost) && (h == next.isNone) && (score == z)

theorem examples_agree : examples.length = 73 ∧ examples.all matchesExample = true := by
  decide +kernel

#print axioms examples_agree
end Bell295.Clock
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    polynomial_check()
    parity_check()
    if len(sys.argv) > 1:
        path = Path(sys.argv[1]).resolve()
        result = subprocess.run([str(path)],check=True,capture_output=True,text=True)
        compare_output(result.stdout)
        source = Path(__file__).resolve().parent/'gtime'/'Examples.lean'
        assert source.read_text() == sample_module(result.stdout), source
        print('PASS: exact regeneration of all 73 Lean fixtures from raw paths.')
