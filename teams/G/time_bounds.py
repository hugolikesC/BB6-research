"""Produce kernel-checkable enclosures of the seven arithmetic time formulas.

This small parser accepts exactly the arithmetic and list vocabulary in the
queue functions. Each generated proof uses elementary Estimate combinators.
The parser, polynomial degrees and inferred bounds need not be trusted.
The goals refer to the actual Lean definitions and success depends on the
kernel's conversion check at the end of each proof.
"""
from pathlib import Path
import re
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
SRC = HERE.parent.parent/'proof295'
OUT = HERE/'scratch'/'generated'/'gtime'
INPUT = HERE/'gtime'
QUEUE_FUNCTIONS = {'upV', 'takeV', 'pair1', 'pair2', 'small1', 'small2',
                   'enter1', 'exit1', 'enter2', 'exit2', 'return2',
                   'oneList', 'twoList'}

# Exact argument lists are read before parsing the bodies. All applications
# of defined functions here are fully applied.
def source():
    functions = {}
    for f in (SRC/'reader'/'Queue295.lean', SRC/'Rows295.lean',
              INPUT/'Prices.lean', INPUT/'Branches.lean', INPUT/'Bill.lean'):
        for defn in re.finditer(r"^def (\w+) ((?:\([^)]*\) )+):=([^\n]*(?:\n [^\n]+)*)",
                                f.read_text(), re.M):
            name, args, body = defn.groups()
            if f.parent != INPUT and name not in QUEUE_FUNCTIONS:
                continue
            params = tuple(w for group in re.findall(r"\(([^:]+) : [^)]+\)",args)
                           for w in group.split())
            functions[name] = (params,body)
    if not QUEUE_FUNCTIONS <= functions.keys():
        raise ValueError(QUEUE_FUNCTIONS - functions.keys())
    return functions


PRECEDENCE = {'::': 1, '=': 2, '<': 2, '++': 3, '+': 4, '-': 4, '*': 5}

class Parser:
    def __init__(self, functions, body, params=()):
        self.functions = functions
        self.tokens = re.findall(r":=|::|\+\+|[\w']+|\S",body)
        self.env = {p:p for p in params}
        self.pos = 0

    def peek(self):
        return self.tokens[self.pos] if self.pos < len(self.tokens) else ''

    def take(self, expect=None):
        token = self.peek()
        if not token or (expect is not None and token != expect):
            raise ValueError((self.tokens[:self.pos], token, expect))
        self.pos += 1
        return token

    def atom(self):
        word = self.take()
        if word == '(':
            v = self.expr()
            self.take(')')
        elif word == '[':
            items = []
            if self.peek() != ']':
                items.append(self.expr())
                while self.peek() == ',':
                    self.take(',')
                    items.append(self.expr())
            self.take(']')
            v = ('nil',)
            for item in reversed(items):
                v = ('::',item,v)
        elif word in self.env:
            v = self.env[word]
        elif word.isnumeric():
            v = int(word)
        elif word in ('climb','fibB','moment'):
            v = (word,self.atom())
        elif word in self.functions:
            params, _ = self.functions[word]
            v = (word, *(self.atom() for _ in params))
        else:
            raise ValueError(('unknown symbol', word, self.tokens[:self.pos]))
        while self.peek() == '.':
            self.take('.')
            v = (self.take(), v)
        return v

    def expr(self, minimum=0):
        if self.peek() == 'let':
            self.take()
            key = self.take()
            self.take(':=')
            val = self.expr()
            old = self.env
            self.env = {**old,key:val}
            ans = self.expr()
            self.env = old
            return ans
        if self.peek() == 'if':
            self.take()
            p = self.expr()
            self.take('then')
            a = self.expr()
            self.take('else')
            b = self.expr()
            return ('if',p,a,b)
        a = self.atom()
        while PRECEDENCE.get(self.peek(),-1) >= minimum:
            op = self.take()
            a = (op, a, self.expr(PRECEDENCE[op]+int(op != '::')))
        return a

    def parse(self):
        t = self.expr()
        if self.peek():
            raise ValueError(('unparsed suffix', self.tokens[self.pos:]))
        return t


def syntax(tree):
    if not isinstance(tree,tuple):
        return str(tree)
    op,*args = tree
    if op in PRECEDENCE:
        return f'({syntax(args[0])} {op} {syntax(args[1])})'
    if op in ('length','sum','reverse'):
        return f'{syntax(args[0])}.{op}'
    if op == 'nil':
        return '[]'
    if op == 'if':
        p,a,b = map(syntax,args)
        return f'(if {p} then {a} else {b})'
    return '('+op+' '+' '.join(map(syntax,args))+')'


def replace(tree, env):
    if isinstance(tree,tuple):
        return (tree[0], *(replace(x,env) for x in tree[1:]))
    return env.get(tree,tree)


class Term(NamedTuple):
    proof: str
    degree: int  # 0 for lists, 1 for affine, 2 for quadratic
    factor: int
    drift: int
    length: int = 0


class Proof:
    def __init__(self, functions, full, value):
        self.functions = functions
        self.lines = []
        self.values = {'Q':Term('hq',0,1,int(not full),1),value:Term('hv',1,0,1)}
        self.lifted = {}

    def step(self, proof, *bounds):
        name = f'p{len(self.lines)}'
        self.lines.append(f'  have {name} := {proof}')
        return Term(name,*bounds)

    def lift(self, t):
        if t.degree == 2:
            return t
        if t.degree != 1:
            raise ValueError(t)
        if t not in self.lifted:
            self.lifted[t] = self.step(f'{t.proof}.lift fr.big',2,0,t.factor+t.drift)
        return self.lifted[t]

    def infer(self, tree):
        if tree not in self.values:
            self.values[tree] = self.visit(tree)
        return self.values[tree]

    def visit(self, tree):
        if isinstance(tree,int):
            return self.step(f'Estimate.fixed q {tree} fr.big',1,0,tree)
        if not isinstance(tree,tuple):
            raise ValueError(('unbound argument',tree))
        op,*args = tree
        if op in self.functions:
            params,body = self.functions[op]
            return self.infer(replace(body,dict(zip(params,args,strict=True))))
        if op == 'nil':
            return self.step('ListEstimate.nil q M',0,0,0,0)
        if op in ('fibB','climb'):
            method = 'width' if op == 'fibB' else 'time'
            return self.step(f'Estimate.one q (fr.{method} {syntax(args[0])} (by omega))',1,0,1)
        if op == '*' and isinstance(args[0],int):
            m = args[0]
            t = self.infer(args[1])
            return self.step(f'{t.proof}.scale {m}',t.degree,m*t.factor,m*t.drift)
        if op == 'if':
            p = args.pop(0)
        a = self.infer(args[0])
        r,i,k,d,b = a
        if op == 'length':
            return self.step(f'{r}.len',1,0,b)
        if op == 'sum':
            return self.step(f'{r}.sum',1,k,d)
        if op == 'reverse':
            return self.step(f'{r}.rev',0,k,d,b)
        if op == 'moment':
            return self.step(f'{r}.moment_cost',2,0,b*(k+d))
        t = self.infer(args[1])
        if op in ('+','if') and i != t.degree:
            r,i,k,d,b = self.lift(a)
            t = self.lift(t)
        s,j,l,e,c = t
        if op == 'if' and k == l and i == j:
            return self.step(f'Estimate.branch {syntax(p)} {r} {s}',i,k,d+e)
        if op == '+' and i == j:
            return self.step(f'{r}.add {s}',i,k+l,d+e)
        if op == '-' and i == j and not l:
            return self.step(f'{r}.subtract {s}',i,k,d+e)
        if op == '*' and i == j == 1:
            return self.step(f'{r}.times {s}',2,k*l,k*e+d*l+d*e)
        if op == '::' and i == 1 and j == 0:
            return self.step(f'{s}.cons {r} fr.big',0,k+l,d+e,c+1)
        if op == '++' and i == j == 0:
            return self.step(f'{r}.append {s}',0,k+l,d+e,b+c)
        raise ValueError((op,a,t,syntax(tree)))


ROWS = {
    'up': ('upFee n Q.reverse x', 'Q++[upV Q x]', 2),
    'take': ('takeFee k Q.reverse v', 'Q++[takeV (k+2) v Q]', 2),
    'pair': ('pairFee k x Q', 'Q++[pair1 (k+2) x Q,pair2 (k+2) x Q]', 8),
    'small': ('smallFee k v Q', '(v+1)::(Q++[small1 (k+2) v Q,small2 (k+2) v Q])', 8),
    'mid': ('midFee k v Q', '(v+1)::(Q++[enter1 v Q,exit1 (k+2) v Q])', 8),
    'large': ('largeFee k v Q',
              '(v+1)::(Q++[enter1 v Q,enter2 (k+2) v Q,exit2 (k+2) v Q,return2 (k+2) v Q])', 64),
    'gate': ('gateFee k v Q', None, 8),
}


def lemma(functions, name):
    fee, after, growth = ROWS[name]
    full = name in ('up','pair')
    value = 'x' if full else 'v'
    level = 'n' if name == 'up' else 'k'
    calc = Proof(functions,full,value)
    def expr(body):
        return Parser(functions,body,['Q',level,value]).parse()
    a = calc.infer(expr(fee))
    expected = 50*(growth*growth-1)//3
    if (a.degree,a.factor) != (2,expected) or a.drift>2**40:
        raise ValueError((name,a))
    target = f'Square q M {expected} (2^40) ({fee})'
    if after:
        b = calc.infer(expr(f'({after}).sum'))
        if (b.degree,b.factor) != (1,growth) or b.drift>2**20:
            raise ValueError((name,b))
        target += f' ∧\n    Estimate q M {growth} (2^20) ({after}).sum'
        proof = f'  exact ⟨{a.proof}.widen (by decide +kernel),{b.proof}.widen (by decide +kernel)⟩'
    else:
        proof = f'  exact {a.proof}.widen (by decide +kernel)'
    return f"""theorem {name}_bounds {{q M {level} {value} : Nat}} {{Q : List Nat}} (fr : Frame M {level})
    (hq : ListEstimate q M 1 {int(not full)} 1 Q) (hv : Estimate q M 0 1 {value}) :
    {target} := by
""" + '\n'.join(calc.lines+[proof]) + '\n'


def generate():
    sources = source()
    functions = {name: (params,Parser(sources,text,params).parse())
                 for name,(params,text) in sources.items()}
    OUT.mkdir(parents=True,exist_ok=True)
    header = """import gtime.Estimates
import gtime.Bill

/-! Generated by teams/G/time_bounds.py. Each proof bounds one complete row. -/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24576
set_option linter.unusedVariables false

"""
    footer = '\n'.join('#print axioms '+name+'_bounds' for name in ROWS)
    (OUT/'FeeBounds.lean').write_text(header + '\n'.join(lemma(functions,n) for n in ROWS)
                                      + '\n'+footer+'\nend Bell295.Clock\n')


if __name__ == '__main__':
    generate()
