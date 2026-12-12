import sys
from pathlib import Path
sys.set_int_max_str_digits(200000)
F=[0,1]
while len(F)<20012:
    F.append(F[-1]+F[-2])
name='Fast295.lean'
head=Path('../orbit295/Fast295.lean').read_text().split('def p5000')[0]
with open(name,'w') as fp:
    def put(s=''): print(s,file=fp)
    fp.write(head)
    put(f'def p20000 : Nat × Nat := ({F[20000]}, {F[20001]})\n')
    put('theorem fib20000 : pair 20000 = p20000 := by')
    put('  have hh1 : pair 1 = (1,1) := rfl')
    n=1
    for bit in bin(20000)[3:]:
        b=int(bit); j=n*2+b
        if j!=20000:
            put(f'  have hh{j} : pair {j} = ({F[j]}, {F[j+1]}) := by')
        else:
            put('  show pair 20000 = p20000')
        pre='    ' if j!=20000 else '  '
        put(f'{pre}rw [show {j} = {n}+{n}+{b} by decide, pair_add, pair_add, hh{n}]')
        put(f'{pre}decide +kernel')
        n=j
    put("""
def S (j : Nat) : Nat :=
  if j=0 then p20000.1
  else (join p20000 (pair j)).1 - p20000.1

def T (j : Nat) : Nat :=
  if j=0 then p20000.2
  else (join p20000 (pair (1+j))).1 - p20000.2

theorem series_0 (j : Nat) : series 20000 j 0 = S j := by
  simp only [S, series, fib, Nat.add_zero, pair_add, fib20000]

theorem series_1 (j : Nat) : series 20000 j 1 = T j := by
  simp only [T, series, fib, Nat.add_assoc 20000 1 j, pair_add 20000 (1+j), pair_next 20000, fib20000]

end Check295.Arith""")
