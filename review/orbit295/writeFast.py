from independent295 import F
name='Fast295.lean'
head=open(name).read().split('def fastPair')[0].split('def p5000')[0]
with open(name,'w') as fp:
    def put(s=''): print(s,file=fp)
    fp.write(head)
    put(f'def p5000 : Nat × Nat := ({F[5000]}, {F[5001]})\n')
    put('theorem fib5000 : pair 5000 = p5000 := by')
    put('  have hh1 : pair 1 = (1,1) := rfl')
    n=1
    for bit in bin(5000)[3:]:
        b=int(bit); j=n*2+b
        if j!=5000:
            put(f'  have hh{j} : pair {j} = ({F[j]}, {F[j+1]}) := by')
        else:
            put('  show pair 5000 = p5000')
        pre='    ' if j!=5000 else '  '
        put(f'{pre}rw [show {j} = {n}+{n}+{b} by decide, pair_add, pair_add, hh{n}]')
        put(f'{pre}decide +kernel')
        n=j
    put("""
def S (j : Nat) : Nat :=
  if j=0 then p5000.1
  else (join p5000 (pair j)).1 - p5000.1

def T (j : Nat) : Nat :=
  if j=0 then p5000.2
  else (join p5000 (pair (1+j))).1 - p5000.2

theorem series_0 (j : Nat) : series 5000 j 0 = S j := by
  simp only [S, series, fib, Nat.add_zero, pair_add, fib5000]

theorem series_1 (j : Nat) : series 5000 j 1 = T j := by
  simp only [T, series, fib, Nat.add_assoc 5000 1 j, pair_add 5000 (1+j), pair_next 5000, fib5000]

end Check295.Arith""")
