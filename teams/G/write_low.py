"""Generate literal residues to be checked by gscore/LowCheck.lean."""
from pathlib import Path
from extent import Offsets, sparse, sparse_mod, score_mod, fib_mod, length_mod
from write_hit import level


def residues():
    src = Offsets()
    i = src.runs[-2].index
    t = sparse(src)
    m = 1 << 3072
    n, l = level, i + 4
    a = sparse_mod(t, m)
    f, g = fib_mod(n+1,m), fib_mod(n+2,m)
    score = score_mod(t,n,l,3072)
    exp = length_mod(t,n,l,src.g0,m//2)[0]
    assert (49*score+49*a+98*l+336*g+322*f-2293-49*(n+(n%2))) % m == 0
    assert (2*exp+(n-1)+4*l+3*(8+a)-3*(2*g+f))%m == 0
    return {'massLow': (49*a)%m, 'fibLow1': f, 'fibLow2': g,
            'inv49': pow(49,-1,m), 'scoreLow': score, 'powerLow': exp}


def generate():
    d = residues()
    defs = '\n\n'.join(f'def {key} : Nat := 0x{v:x}' for key,v in d.items())
    content = f"""import gscore.SumResidue

/-! Generated untrusted candidates from write_low.py. Each claimed
residue used in the final theorem is checked in the kernel. -/
namespace Check295.Exact
open Bell295 Bell295.ExactSum
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 8192

def baseMod : Nat := 2^3072

{defs}

theorem mass_checked : totalModFor 3072 code = massLow := by decide +kernel

theorem fib_checked : fibPair baseMod 840 (hitLevel+1) = (fibLow1,fibLow2) := by
  decide +kernel

theorem inverse : EqM baseMod (inv49*49) 1 := by unfold EqM; decide +kernel

theorem score_check :
    EqM baseMod (49*scoreLow+(massLow+98*(hitIndex+4)+336*fibLow2+322*fibLow1))
      (2293+49*(hitLevel+hitLevel%2)) := by unfold EqM; decide +kernel

theorem power_check :
    EqM baseMod (49*(2*powerLow)+(49*(hitLevel-1)+196*(hitIndex+4)+3*(392+massLow)))
      (147*(2*fibLow2+fibLow1)) := by unfold EqM; decide +kernel

theorem low_bounds : scoreLow < baseMod ∧ powerLow < 2^3071 := by decide +kernel

#print axioms mass_checked
#print axioms fib_checked
end Check295.Exact
"""
    Path(__file__).with_name('gscore').joinpath('LowCheck.lean').write_text(content)


if __name__ == '__main__':
    generate()
