from pathlib import Path
import json,re,sys
sys.set_int_max_str_digits(50000)
table=Path('Geo295.lean').read_text()
def val(name):
    return int(re.search(f'def {name} : (?:Int|Nat) := ([0-9]+)',table)[1])
P,M,D3,D7,A,C=map(val,'P M D3 D7 A C'.split())
old=json.loads(Path('../family/125.json').read_text())
U,V=old['num'],old['den']
T=abs(V*M-U*P)
H,G=1<<13050,1<<13300
for d in [0,D3,D7]:
    for a in [0,A]:
        z=V*(C+d-a)%P
        print('gap surplus bits',((min(z,P-z)-H*T)//V).bit_length()-13300)
        assert H*T+V*G < z < P-H*T-V*G
s=Path('../orbit295/Gap295.lean').read_text()
for name,v in [('U',U),('V',V)]:
    s=re.sub(f'def {name} : Int := [0-9]+',f'def {name} : Int := {v}',s)
s=s.replace('2^1280','2^13300').replace('set_option autoImplicit false','set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 30000')
Path('Gap295.lean').write_text(s)
