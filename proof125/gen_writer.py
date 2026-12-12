"""Specialization of Team G's verified producer to the reflected C start."""
from data import *
import re
anchor,k,batches,branches,pairsMin=data()
assert 'mid' not in branches and 'large' not in branches and pairsMin>0
w,n,a,b,x,q=anchor
source=root/'teams/G/writer'
out=home/'writer'
def save(name,s):
    file=out/(name+'.lean')
    if not file.exists() or file.read_text()!=s:file.write_text(s)
for name in ['Interface','Warm','Definitions','Anchor','Bands','Pairs','Rows','Sound','Certificate']:
    s=(source/(name+'.lean')).read_text()
    s=re.sub(r'\bseed\b','seed125',s)
    if name=='Interface':
        s=s.replace('structure Mark where','def seed125 : Queue := ⟨2,[4,12,26,49],6⟩\n\nstructure Mark where')
    if name=='Warm':
        s=s.replace('⟨1,4,46,[4,4,12,26],[],[]⟩','⟨2,6,91,[4,12,26,49],[],[]⟩')
    if name=='Definitions':
        s=s.replace('2^840','2^13000').replace('⟨14,985,1595,1272,1,',f'⟨{n},{a},{b},{x},{q%2},')
        s=re.sub(r'def baseSum : Nat := \d+','def baseSum : Nat := '+str(q),s)
    if name=='Anchor':
        s=s.replace('anchor.n = 14','anchor.n = '+str(n)).replace('1272',str(x)).replace('length = 3072','length = 20480').replace('⟨14,anchor.cfg.Q,','⟨'+str(n)+',anchor.cfg.Q,')
        s=s.replace('maxRecDepth 100000','maxRecDepth 500000').replace('maxHeartbeats 20000000','maxHeartbeats 300000000')
        s='import warm.Reader295\n'+s.replace('warmOutputs.length = 20480 := by decide +kernel','warmOutputs.length = 20480 := Bell295.warm_anchor')
        s=s.split("theorem all_records_checked")[0]+"#print axioms setup\nend Bell295.Writer\n"
    if name=='Sound':
        s=s.replace("exponentiation.threshold 1024","exponentiation.threshold 16384").replace("maxRecDepth 16000","maxRecDepth 50000")
    if name=='Certificate':
        s=s.split('/-- The exact output')[0]+'end Bell295.Writer\n'
        s=s.replace('by decide,by decide,by decide','by decide +kernel,by decide +kernel,by decide +kernel').replace('    decide\n','    decide +kernel\n')
    if name in ('Anchor','Definitions'):
        s=s.replace('warm 1546',f'warm {w}').replace('produce 3421',f'produce {k}')
    save(name,s)
print('Producer',w,n,x,k,len(batches))
