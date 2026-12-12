"""Bundle independent proof blocks to amortize importing the same environment.

Each declaration and kernel calculation is unchanged. Only the imports and
the number of Lean front-end invocations differ. Run after gen_blocks.py.
"""
from pathlib import Path
import sys,re
n=int(sys.argv[1]) if len(sys.argv)>1 else 8
assert n>=1
folder=Path(__file__).resolve().parent/'blocks'
files=sorted(folder.glob('Block???.lean'))
assert len(files)==344
def write(p,s):
    if not p.exists() or p.read_text()!=s:p.write_text(s)
names=[]
for i in range(0,len(files),n):
    name='Pack%03d'%(i//n)
    s='import blocks.Piece\n'
    for path in files[i:i+n]:
        txt=path.read_text()
        assert txt.startswith('import blocks.Piece\n')
        s+=txt.partition('\n')[2]
    write(folder/(name+'.lean'),s)
    names.append(name)
full=(folder/'Complete.lean').read_text()
body=re.sub(r'^import blocks\.Block\d+\n','',full,flags=re.M)
assert not body.startswith('import')
write(folder/'Compact.lean',''.join('import blocks.'+name+'\n' for name in names)+body)
print('Bundled exactly',len(files),'modules into',len(names),'packs')
