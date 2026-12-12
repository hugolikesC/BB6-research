#!/usr/bin/env python3
"""Fetch requested local research references via the saved Git tree, checking the Git object hash."""
import hashlib,json,subprocess,sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
cache=root/'.tools/dm'
cache.mkdir(exist_ok=True,parents=True)
tree=json.loads((root/'sources/cryptids.json').read_text())
ids=(root/'sources/515.txt').read_text().replace('---','HHH').splitlines()
prefix='https://raw.githubusercontent.com/google-deepmind/cryptids/'+tree['sha']+'/'
def verify(blob,d):
    return len(blob)==d['size'] and hashlib.sha1(f'blob {len(blob)}\0'.encode()+blob).hexdigest()==d['sha']
def fetch(i):
    selected=[r for r in tree['tree'] if ids[i-1] in r['path'] and r['type']=='blob' and r['path'].endswith('.lean')]
    for row in selected:
        name=row['path'].split('/')[-1]
        dst=cache/(str(i)+'-'+('main.lean' if name.startswith('M_') else name))
        if not dst.exists() or not verify(dst.read_bytes(),row):
            b=subprocess.check_output(['curl','--max-time','45','--retry','2','-fsSL',prefix+row['path']])
            assert verify(b,row),row['path']
            dst.write_bytes(b)
        print(dst.name,row['size'],row['sha'],flush=True)
if __name__=='__main__':
    for s in sys.argv[1:]:fetch(int(s))
