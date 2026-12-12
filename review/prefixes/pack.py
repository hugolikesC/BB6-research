"""Build a deterministic, text-only bundle from checked path transcripts."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
from tempfile import TemporaryDirectory
import sys, csv, subprocess
here=Path(__file__).resolve().parent
top=here.parents[1]
folder=Path(sys.argv[1])
key='BB6-112-prefixes'
target=top/'certificates'/(key+'.zip')
members={}
for rel in ['teams/S/infer/guard.py','teams/S/infer/replay.py','teams/S/infer/rules.json',
            'teams/S/infer/returns.jsonl','review/prefixes/carry96.jsonl','sources/515.txt','review/prefixes/paths.tsv','review/prefixes/verify.py','teams/I/verify.py',
            'review/strips/check.py','review/strips/checked.tsv','review/strips/prefixes.cert','review/strips/widths.tsv']:
    members[rel]=(top/rel).read_bytes()
members['README.md']=(here/'bundle.md').read_bytes()
with (here/'paths.tsv').open() as f:
    for row in csv.DictReader(f,delimiter='\t'):
        file=str(int(row['line']))+'.path'
        data=(folder/file).read_bytes()
        assert sha256(data).hexdigest()==row['proof_sha256']
        members['review/prefixes/paths/'+file]=data
assert len(members)==38
with TemporaryDirectory() as t:
    tmp=Path(t)/(key+'.zip')
    with ZipFile(tmp,'w',ZIP_DEFLATED,compresslevel=9) as z:
        for k,data in sorted(members.items()):
            info=ZipInfo(key+'/'+k,(2026,12,12,0,0,0))
            info.compress_type=ZIP_DEFLATED
            z.writestr(info,data)
    with ZipFile(tmp) as z:
        assert z.testzip() is None
        z.extractall(t)
    subprocess.run([sys.executable,'-B','review/prefixes/verify.py'],cwd=Path(t)/key,check=True)
    data=tmp.read_bytes()
    target.write_bytes(data)
    digest=sha256(data).hexdigest()
    target.with_suffix('.zip.sha256').write_text(digest+'  '+target.name+'\n')
    print('Checked',digest,target.name,len(data),'bytes')

