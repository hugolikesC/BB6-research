#!/usr/bin/env python3
"""Optional offline provenance checks, with no downloads.

Pass --cryptids and --busycoq to audit local checkouts of the commits
identified in RESULT.md. Pass --sources for the separately archived tracker,
repository trees and pull-request lists. Missing data are always reported.
The mathematical certificate is independent of these metadata checks.
"""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re

from verify import TABLE, HERE

ROOT = HERE.parent.parent
OTHER = '1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA---'
GOOGLE = '9d864aa4dff943bd9f1265c2a1aae7835745a6d8'
BUSY = 'b1156eacb98f0459a08bc48fb7f4505cd5a46afb'
GOOGLE_BLOBS = (
    'f7ee9b8e6d207a0d1fcd70fba789ff9b4afd70d1',
    'cd8745ecca5a6d5672e5529838e05d97b5e51dd5',
    '527e6689731e1061f089b0b1df82af2078af2fcb',
    'c5786987fa599688bcfd421f2fa88c586f4aacef',
    '4c13022583d4824c0bbc184fad7312cbdf21d02d',
    '1534ade6226995c4857bddf5a267b54bcff8f781',
)
BUSY_BLOB = '9bd8e4f1adac95112fe286e23fa796279233b203'


def normalize(s):
    return re.sub('[^A-Z0-9]', '', s.upper())


def tree(folder, name, sha):
    file = folder/f'{name}.json'
    if not file.is_file():
        print('Skipped tree metadata for',name)
        return None
    data = json.loads(file.read_text())
    assert data['sha'] == sha and not data['truncated']
    return {r['path']: r['sha'] for r in data['tree'] if r['type'] == 'blob'}


def verify_blob(file, sha):
    data = file.read_bytes()
    assert hashlib.sha1(b'blob %d\0'%len(data)+data).hexdigest() == sha, file.name


def list_hits(folder,label,*names):
    prs = []
    for name in names:
        file = folder/f'{name}.json'
        if not file.is_file():
            print('Skipped historical title/body search for',label)
            return None
        prs.extend(json.loads(file.read_text()))
    queries = [normalize(t[:-3]) for t in (TABLE,OTHER)]
    hits = []
    for pr in prs:
        text = normalize(pr['title']+' '+(pr.get('body') or ''))
        if any(q in text for q in queries) or 'TM226' in text or 'BELLLIKE' in text:
            hits.append(pr['number'])
    assert len({p['number'] for p in prs}) == len(prs)
    print(label,len(prs),'PRs through',max(p['number'] for p in prs),
          'matching title/body',hits)
    return hits


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--sources',type=Path,help='folder containing optional archived metadata')
    cli.add_argument('--cryptids',type=Path,help='Cryptids checkout at '+GOOGLE)
    cli.add_argument('--busycoq',type=Path,help='BusyCoq checkout at '+BUSY)
    args = cli.parse_args()
    for name in ('sources','cryptids','busycoq'):
        folder = getattr(args,name)
        if folder is not None and not folder.is_dir():
            cli.error(f'--{name} requires an existing directory')
    sources = args.sources or ROOT/'sources'
    file = sources/'515.txt'
    if file.is_file():
        snapshot = file.read_text().splitlines()
        assert len(snapshot)==515 and snapshot[294]==TABLE
        print('Verified line 295, snapshot SHA-256',hashlib.sha256(file.read_bytes()).hexdigest())
    else:
        print('Skipped dated list. The embedded table is',TABLE)
    file = sources/'tracker.csv'
    if file.is_file():
        rows = [r for r in csv.reader(file.read_text().splitlines()) if r and r[0]==TABLE]
        assert rows and rows[0][1]=='' and rows[0][2]=='Bell-like'
        print('Tracker snapshot has blank status and category Bell-like.')
    else:
        print('Skipped tracker snapshot.')
    google = tree(sources,'cryptids',GOOGLE)
    busy = tree(sources,'busycoq',BUSY)
    prefix = 'BusyBeaver/BB6/Accelerations/WordRunReduction/M_'+TABLE.replace('---','HHH')
    paths = [prefix+'.lean'] + [f'{prefix}/Part{i}.lean' for i in range(5)]
    if google is not None:
        assert sorted(k for k in google if TABLE[:-3] in k)==sorted(paths)
        assert tuple(google[key] for key in paths)==GOOGLE_BLOBS
    names = ['w.lean','p.lean','p1.lean','p2.lean','p3.lean','p4.lean']
    for key,local,digest in zip(paths,names,GOOGLE_BLOBS):
        f = args.cryptids/key if args.cryptids else HERE/'scratch'/local
        if args.cryptids or f.is_file():
            verify_blob(f,digest)
            status = 'bytes verified'
        else:
            status = 'source bytes unavailable'
        print(digest,key.rsplit('/',1)[1],status)
    eq = 'verify/Eqv_v3.v'
    if busy is not None:
        assert busy[eq] == BUSY_BLOB
    f = (args.busycoq or ROOT/'.tools'/'busy')/eq
    if args.busycoq or f.is_file():
        verify_blob(f,BUSY_BLOB)
        block = f.read_text().split('Module TM226.')[1].split('End TM226.')[0]
        assert TABLE in block and OTHER in block
        assert "Lemma eqv: halts tm c0 <-> halts tm' c0." in block
        print('BusyCoq TM226 equivalence checked in source text')
    else:
        print('BusyCoq Eqv_v3 source bytes unavailable',BUSY_BLOB)
    for label,names in (('BusyCoq',('pulls1','pulls2')),('DeepMind',('dmpr',))):
        matches = list_hits(sources,label,*names)
        if matches:
            raise AssertionError('Inspect the listed pull requests before drawing conclusions.')


if __name__=='__main__':
    main()
