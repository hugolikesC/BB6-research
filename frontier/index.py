"""Build the one-based 515 ledger from source metadata and direct simulation.
Without --extract only the compact, saved evidence is required.
"""
import csv,json,hashlib,re,collections,sys
from pathlib import Path
base=Path(__file__).resolve().parent
src=base.parent/'sources'
aux=base.parent/'.tools'
H=(src/'515.txt').read_text().splitlines()
assert len(H)==len(set(H))==515
for m in H:assert re.fullmatch(r'(?:(?:[01][LR][A-F]|---){2}_){5}(?:[01][LR][A-F]|---){2}',m)
# Read-only repository lookups. No proof checked merely by finding its name.
def extract():
    E={m:{'roots':[], 'pr':[], 'rocq':[]} for m in H}
    def j(f):
        return json.loads((src/f).read_text())
    tracker={r[0]:r[1:] for r in csv.reader((src/'tracker.csv').open())}
    for m,d in E.items():
        a=tracker[m]
        d.update(label=a[0],description=a[1])
        # Keep numeric simulation claims for cross-reference, not comments or people.
        d['prior_numbers']=re.findall(r'(?<![\w.])(?:\d+(?:\.\d+)?e\d+(?:\.\d+)?|10\^\d+)(?!\w)',a[2])
    dm=j('cryptids.json')
    assert not dm['truncated']
    ids=collections.defaultdict(list)
    for item in dm['tree']:
        p=item['path'];mt=re.fullmatch(r'BusyBeaver/BB6/(?:Accelerations/)?([^/]+)/M_([10RLABCDEFH_]{41})\.lean',p)
        if mt:
            m=mt[2].replace('HHH','---');ids[m].append(mt[1])
            if m in E:E[m]['roots'].append(p)
    print('DeepMind files',sum(map(len,ids.values())),'distinct literal stems',len(ids),
          'duplicate IDs',[m for m in ids if len(ids[m])>1])
    cq=j('busycoq.json');assert not cq['truncated']
    for p in (aux/'busy'/'verify').rglob('*.v'):
        data=p.read_text(errors='ignore').replace('HHH','---')
        for m in set(re.findall('1RB[10LRABCDEF_\\-]{38}',data)).intersection(E):
            E[m]['rocq'].append(str(p.relative_to(aux/'busy')))
    nh={53,92,122,123,124,125,130,132,133,134,135,138,143,145,146,147,148,149,150,151,152,153,154,155}
    ht={60,64,66,102,106,108,120,136,137,144}
    # Only count an explicit table in the title for verdicts, both tables for #60.
    for p in sorted(j('pulls1.json')+j('pulls2.json')+j('pulls3.json'),key=lambda r:r['number']):
        n=p['number']; title=p['title'].replace('HHH','---')
        msg=title+' '+(p['body'] or '').replace('HHH','---')
        for m,d in E.items():
            if m not in msg:continue
            tag='reference'
            if m in title or n==60:
                tag='halt' if n in ht else 'nonhalt' if n in nh else 'equivalence' if 'equiv' in title.lower() else 'other'
            d['pr'].append([n,tag,'merged' if p['merged_at'] else p['state'],p['head']['sha']])
    for v in E.values():v['rocq'].sort()
    data={'deepmind':dm['sha'],'busycoq':cq['sha'],'inputs':{f:hashlib.sha256((src/f).read_bytes()).hexdigest() for f in ('515.txt','tracker.csv','cryptids.json','busycoq.json','pulls1.json','pulls2.json','pulls3.json')},'evidence':E}
    (src/'evidence.json').write_text(json.dumps(data,indent=1)+'\n')
if '--extract' in sys.argv:extract()
data=json.loads((src/'evidence.json').read_text())
assert hashlib.sha256((src/'515.txt').read_bytes()).hexdigest()==data['inputs']['515.txt']
E=data['evidence']
targets={400:'shift-overflow counter with bounded checkpoint valuation',136:'two-stack integer sweeps, A start',472:'two-stack integer sweeps, D start',481:'two-stack integer sweeps, C start',53:'sweep and gap countdown',316:'sweep and gap countdown',512:'sweep and gap countdown',446:'two positive counters',468:'two positive counters',33:'3/2 map plus credit',
     125:'Fibonacci queue, reflected C start',295:'Fibonacci queue, A start',135:'Fibonacci queue, reflected D start'}
obs=list(csv.reader((base/'tested.tsv').open(),delimiter='\t'))
assert [p[0] for p in obs]==H
cnt=collections.Counter();families=collections.Counter();out=[]
for i,m in enumerate(H,1):
    v=E[m]
    dm=[p.split('/')[-2] for p in v['roots']]
    flags=sorted({k.lower() for k in dm if k in ['Halt','NonHalt']}|{r[1] for r in v['pr'] if r[1] in ('halt','nonhalt')})
    assert len(flags)<=1
    cnt.update(['external '+flags[0]+' claim' if flags else 'no direct verdict indexed'])
    families.update([v['description']])
    family=targets.get(i,' + '.join(k for k in dm if 'Reduction' in k) or v['description'])
    note='Verify entry, rule closure and infinite avoidance or first hit of a stop'
    if i==33:note='Exclude every negative credit prefix for 8 or exhibit one'
    if i in (53,316,512):note='Exclude or reach 00001 at the forward scanner after complete tokens'
    if i in (446,468):note='Exclude or reach y-x in {0,1} on the given seed'
    if flags:note='Rebuild claimed proof, verify table and initial state'
    if 'halt' in flags:note+=', compute exact time and final score'
    if m.count('---')>1:note+='; if reached, branch on all unassigned continuations'
    state='external '+flags[0]+' claim, not replayed' if flags else 'no direct verdict indexed'
    verdict='unresolved here'
    evidence=''
    if i in (125,295):
        assert not flags
        verdict='halts, computer-assisted proof'
        evidence=f'review/family/{i}.json review/family/README.md '+ ('proof295/variants/PROOF.md' if i==125 else 'teams/G/RESULT.md')
        note='Compare raw time to champion and validate formal proof chain'
    if i==125:
        verdict='halts, kernel-checked first halt'
        evidence+=' proof125/Solved125.lean review/Solved125.log'
        note='Verify the time and score comparisons to the champion'
    if i==295:
        verdict='halts, kernel-checked first halt'
        evidence+=' proof295/Solved295.lean review/Solved295.log'
        note='Check upper bound on raw time and exact score'
    if i==400:
        assert not flags and m=='1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA'
        verdict='never halts, kernel-checked on integer tape'
        note='Closed recurrence from the blank tape. Independent fresh replay passed.'
        evidence='teams/D/Classification400.md teams/D/Audit400.lean review/clean400.log certificates/BB6-400-proof.zip'
    if i in (136,472,481):
        note='Prove perpetual avoidance of D scanning 0010 or find first encounter'
        evidence='bell136/README.md bell136/Round136.lean'
    if i==135:
        assert not flags
        verdict='halts, computer-assisted proof'
        evidence='proof295/variants/phase135/ANALYSIS.md proof295/variants/phase135/phase_result.json proof295/variants/phase135/SUPER.md review/orbit135/actual.log'
        note='Bound raw time and score. Resolve possible earlier first halt. Recheck the phase independently.'
    raw=obs[i-1]
    assert raw[1]=='10000000' and raw[2]!='Z'
    out.append([i,m,m.count('---'),v['label'],v['description'],' '.join(v['prior_numbers']),family,state,note,
      ' '.join(dm), ' '.join(f'https://github.com/google-deepmind/cryptids/blob/{data["deepmind"]}/{p}' for p in v['roots']),
      ' '.join(f'https://github.com/ccz181078/busycoq/blob/{data["busycoq"]}/{p}' for p in v['rocq']),
      ' '.join(f'{s}:{k}:https://github.com/ccz181078/busycoq/pull/{n}' for n,k,s,sha in v['pr']),*raw[1:],verdict,evidence])
with (base/'ledger.csv').open('w',newline='') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow('line table stops tracker_flag tracker_family unverified_prior_magnitudes model snapshot_verdict obligation dm_dirs dm_links rocq_text_matches pr_mentions transitions state position minimum maximum ones last_left_expansion last_right_expansion alternations visited_mask tape_sample local_verdict local_evidence'.split())
    w.writerows(out)
s={'snapshot':len(H),'direct_claims':dict(cnt),'dm_verdict':sum('Halt' in row[9] for row in out),'dm_reduction':sum('Reduction' in row[9] for row in out),'busycoq_source_matches':sum(bool(row[11]) for row in out),'pull_request_mentions':sum(bool(row[12]) for row in out),'tracker_families':dict(families),'two_stops':[r[0] for r in out if r[2]==2]}
s['local_verdicts']=dict(collections.Counter(row[-2] for row in out))
s['without_external_or_local_verdict'] = sum(row[7]=='no direct verdict indexed' and row[-2]=='unresolved here' for row in out)
print(json.dumps(s,indent=2))
(base/'counts.json').write_text(json.dumps(s,indent=2)+'\n')
