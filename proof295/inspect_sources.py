from pathlib import Path
import hashlib, os, re

HASHES = {
    0: "7a26a3b082dcb9dbe7ce088bfcf94ad15af36c1050a6df069faca13a704a437c",
    2: "72c6082a99b38f85d0c1657e74d3f0f2a6d984d000075bc95b6acbec2e1321da",
    3: "2c0005954b807842c348fb6e289a2ae990774857113fcca57683da49e29a130a",
}

def upstream(index):
    bundled=Path(__file__).resolve().parents[1]/'teams'/'G'/'scratch'
    directory=os.getenv('CRYPTIDS_PARTS')
    if directory:
        source=Path(directory) / f'Part{index}.lean'
    else:
        source=bundled / ('p'+(str(index) if index else '')+'.lean')
    if not source.is_file():
        raise FileNotFoundError('To regenerate, set CRYPTIDS_PARTS to the upstream directory with Part0.lean, Part2.lean and Part3.lean. See RAW.md.')
    if hashlib.sha256(source.read_bytes()).hexdigest()!=HASHES[index]:
        raise ValueError('Upstream SHA-256 mismatch for '+str(source))
    return source

def declarations(source):
    text=re.sub(r'/-[\s\S]*?-/', '', source.read_text())
    text=re.sub(r'--[^\n]+','',text)
    pat=r'^(?:private )?(?:theorem|def|abbrev|inductive) ([\w.\']+)'
    ms=list(re.finditer(pat,text,re.M))
    for m,z in zip(ms, ms[1:]+[None]):
        t=text[m.start():z.start() if z else len(text)]
        t=t.split('\nend BusyBeaver.')[0]
        yield m.group(1), t.strip()+'\n\n'
def select():
    parts=[]
    for index in (0,2,3):
        parts.append(dict(declarations(upstream(index))))
    low={n:t for n,t in parts[0].items()if re.search(r':\s*ReachesIn tm \d{1,4}\b',t.split(':= by')[0]) and not n.startswith('base_s')}
    low.pop("universal_bounce_core",None)
    low.update({n:t for n,t in parts[0].items()if n in ('base_sARB_r3_clean','base_sARB_r2_clean','base_sARB_nil')})
    target={'encStream_append','fibB_succ_gt','BR.cast_dst','BR.trans','BR.mono','repQ_add','repP_add','sEL1_10_10_sweep_Q','bounce_S1','bounce_S_gt','bounce_S_eq_cons','bounce_S_mid','bounce_S_x1_gt','bounce_S_x1_lt','bounce_Z_gt_cons','bounce_Z1_cons','bounce_M1_mid','bounce_M1_gt','bounce_M2_mid','bounce_M2_halt_gt','sARB_sweep_encBlocks','sEL1_10_flush_revL','sARB_01_r13_entry','sEL1_10_nil_r12_exit','sEL1_10_sweep_Q','sEL1_10_one_20','sEL1_10_sweep_20','sEL1_10_one_Q','x1_entry','sEL1_10_00_Q_turn','sEL1_r1_4_20_Q','sEL1_10_10_one_Q'}
    for _ in range(40):
        old=len(target)
        for d in parts:
            for n,t in d.items():
                if n not in target:continue
                if n in low:continue
                for k in re.findall(r'[A-Za-z_0-9.]+',t):
                    for p in parts:
                        if k in p:target.add(k)
        if len(target)==old:break
    return parts, low, target
if __name__=='__main__':
    parts,low,target=select()
    for n,t in parts[0].items():
        if n in target and n in low:print(t.split(':=')[0][:500])
    print('names', [[n for n in p if n in target and n not in low]for p in parts])
