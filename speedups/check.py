"""Exercise independent acceleration paths in a disposable build directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,csv,json,os,re,shutil,subprocess,sys
base=Path(__file__).resolve().parents[1]
if not __debug__:raise SystemExit('Python assertions must be enabled')

def integrity():
    links=re.findall(r'\]\((\.\./[^)#]+)',(base/'speedups/README.md').read_text())
    files={((base/'speedups')/s).resolve() for s in links}
    for f in sorted(files):
        assert base in f.parents and f.is_file(),f
    assert len(files)>30
    print('Linked implementation and evidence files present:',len(files),flush=True)
    with (base/'tiles/flat64.csv').open() as f:
        table=list(csv.DictReader(f))
    with (base/'frontier/ledger.csv').open() as f:
        raw=list(csv.DictReader(f))
    assert len(raw)==len(table)==515
    fields='state position minimum maximum ones visited_mask'.split()
    for i,(r,t) in enumerate(zip(raw,table),1):
        assert int(t['line'])==int(r['line'])==i
        assert all(r[k]==t[k] for k in fields) and r['tape_sample']==t['sample']
        assert int(r['transitions'])==int(t['steps'])==10000000
        assert sum(int(t[k]) for k in ('literal_ticks','cached_steps','cycle_steps'))==int(t['steps'])
        assert 0<=int(t['cross_steps'])<=int(t['cached_steps'])
    values=tuple(sum(int(t[k]) for t in table) for k in ('steps','literal_ticks','cached_steps','cross_steps','calls'))
    assert values==(5150000000,637796,5149362204,1464772541,114929861)
    print('All saved tile samples agree with the raw ledger. Clocks sum to',values[0],flush=True)
    big=json.loads((base/'experiment/e1/run.json').read_text())
    ids=(base/'sources/515.txt').read_text().splitlines()
    assert set(big['results'])=={ids[i-1] for i in [53,316,512]}
    assert big['events']==10000 and min(x['time'] for x in big['results'].values())>10**115
    print('All three countdown receipts exceed 10^115 transitions.',flush=True)
    assert set(p.stem for p in (base/'proof125/blocks').glob('Pack???.lean'))=={f'Pack{i:03d}' for i in range(43)}
    assert sorted(re.findall(r'^import blocks\.(Pack\d+)$',(base/'proof125/blocks/Compact.lean').read_text(),re.M))==[f'Pack{i:03d}' for i in range(43)]
    print('All 43 packed Lean imports present. Use the proof archive for kernel verification.',flush=True)

def replay(whole=False):
    with TemporaryDirectory() as temp:
        root=Path(temp)
        env=dict(os.environ)
        for key in ('PYTHONPATH','PYTHONOPTIMIZE'):env.pop(key,None)
        env['PYTHONNOUSERSITE']='1'
        def run(*args):
            print('+',' '.join('python3' if s==sys.executable else str(s) for s in args),flush=True)
            subprocess.run(args,cwd=root,env=env,check=True)
        for d in ['tiles','bell136','experiment/e1','frontier','sources','proof295/variants/phase135','proof295/variants','teams/G','review/orbit135']:
            dest=root/d
            dest.mkdir(parents=True,exist_ok=True)
            for f in (base/d).iterdir():
                if not f.is_file() or f.is_symlink():continue
                if f.suffix not in ('.py','.cpp','.hpp','.tsv','.json','.csv','.log','.txt'):continue
                if d=='sources' and f.name!='515.txt':continue
                if d=='teams/G' and f.name not in ('verify.py','source.py','bounds.py'):continue
                if f.suffix=='.log' and f.name!='evaluation.log':continue
                if f.suffix=='.txt' and f.name not in ('515.txt','small.txt','million.txt'):continue
                shutil.copyfile(f,dest/f.name)
        shutil.copy(base/'build-cxx',root/'build-cxx')
        (root/'.tools').mkdir()
        for src,dst in [('tiles/tiles','tiles'),('tiles/flat','flat'),('bell136/literal','literal136'),('bell136/fast','fast136')]:
            run('./build-cxx',src+'.cpp','-o','.tools/'+dst)
        if whole:run('./build-cxx','frontier/run.cpp','-o','.tools/run-ref')
        py=[sys.executable,'-B']
        run(*py,'tiles/test_tiles.py',*(['--whole'] if whole else []))
        run(*py,'tiles/study.py','--flat','3','--output','.tools/new.csv')
        assert (root/'.tools/new.csv').read_bytes()==(root/'tiles/flat64.csv').read_bytes()
        run(*py,'bell136/benchmark.py','20000')
        million=b''.join(subprocess.check_output(['.tools/fast136',str(line),'1000000'],cwd=root,env=env) for line in [136,472,481])
        assert million==(root/'bell136/million.txt').read_bytes()
        print('Matched million-turn checkpoints on all three tables.',flush=True)
        run(*py,'experiment/e1/timed.py','verify','experiment/e1/run.json')
        run(*py,'proof295/variants/phase135/phase_report.py','proof295/variants/phase135/evaluation.log')
        phase=re.findall(r'^phase128=(0x[0-9a-f]+)$',(root/'proof295/variants/phase135/evaluation.log').read_text(),re.M)
        assert len(phase)==1
        independent=subprocess.check_output([*py,'review/orbit135/audit.py','--compare',phase[0]],cwd=root,env=env,text=True)
        assert 'Gate forced at this phase? True' in independent and 'initial possibilities 95 delay 1' in independent
        print(independent.strip(),flush=True)
        print('PASS replay. Both phase checks took the supplied high-precision result as input.',flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--run',action='store_true',help='compile and test the two simulators, countdown and terminal phase checks')
    a.add_argument('--whole',action='store_true',help='also compare complete tapes at all four widths against direct simulation')
    opt=a.parse_args()
    integrity()
    if opt.run or opt.whole:replay(opt.whole)
