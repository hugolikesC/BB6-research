"""External parsing of the table and fresh build (a separate invocation of the same Lean kernel)."""
import os,re,shutil,subprocess,tempfile
from pathlib import Path
root=Path(__file__).resolve().parents[1]
c=root/'champion'
lean=os.getenv('LEAN') or str(root/'lean-serial')
text=(c/'ChampionCore.lean').read_text()
rules=re.findall(r'\| ([A-F]), ([oi]) => some \(([oi]), ([LR]), ([A-FZ])\)', text)
assert len(rules)==12
table={(s,int(b=='i')):str(int(w=='i'))+d+q for s,b,w,d,q in rules}
target='_'.join(''.join(table[s,i] for i in [0,1]) for s in 'ABCDEF')
assert target=='1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE'
print('Exact table match',target,flush=True)
with tempfile.TemporaryDirectory() as td:
 subprocess.run([lean,'--version'],check=True)
 for name in ['ChampionCore','ChampionCounters','ChampionMacros','ChampionStages','Champion','ChampionHeight','ChampionBounds','ChampionSums','ChampionTime','ChampionModulo','ChampionBits','ChampionDecimal','ChampionC','ChampionFamily','ChampionSurvey']:
  f=name+'.lean'
  shutil.copy(c/f,td)
  print('Checking',name,flush=True)
  p=subprocess.run([lean,'-j1','-o',name+'.olean',f],cwd=td,env={**os.environ,'LEAN_PATH':td},check=True,stdout=subprocess.PIPE,text=True)
  assert 'sorryAx' not in p.stdout and 'declaration uses' not in p.stdout,p.stdout
  for thm in {'Champion':'exactResult','ChampionBounds':'towerBounds','ChampionBits':'bitResidues','ChampionDecimal':'decimalBounds','ChampionFamily':'Short.otherStarts','ChampionSurvey':'Survey.track Survey.pads Survey.padded Survey.absolutePosition Survey.positionResidues'}.get(name,'').split():
   if thm.startswith("Survey.") and thm!="Survey.track":pass
   else:print(p.stdout,flush=True)
   assert 'Champion.'+thm in p.stdout
