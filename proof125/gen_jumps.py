"""Specialize the guard and synchronous-window proofs to the larger anchor."""
from pathlib import Path
import re
dst=Path(__file__).resolve().parent/'jumps'
src=dst.parents[1]/'proof295/jumps'
for stem in 'Map295 Lift295 Length295 Start295 Strip295 Reset295 High295 AllBands295 Replay295 Band0 Band1 Band2 Band3 Band4 Band5'.split():
    f=src/(stem+'.lean')
    s=f.read_text().replace('7558 2','48586 1').replace('7558','48586').replace('7000 ≤ n','48000 ≤ n')
    s=s.replace('Check295.phase 48586 0, 2','Check295.phase 48586 0, 1')
    s=s.replace('⟨4,phase 48586 0,2⟩','⟨1,phase 48586 0,1⟩').replace('Bell295.parity 48586 1 = 0','Bell295.parity 48586 1 = 1')
    s=s.replace('bound (by decide) passes','bound (by decide +kernel) passes')
    if stem.startswith('Band'):s=s.replace('4000000','16000000')
    if not (dst/f.name).exists() or (dst/f.name).read_text()!=s:(dst/f.name).write_text(s)
