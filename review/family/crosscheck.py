"""Check independent receipts, index shifts and score-size bounds."""
from pathlib import Path
import json
if not __debug__:raise RuntimeError("Assertions required")
H=Path(__file__).resolve().parent
a=json.loads((H/'295.json').read_text())
b=json.loads((H/'125.json').read_text())
c=json.loads((H/'../orbit295/audit.json').read_text())
d=json.loads((H/'../../proof295/variants/result125.json').read_text())
e=(H/'../first295.log').read_text().splitlines()
def lookup(text):return int(next(l for l in e if l.startswith(text)).split()[-1])
assert lookup('Reader halt level')==c['level']==a['reader']
assert lookup('Zero-based output')==c['output']==a['output']
assert lookup('Exponent')==c['relative_exponent']+1536==a['exponent']+1536
assert b['output']==int(d['index_after_four_seed_entries'])+1
assert b['reader']==int(d['reader_level'])
assert b['exponent']+3720==int(d['relative_exponent'])
assert b['consumed']==d['producer_takes']==8622
assert [v[0] for v in b['tests']]==d['producer_levels_d7']
assert b['tests'][-1][2]//1000==d['normalized_margin_times_1000_floor']
assert a['tests'][-1][1]==b['tests'][-1][1]==1
print('All event positions, final levels and adjusted relative exponents agree.')
for info,loF,hiF,loQ,hiQ,loE,hiE,shift in [
    (a,1890,1911,1515,1516,2010,2080,2),
    (b,1375,1380,1480,1481,820,860,0)]:
    w=info['fib_log_floor']
    lo=w//1000
    hi=lo+1
    assert lo*1000+2<w<hi*1000-2
    # Strict margins allow 1/1000 for the Fibonacci correction.
    assert 0<lo<hi
    assert (loF+1)**1000 < (1000**1000 << lo)
    assert (1000**1000 << hi)< (hiF-1)**1000
    q=info['mantissa_floor']
    assert loQ*1000<=q<hiQ*1000
    # Compare to 3(F-D)/2 in units of U.
    assert 3*(loF-1001)*loQ>2*loE*1000
    assert 3*(hiF-999)*hiQ<2*hiE*1000
    # Avoid creating U or any integer with ~e bits.
    assert 1000*(100*info['reader']+50000) < 1<<(info['cut_bit_bound']+32)
    assert (info['cut_bit_bound']+32)<info['exponent']
    assert (1000<<(shift))<2*(loE-1) and hiE+1<(1000<<shift)
    rank=info['exponent']+info['anchor_bits']-1+shift
    print('Line',info['line'],'score binary length has length',rank)
