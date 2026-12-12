"""Recheck the small terminal window, or also verify a fresh C transcript.

A check without an input log uses the reported phase as a hypothesis.
Independently computing that phase requires the C calculation in ANALYSIS.md.
"""
from pathlib import Path
import json
import re
import sys
from formula import ITEM, LEVEL, fib_mod
from tail import verify,highperiod,checkphase,UNIT,P,WINDOW,STEPS

def only(text,regex):
    values=re.findall(regex,text,re.MULTILINE)
    assert len(values)==1,(regex,len(values))
    return values[0]

def parse(text):
    data={}
    for key in ('D','F','E-E0'):
        bits,low=only(text,rf'^{key} bits=(\d+) low=([0-9a-f]{{16}})$')
        data[key]=[int(bits),low]
    data['agm_iterations']=[int(only(text,rf'^AGM {i} iterations=(\d+)$')) for i in (1,2)]
    data['log2_proxy_low64']=only(text,r'^scaled L floor proxy low=([0-9a-f]{16})$')
    data['phase128']=only(text,r'^phase128=(0x[0-9a-f]+)$')
    assert re.search(r'^end .* live=0 ',text,re.MULTILINE)
    return data

def report(data,verbose=False):
    if not __debug__:raise RuntimeError('Keep Python assertions enabled')
    p,b=verify(False)
    highperiod(b)
    assert p.e0==4599
    q=2**65
    D,F=p.sum_mod(q),fib_mod(LEVEL+4,q)
    twice=3*(F-D-9)-(LEVEL-1)-4*ITEM-2*p.e0
    assert twice%2==0
    for key,low,n in [('D',D,408502139),('F',F,408502140),('E-E0',twice//2,408502139)]:
        assert data[key]==[n,f'{low%2**64:016x}']
    assert all(1<=n<=150 for n in data['agm_iterations'])
    phase=int(data['phase128'],0)
    assert 0<=phase<6*UNIT
    stop,t,margin=checkphase(b,phase,verbose)
    return {
        'input_index':ITEM, 'producer_level':LEVEL,
        'log_precision_bits':408502400, 'terminal_window_pairs':WINDOW,
        'window_items':len(STEPS),
        'integer_output':data,
        'phase_millionths_floor':10**6*phase//UNIT,
        'terminal_delay':t, 'gate_margin_millionths_floor':10**6*margin//P,
        'gate_forced':stop,
    }

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep Python assertions enabled')
    expected=json.loads(Path(__file__).with_name('phase_result.json').read_text())
    if len(sys.argv)==1:
        print('Checking the terminal window conditional on the reported phase.')
        data=expected['integer_output']
    elif len(sys.argv)==2:
        print('Checking the supplied C output and the terminal window.')
        data=parse(Path(sys.argv[1]).read_text())
    else:sys.exit('Usage: python3 -B phase_report.py [full-evaluation.log]')
    assert report(data,True)==expected
    print('PASS terminal window and transcript')
