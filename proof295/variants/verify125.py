#!/usr/bin/env python3
"""Check line 125 using only Python integer arithmetic and the literal seed.

Run unoptimized Python. The supplied JSON is a regression transcript,
and is never used to select any step, crossing, parity, skip or gate.
"""
from __future__ import annotations
import contextlib
from hashlib import sha256
import json,os
from pathlib import Path
from deep import Check,Candidate
from prepare import check
from search import SEEDS,produce

class FullRow(Check):
    def __init__(self):
        super().__init__(SEEDS[125],26880,13000)
        self.hit=False
    def append(self,rec):
        assert not self.complete
        if self.hit:
            assert rec.level==18614 and rec.d==1 and not rec.pairs
            assert rec.index==self.i+1 and rec.exponent==self.e+3
            assert rec.parity in (0,1)
            self.complete=True
            return
        try:
            super().append(rec)
        except Candidate:
            assert rec.level==18614 and rec.d==7 and not rec.pairs
            assert self.r.t==1 and self.certified
            self.hit=True

def certificate():
    if not __debug__:raise ValueError('Python assertion checks must be enabled')
    check(125)
    c=FullRow()
    # The generic search prints intermediate progress and very large integers.
    # Keep all those calculations, but print a compact transcript here.
    with open(os.devnull,'w') as null, contextlib.redirect_stdout(null):
        outputs,q,_,correction,popped=produce(c.seed,18614,18000,c)
    assert c.hit and c.complete
    assert len(outputs)==c.k==18000 and q.bit_length()==26995
    assert c.warm_state==(43627,2,1,24402)
    assert correction==c.largest and correction<c.N
    assert 8*(c.i+2)<c.N and c.e+4<c.N and c.r.n<c.N
    assert 2*(c.r.cycles+c.r.synced)+c.r.individual==c.i-c.k
    P=c.b.P
    margin=c.r.y-c.r.t*P-c.b.gate[7]
    assert -939*P<1000*margin<-938*P
    assert len(c.sevens)==24
    return {
        'line':125,'clock':182882,'queue':[4,12,26,49],'level':2,'x':6,
        'initial_reader':[4,1],
        'warm_outputs':c.k,'sum_bits':q.bit_length(),'warm_reader':list(c.warm_state),
        'producer_takes':popped,'offset_bits':correction.bit_length(),
        'producer_levels_d7':c.sevens,'batches_including_last':c.count+1,
        'individual_evaluations':c.r.individual,'cycles_pairs':str(c.r.cycles),
        'synchronized_pairs':str(c.r.synced),'index_after_four_seed_entries':str(c.i),
        'reader_level':str(c.r.n),'delay':c.r.t,'relative_exponent':str(c.e),
        'normalized_margin_times_1000_floor':(1000*margin)//P,
    }

def serialized(data):
    return json.dumps(data,indent=2,sort_keys=True)+'\n'

if __name__=='__main__':
    if hasattr(os,'nice'):os.nice(12)
    result=certificate()
    text=serialized(result)
    receipt=Path(__file__).with_name('result125.json')
    assert json.loads(receipt.read_text())==result
    print('SHA256',sha256(text.encode()).hexdigest())
    print('GATE at producer level 18614, delay 1, margin between -0.939 and -0.938')
    print('PASS line 125')
