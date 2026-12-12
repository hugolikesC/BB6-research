"""Uniformly exclude equality strips through two very long finite prefixes.

No approximation of the 408-million-bit phase is used here. See SUPER.md.
"""
from pathlib import Path
import json
import sys
from formula import Program,SEEDS,WARM,produce
from large_prefix import certificate as earlier_prefix
from strip_gap import certify,logs
from scale import enclosure

PARAMETERS={
    65536: (50000,20,74987,828),
    1048576: (750001,25,1124985,6637),
}

def regress():
    # Against the independent integer atanh algorithm from the 125 proof.
    q=Program(12000).exact()
    for bits in [2056,2256,3248]:
        P,(L,A,B),_=logs(bits,q)
        L0,D3,D5,_,Q=enclosure(bits,q)
        assert P==1<<bits and L==L0
        assert abs(A-Q-D5//2)<q.bit_length()+3
        assert abs(B-Q-D5//2-D3)<q.bit_length()+3

def certificate(j):
    if not __debug__:raise RuntimeError('Keep Python assertions enabled')
    anchor,level,width,offset=PARAMETERS[j]
    bound=j+16
    p=Program(anchor)
    q=p.exact()-p.offset
    n,x,u=p.last
    assert (n,p.offset,q.bit_length(),q%2)==(level,offset,width,u) and level<=25
    assert width>bound+5000
    assert 0<offset<2**15
    assert sum(SEEDS[135][2]+p.prefix[:13])<2**40
    assert max(SEEDS[135][2]+p.prefix)<2**4607
    # Cross-check the position against the separate writer and its block list.
    _,_,runs,_,_=produce(SEEDS[135],40,WARM)
    block=next(t for t in runs if t.index+4<=anchor<t.index+4+t.size)
    count,parity=divmod(anchor-4-block.index,2)
    assert block.level==level and block.pairs and parity==0
    assert p.bits==block.exponent+3*count
    assert 840<j<j+16<2000000
    # An upper and lower bound on position, number of inputs, and level.
    items=1<<(j+10)
    limit=1<<bound
    assert items-anchor>1<<(j+9)
    assert 3*items<limit and 7*items+4<limit
    assert 3*items+width+10<limit
    return {
        'line':135,'J':j,'bound_bits':bound,
        'anchor_index':anchor,'anchor_bits':width,'anchor_offset':offset,
        'anchor_writer_level':n,'anchor_x':x,'anchor_absolute_exponent':p.e0+p.bits,
        'separation':certify(q,bound),
    }

def earlier():
    v=earlier_prefix()
    assert 2**800<int(v['emissions'])<2**840
    assert int(v['reader_n'])<7*int(v['emissions'])
    assert v['last_producer_level']==1200 and v['reader_t']==2
    assert len(v['early_sevens_level_delay_margin_milli_capped'])==12

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep Python assertions enabled')
    if sys.argv[1:] not in ([],['--small']):
        sys.exit('Usage: python3 -B super_prefix.py [--small]')
    earlier()
    regress()
    receipts=json.loads(Path(__file__).with_name('super_prefix.json').read_text())
    for j in PARAMETERS:
        if j>65536 and '--small' in sys.argv:continue
        cert=certificate(j)
        assert cert==receipts[str(j)]
        print('PASS strip separation for J =',j)
        print('Verified prefix longer than 2^(2^(2^'+str(j)+')) raw steps')
    print('Finite prefix only. This test makes no eventual-halting claim.')
