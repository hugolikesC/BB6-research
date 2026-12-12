"""An unconditional practical lower bound through a much later literal prefix.

No high-precision AGM, asymptotic equidistribution or exceptional-row
assumption. This proof applies the ordinary reader to a bounded stream.
"""
from pathlib import Path
import json
from prefix import verify as first, SEED, WARM, LARGE, produce, P, N, hbit
from bounds import logphi
from search import Reader,synchronize

def certificate():
    p,b=first(False)
    z,q,runs,correction,taken=produce(SEED,1200,WARM)
    assert z==p.prefix and q==p.anchor and correction<N and taken==561
    cells=synchronize(b)
    r=Reader(b,7132,2,0)
    index=WARM; e=0; hits=[]
    for rec in runs:
        assert rec.exponent==e and rec.index==index
        assert e<N and r.n<N and r.y>=r.t*P
        assert r.y==r.n*P-b.C-e*b.L
        assert (hbit(r.n)-r.t)%2==r.p
        assert rec.d in (1,3,7) and rec.parity in (0,1)
        if rec.d==7:
            assert not rec.pairs
            gap=r.y-r.t*P-b.gate[7]
            assert r.t==0 or gap>0
            # All twelve large outputs themselves avoid the gate.
            hits.append([rec.level,r.t,min(1000000,10**3*gap//P)])
        if rec.pairs:
            assert rec.d==3 and rec.pairs>0
            r.pairs(rec.parity,rec.pairs)
        else:r.advance(rec.d,rec.parity)
        e+=rec.bits;index+=rec.size
    assert index-WARM==2*(r.cycles+r.synced)+r.individual
    assert [a[0] for a in hits]==LARGE
    assert (r.t,r.p)==(2,1) and r.y==r.n*P-b.C-e*b.L and r.y>1000*P
    assert 2**800<e<N and 2**800<r.n<N and index+4<N
    # The checkpoint has current level r.n−1 and x=1.
    # F_{r.n+3} sets the principal scale, since D/F < 2^-600.
    S,R=divmod((r.n+3)*P-logphi(5)//2+logphi(3)-b.L,b.L)
    assert 505000*b.L<10**6*R<506000*b.L
    assert 10**251<S<N
    return {
        'last_producer_level':1200,'emissions':str(index),'relative_exponent':str(e),
        'reader_n':str(r.n),'reader_t':r.t,'reader_p':r.p,
        'physical_level':str(r.n-1),'prior_original_takes':str(index+4),
        'early_sevens_level_delay_margin_milli_capped':hits,
        'ordinary_updates':r.individual,'cycle_pairs':str(r.cycles),
        'synchronization_pairs':str(r.synced),'max_intervals':cells,
        'binary_length_of_binary_length_of_marks':str(S+1),
    }
if __name__=='__main__':
    result=certificate()
    print('Physical level',result['physical_level'])
    print('Binary length of binary length of marks',result['binary_length_of_binary_length_of_marks'])
    path=Path(__file__).with_name('large_prefix.json')
    assert json.loads(path.read_text())==result
    print('PASS verified prefix only')
