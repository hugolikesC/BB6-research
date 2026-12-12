"""Check the alternate transcript and run the independent terminal automaton.

The text transcript is a record of integer arithmetic. For an independent
recomputation of the large phase use independent.c as described in SECOND.md.
"""
from pathlib import Path
import sys
import re
import audit


def unique(text, pattern):
    values = re.findall(pattern, text, re.M)
    assert len(values) == 1, (len(values),pattern)
    return values[0]


def compare(path):
    text = Path(path).read_text()
    assert unique(text,r'^Working precision (\d+), common scale 2\^(\d+), auxiliary exponent (\d+)$') == (
        '408502784','408502976','536870912')
    for name in ('base','phi'):
        n = int(unique(text,rf'^completed {name} mean (\d+),'))
        assert 0 < n <= 120
    assert int(unique(text,r'^completed (\d+),')) == 408502784

    # Compute D and F modulo twice the diagnostic modulus before halving.
    M = audit.M
    audit.M = 2*M
    try:
        q,orig,D,runs = audit.producer()
    finally:
        audit.M = M
    F = audit.fib(audit.R+4,2*M)
    twice = 3*(F-D-9)-(audit.R-1)-4*audit.K
    assert twice % 2 == 0
    E = twice//2-4599
    for name,value,bits in [
        ('D',D,408502139),('F',F,408502140),('E-4599',E,408502139)
    ]:
        b,r = unique(text,rf'^{name} bits=(\d+) residue=([a-f0-9]+)$')
        assert int(b) == bits
        assert int(r,16) == value % M
    print('The three full diagnostic residues match independent modular arithmetic.')
    h192 = int(unique(text,r'^phase192=(0x[a-f0-9]+)$'),16)
    h128 = int(unique(text,r'^phase128=(0x[a-f0-9]+)$'),16)
    assert 0 <= h192 < 6<<192
    assert h192>>64 == h128
    print('Computed phase at 128 fractional bits',hex(h128))
    assert [j for _,j in audit.warm_reader(orig)] == [
        154,190,203,220,233,250,296,301,309,1165,1178,1195]
    L,C,digits = audit.logs(q)
    audit.first_read(runs,L,C,digits)
    audit.damping(L,C,digits)
    stop,t,gap,count,guard = audit.tail(h128,L,C,digits)
    assert stop and t == 1 and count == 95
    assert guard*1000 > 2*audit.P and -100*gap > 71*audit.P
    print('Gate forced from all',count,'entering states. Terminal delay',t)
    print('Minimum comparison guard times 10^12 rounded down',guard*10**12//audit.P)
    print('Signed gate distance times 10^12 rounded down',gap*10**12//audit.P)
    # Compare with the other calculation only after the independent check.
    source = Path(__file__).resolve().parents[2]/'proof295/variants/phase135/evaluation.log'
    if source.exists():
        original = int(unique(source.read_text(),r'^phase128=(0x[a-f0-9]+)$'),16)
        assert h128 == original
        print('The two full-size phase outputs agree at 128 fractional bits.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    if len(sys.argv)>2:
        sys.exit('Usage: python3 -B compare_full.py [alternate.log]')
    compare(sys.argv[1] if len(sys.argv)==2 else Path(__file__).with_name('independent-full.log'))
