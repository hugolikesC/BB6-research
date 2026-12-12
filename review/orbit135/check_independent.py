"""Test the alternate AGM against outward-rounded logarithm series."""
from check_agm import reference
from pathlib import Path
import sys,subprocess,re
if not __debug__:raise RuntimeError('Run with assertions enabled')
def read(bits):
    if len(sys.argv)==1:
        args=['./independent','--test',str(bits)]
    else:
        args=[*sys.argv[1:],str(bits),'0']
    result=subprocess.check_output(args,text=True)
    def grab(s):
        return int(re.search(r'^'+s+r'=0x([\da-f]+)$',result,re.M)[1],16)
    return grab('proxy'),grab('phase192'),grab('phase128')
def check(bits):
    proxy,full,phase=read(bits)
    val=reference(bits)
    E=(1<<(bits-300))+105
    expected=((val*E)>>(bits-192))%(6<<192)
    assert abs(proxy-val)<=1 and phase==full>>64
    assert abs((full-expected+(3<<192))%(6<<192)-(3<<192))<=1
    print('bits',bits,'quotient difference',proxy-val,'phase difference',full-expected)
for n in [1024,1279,1537,1792,1793,2048,3072,4096]:
    check(n)
print('All alternate AGM checks passed.')
