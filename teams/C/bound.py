"""Integer-only arithmetic in the finite-period bound of RAYS32.md."""
if not __debug__:
    raise RuntimeError('Run without Python optimization so assertions are active.')
row=[1]
best=(0,0,0)
for n in range(1,302):
    row=[2**n]+[3*row[k-1]+(row[k] if k<len(row) else 0) for k in range(1,n+1)]
    for k,entry in enumerate(row):
        if (57 if k==0 else 38)*entry>=3*4**n:
            best=max(best,(entry//3**k,n,k))
assert 38*max(row)<3*4**301 and 19*2**301<4**301
assert best[1:]==(300,225) and best[0]<10**73
print('At n=301, threshold slack =',3*4**301-38*max(row))
print('maximum h bound and maximizing n,k =',best)
