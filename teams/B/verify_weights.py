#!/usr/bin/env python3
"""Independent integer checker for the weighted depth count. No third-party packages."""
from array import array
from itertools import product
from pathlib import Path
import sys

N = 3**7
M = 3*N
A = 1_217_319
B = 1_092_454
C = 1_295_500
S = 1_000_000


def ensure(test):
    if not test:
        raise ArithmeticError("weight verification failed")


def constants():
    ensure((A-1)**200*2**97 < S**200*3**97 <= A**200*2**97)
    ensure((B-1)**200*5**97 < S**200*6**97 <= B**200*5**97)
    ensure((2*S)**400 < 6**97*C**400)
    ensure(C**140 < 3**33*S**140)
    ensure(97*140*5 + 32*33*200 < 1994*140)
    ensure(97*140 + 6*33*200 < 1900*28)
    # Cross multipliers above are 140000 and 28000 respectively.


def active_index():
    # Independent of branching.cpp's successive residue lifts. The images
    # of (j,0) alone exhaust the possible outputs modulo 3^7 for each word.
    mark = array("I",[0])*(N*N)
    for letters in product("AB", repeat=7):
        for j in range(N):
            x,y=j,0
            for letter in letters:
                if letter=="A":
                    x,y=x-y,3*y
                else:
                    x,y=3*x+1,y-x
            mark[((x-y)%N)*N+y%N]=1
    n=0
    for i,v in enumerate(mark):
        if v:
            n+=1
            mark[i]=n
    ensure(n==192439)
    return mark,n


def verify(path):
    constants()
    mark,n=active_index()
    z=array("I")
    ensure(z.itemsize==4 and path.stat().st_size==12*(1+3*n))
    with path.open("rb") as f:
        z.fromfile(f,3*(1+3*n))
    if sys.byteorder=="big":
        z.byteswap()
    ensure(z[0]==z[1]==z[2]==0)
    def state(x,y):
        d=(x-y)%M
        idx=mark[(d%N)*N+y%N]
        return 3*(idx+(d//N)*n) if idx else 0
    count=0
    lowest=1<<80
    for i,small in enumerate(mark):
        if not small:continue
        d,y0=divmod(i,N)
        for j in range(3):
            own = 3*(small+j*n)
            z0,z1,z2=z[own],z[own+1],z[own+2]
            ensure(min(z0,z1,z2)>0)
            for u in range(3):
                y=y0+u*N
                x=y+d+j*N
                left=state(x+y//3,y//3) if y%3==0 else 0
                right=state((x-1)//3, y+(x-1)//3) if (x-1)%3==0 else 0
                # Multiplying an edge by the grid-linear interpolation
                # fractions: at the midpoint A sends 1/2 to 4/5, B to 1/5.
                v0=C*z0-A*z[left+1]-S*z[right]
                v1=5*C*z1-B*(2*z[left+1]+3*z[left+2]+3*z[right]+2*z[right+1])
                v2=C*z2-A*z[right+1]-S*z[left+2]
                lowest=min(lowest,5*v0,v1,5*v2)
                count+=3
    ensure(lowest>=0)
    print("verified individual lift inequalities",count,"minimum scaled slack",lowest)


if __name__=="__main__":
    verify(Path(sys.argv[1]))
