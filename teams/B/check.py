#!/usr/bin/env python3
"""Independent, exact, small checks for the orbit and inverse arguments."""
import csv
from itertools import product
import json
from pathlib import Path
from random import Random
import sys

import orbits as o
import replay as cert
from verify_weights import constants as weight_checks

HERE = Path(__file__).resolve().parent


def must(condition, msg="check failed"):
    if not condition:
        raise AssertionError(msg)


def direct(x, y, n):
    letters = bytearray()
    for _ in range(n):
        if y-x in (0, 1):
            break
        if y < x:
            x, y = x-y, y*3
            letters.extend(b"A")
        else:
            x, y = 1+x*3, y-x
            letters.extend(b"B")
    return bytes(letters), (x, y)


def matrix_tests():
    count = 0
    for size in range(9):
        for seq in product(b"AB", repeat=size):
            word = bytes(seq)
            P = o.product(word)
            a,b,c,d,e,f = P
            h = 3**size
            must(a*d-b*c == h and 0 <= 2*e < a and 0 <= 2*f <= c)
            u,v,p,r,s,q,g = cert.inverse(memoryview(word))
            must(g == h and (u,v,r,s) == (d,b,c,a))
            for x,y in [(0, 0), (1, 9), (4, 2), (-38, 7), (11, -20)]:
                j,l = x,y
                for letter in word:
                    if letter == 65:
                        j,l = j-l,3*l
                    else:
                        j,l = 3*j+1,l-j
                must((j,l) == (a*x-b*y+e, d*y-c*x-f))
                must(u*(2*j+1)+v*2*l-p == g*(2*x+1))
                must(r*(2*j+1)+s*2*l-q == g*2*y)
            for x in range(1, 16):
                for y in range(2, 17):
                    target = o.accept(P, x, y)
                    if target is not None:
                        must(direct(x,y,size) == (word, target))
                        count += 1
    # A terminal pair, then a bogus departure and revival. Checking only the
    # two final positive coordinates could wrongly certify this as live.
    bad = o.product(b"AB")
    must(o.accept(bad, 2, 2) is None)
    must(direct(2, 2, 2)[0] == b"")
    try:
        cert.check_batch((2, 2), b"AB", (1, 6))
    except ArithmeticError:
        pass
    else:
        raise AssertionError("false revival accepted")
    print("matrix words 511, accepted short batches", count)


def path_tests():
    rng = Random(446468)
    inputs = [(x,y) for x in range(1,32) for y in range(2,33)]
    inputs += [(rng.randrange(1,1<<70), rng.randrange(2,1<<70)) for _ in range(32)]
    inputs += [(1,9),(4,2)]
    hits = 0
    for seed in inputs:
        if seed in ((1,9),(4,2)):
            size = 65536
        else:
            size = 513
        word, end = direct(*seed,size)
        saved = bytearray()
        def visit(i,x,y,w,target,P):
            must(len(saved)==i)
            saved.extend(w)
            if P is not None:
                must(o.product(w) == P)
        info, actual = o.execute(seed,size,visit)
        must((bytes(saved),actual)==(word,end))
        must(info["steps"] == len(word))
        if len(word)<size:
            hits += 1
            must(end[1]-end[0] in (0,1))
            if word:
                t = end[0]
                for j in {1, len(word), (len(word)+3)//4}:
                    v = word[-j:]
                    u,b,p,r,s,q,h = cert.inverse(memoryview(v))
                    must((u+b)%3==1 and (r+s)%3==1)
                    # Plug in the terminal pair in (2*m+1,2*n) coordinates.
                    must((u*(2*t+1)+b*(2*end[1])-p) % h == 0)
                    must((r*(2*t+1)+s*(2*end[1])-q) % h == 0)
    print("direct vs accelerated paths",len(inputs),"short hits",hits)


def check_powers():
    must(43**29 < 33**29*3**7)
    must(449**2*43**(29*370) < 33**(29*370+2)*3**(7*370))
    for start in o.SEEDS.values():
        word,end = direct(*start,6300)
        must(len(word)==6300)
        for p in range(1,1850):
            k = (17*p+4)//5
            must(word[:k-p] != word[p:k], ("period",start,p))
        # Short mixed factors, including partial final copies.
        m,n=start
        z=[start]
        for c in word[:1000]:
            m,n = (m-n,3*n) if c==65 else (3*m+1,n-m)
            z.append((m,n))
        for i in range(920):
            for p in range(2,17):
                if len(set(word[i:i+p])) < 2: continue
                k=2*p
                while k<=4*p and word[i:i+k-p] == word[i+p:i+k]:
                    j=i+k
                    (a,b),(c,d),(e,f)=z[j-2*p],z[j-p],z[j]
                    area=abs((c-a)*(f-d)-(d-b)*(e-c))
                    must(0<area<=(e+f)*(c+d) and area%3**(k-2*p)==0)
                    k+=1
    must(direct(4,2,6)[0] == b"AB"*3)
    print("prefix periods 1..1849 excluded at 17/5 for both starts, mixed areas checked")


def predecessors(x,y,D=1):
    # (x/D,y/D) with the fixed denominator D, without guards.
    if y%3==0:
        yield x+y//3,y//3
    if (x-D)%3==0:
        yield (x-D)//3,y+(x-D)//3


def depth(x,y,D=1,stack=frozenset()):
    if (x,y) in stack or 2*x==-D or y==0:
        return float("inf")
    return 1+max((depth(u,v,D,stack|{(x,y)}) for u,v in predecessors(x,y,D)),default=-1)


def count_at_depth(x,y,j):
    if j==0:return 1
    return sum(count_at_depth(a,b,j-1) for a,b in predecessors(x,y))


def read_tsv(name):
    with (HERE/name).open() as f:
        return list(csv.DictReader(f,delimiter="\t"))


def rational_tests():
    rows=read_tsv("periodic.tsv")
    must([(int(row["period"]),int(row["delta"])) for row in rows]==
         [(p,d) for p in range(1,24) for d in (0,1)])
    finite=survivors=0
    for row in rows:
        p,d,s,c,n=(int(row[k]) for k in ("period","delta","stems","cutoff","count"))
        D=3**p-1
        possible={int(z) for z in row["allowed_r"].split(",")}
        must(len(possible)==n and s==2**p and c<=67)
        for r in possible:
            must(0<=r<=D)
            must(depth(-r,d*D-r,D)==float("inf"), (p,d,r))
            survivors+=1
        if p<=8:
            for r in range(D+1):
                if r in possible:continue
                must(depth(-r,d*D-r,D)<c,(p,d,r,c))
                finite+=1
    x,y,D=-119,-15,104
    for letter in b"AABBAAABA":
        if letter==65:x,y=x-y,3*y
        else:x,y=3*x+D,y-x
        must(y and 2*x!=-D)
    must((x,y)==(-119,-15) and depth(x,y,D)==float("inf"))
    print("periodic patterns verified",survivors,"surviving entries,",
          finite,"excluded values rechecked directly through period 8, rational cycle verified")


def depth_tests():
    rows=read_tsv("depth.tsv")
    P=max(int(row["trits"]) for row in rows)
    must([(int(row["delta"]),int(row["trits"])) for row in rows]==
         [(d,p) for d in (0,1) for p in range(1,P+1)])
    direct_count=0
    near=[]
    for row in rows:
        j,d,n,m,w=(int(row[k]) for k in ("trits","delta","stems","max_at_least_j","first_witness"))
        if w:
            must(depth(w,w+d)==m and 3**(j-1)<=w<3**j)
        table={}
        if row["near_t_depth"]!="-":
            for term in row["near_t_depth"].split(","):
                t,k=map(int,term.split(":"))
                must(depth(t,t+d)==k and 3**k < t**4)
                table[t]=k
                near.append((t,d,k))
        if j>1 and not table:
            must(m<4*(j-1))
        if j<=9:
            brute={};stems=0
            for t in range(max(3**(j-1),2),3**j):
                k=depth(t,t+d)
                direct_count+=1
                if k>=j:
                    brute[t]=k
                    stems+=count_at_depth(t,t+d,j)
                must(3**k<t**4)
            mm=max(brute.values(),default=0)
            ww=min((t for t,k in brute.items() if k==mm),default=0)
            must((mm,ww,stems)==(m,w,n))
            must({t:k for t,k in brute.items() if k>=4*(j-1)}==table)
    print("unrestricted integer inverse depths rechecked",direct_count,
          "near cases",near,"full C++ table through",P,"trits")


def arithmetic_checks():
    weight_checks()
    must(43**83 < 33**83 * 3**20)
    must(2**84 < 3**53)
    for start in o.SEEDS.values():
        u,v = direct(*start,64)[1]
        h = 33*max(u,v)+43*min(u,v)+109
        must(h**83 < 76**83*3**(20*64))
    saved=json.loads((HERE/"prefix26.json").read_text())
    penalty=[]
    for line in ("446","468"):
        record=saved[line]
        b=max(record["m"]["bits"],record["n"]["bits"])
        must(record["steps"]==2**26)
        penalty.append(20*record["steps"]-53*((83*(b+1)+83)//84))
    must(penalty==[265321478,265282629])
    cnt=0
    for a in range(1,7):
        for e in range(3):
            for r in range(3**a):
                if 2*r==e*(3**a-1):continue
                X=2*r-e*3**a
                for d in (0,1):
                    Y=X+2*d
                    must((X>=0 and Y>=1) or (X<=-2 and Y<=-1))
                    must(depth(X,Y,2)<=(a+2)*(6*a+15))
                    cnt+=1
    for d in (0,1):
        for q in range(2,2501):
            if q%3!=1+d:continue
            b=1
            while 3**b<=q:b+=1
            must(depth(-q-2*d,2*q,2)<=1+4*(b+2)+6*(b+2)**2)
            cnt+=1
    print("trit-bound checks",cnt,"extended depth offsets",penalty)


def main():
    o.check_snapshot()
    matrix_tests()
    path_tests()
    check_powers()
    rational_tests()
    depth_tests()
    arithmetic_checks()
    if "--million" in sys.argv:
        fn=HERE.parents[1]/"deciders/ternary/million.txt"
        seen=set()
        for line in fn.read_text().splitlines():
            if not line.startswith("{"):continue
            known=json.loads(line)
            seed=tuple(known["start"])
            if seed not in o.SEEDS.values():continue
            must(seed not in seen and known["updates"]==1_000_000)
            seen.add(seed)
            info,(m,n)=o.execute(seed,known["updates"])
            must(known["branch_sha256"]==info["word_sha256"])
            must(known["m_mod_1000000007"]==m%1000000007 and known["n_mod_1000000007"]==n%1000000007)
            must((known["m_bits"],known["n_bits"])==(m.bit_length(),n.bit_length()))
            print("matched shared direct prefix",known["start"],known["updates"])
        must(seen==set(o.SEEDS.values()))
    print("OK")


if __name__=="__main__":
    main()
