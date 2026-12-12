"""A small checker of the split-buffer certificate, independent of synthesis."""
from pathlib import Path
import json

FIRST = '1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD'
SECOND = '1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---'
IMAGE = 'DABFCE'  # states of SECOND as states of FIRST after reflection


def need(condition, text):
    if not condition:
        raise ValueError(text)


def piece(word, pos, state, length, table=FIRST):
    """Check every transition of one proposed finite word path."""
    need(0 <= length <= 128, 'invalid segment clock')
    tape = bytearray(word, 'ascii')
    low = pos
    for _ in range(length):
        need(0 <= pos < len(tape), 'unproved exterior read')
        low = min(low, pos)
        i = 7*(ord(state)-65) + 3*(tape[pos]-48)
        instruction = table[i:i+3]
        need(instruction!='---', 'unexpected halt')
        tape[pos] = ord(instruction[0])
        pos += 1 if instruction[1]=='R' else -1
        state = instruction[2]
    return tape.decode('ascii'), pos, state, low


def binary(x):
    return bool(x) and set(x) <= {'0','1'}


def digits(z, o):
    need(binary(z) and binary(o) and len(z)==len(o)
         and sum(i!=j for i,j in zip(z,o))==1, 'bad digit pair')


def left(row, table=FIRST, inward="A"):
    z, o, g, u, j, low, d0, d1, d2, d3, d4 = row
    digits(z, o)
    d = len(z)
    need(binary(g) and 0 <= j <= u <= len(g), 'buffer lengths')
    r, p, back, _ = piece(g, len(g)-1, inward, d0, table)
    need(p==-1, 'guard did not drain to the left')
    a, w = r[:u], r[u:]
    r, p, q, _ = piece(o+a, d-1, back, d1, table)
    need((r[:u],p,q)==(a,-1,back), 'backward step')
    x = r[u:]
    r, p, q, top = piece(z+a, d-1, back, d2, table)
    need((r[:d],p,top)==(o,d+j,low) and 0<=low<d, 'turn')
    v = r[d:]
    need(piece(v+x,j,q,d3,table)[:3]==(z+v,d+j,q), 'forward step')
    need(piece(v+w,j,q,d4,table)[:3]==(g,len(g),'A'), 'restoration')


def right(rows, table=FIRST, inward="A"):
    digits(*rows[0][:2])
    words = []
    for i,row in enumerate(rows):
        if i:
            x, f, r = row
            z = x
        else:
            z, x, t, f, r = row
            need(piece(z,0,'A',t,table)[:3]==(x,-1,inward), 'no stop digit')
            words.append(z)
        need(binary(x), 'not a binary code')
        words.append(x)
        y, p, q, _ = piece(x,0,'A',f,table)
        need((p,q)==(len(x),'A'), 'rightward crossing')
        need(piece(y,len(y)-1,inward,r,table)[:3]==(z,-1,inward), 'leftward crossing')
    for i,x in enumerate(words):
        need(all(not y.startswith(x) for j,y in enumerate(words) if i!=j), 'ambiguous code')


def check(doc):
    need(doc['table']==FIRST and doc['left'] and doc['right'], 'wrong machine or no rules')
    for row in doc['left']:
        left(row)
    right(doc['right'])
    for i,state in enumerate(IMAGE):
        for b in (0,1):
            j = 7*i+3*b
            k = 7*(ord(state)-65)+3*b
            x = SECOND[j:j+3]
            if x!='---':
                x = x[0]+('R' if x[1]=='L' else 'L')+IMAGE[ord(x[2])-65]
            need(x==FIRST[k:k+3], 'bad state translation')
    return doc


def read():
    return check(json.loads(Path(__file__).with_name('rules.json').read_text()))


if __name__ == '__main__':
    cert = read()
    print('Verified', len(cert['left']), 'left and', len(cert['right']),
          'right modules and all twelve entries under reflection.')
