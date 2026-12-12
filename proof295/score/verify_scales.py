#!/usr/bin/env python3
"""Cross-check the published scales using only integer arithmetic.

The binary length and exact queue path are proved separately in Lean.
Here we check the numerical transcription, the decimal conversion,
and the line 125 leading-bit rounding margins.
"""
import json
import re
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(50000)
ROOT = Path(__file__).resolve().parents[2]


def literal(path, name):
    src = path.read_text()
    m = re.search(rf"^\s*(?:private )?def {name} : (?:Int|Nat) := (0x[0-9a-fA-F]+|[0-9]+)\s*$",
                  src, re.MULTILINE)
    if not m:
        raise ValueError(f"Missing numeral {name} in {path.name}")
    return int(m[1], 0)


def below_ratio(a, b, steps):
    """Downward rounding, independent of the candidate generator.

    The returned integer j satisfies 2^j <= (a/b)^(2^steps).
    The discarded remainder can only decrease the result.
    """
    assert 0 < b <= a < 2*b
    bits = steps + 128
    x = (a << bits) // b
    j = 0
    for _ in range(steps):
        x = (x*x) >> bits
        j *= 2
        if x >= 2 << bits:
            x >>= 1
            j += 1
    return j


def verify(which):
    folder = ROOT / f'proof{which}/score'
    raw = json.loads((folder / "scales.json").read_text())
    data = ROOT / "teams/G/gscore/Prefix.lean" if which == 295 else folder / "Data125.lean"
    geom = ROOT / f"review/orbit{which}/Geo295.lean"
    arith = folder / f"DecimalCert{which}.lean"
    e = literal(data, "hitExponent")
    n = literal(data, "hitLevel")
    r = e + (4605 if which == 295 else 30714)
    T = literal(arith, "decimalLength")
    assert raw == dict(line=which, post_anchor_exponent=str(e),
                       binary_length_of_binary_length=str(r),
                       decimal_length_of_decimal_length=str(T))
    P, M, C, q = [literal(geom,k) for k in ("P", "M", "C", "q")]
    p = P.bit_length()-1
    assert 1 << p == P and p == (2240 if which == 295 else 26880)
    lo = 3*P + below_ratio(10,8,p)
    hi = 4*P - below_ratio(16,10,p)
    assert hi == lo+1 and lo == literal(arith, "logTen")
    assert hi*T <= (r+int(which==125))*P
    assert (r+2)*P <= lo*(T+1)
    if which == 295:
        a, b, width, x, y = 925, 928, 4603, 1515, 1516
    else:
        a, b, width, x, y = 461, 462, 30714, 1480, 1481
    assert a*P < 1000*((n-1)*M-C-e*P) < b*P
    assert x << width <= 1000*q <= y << width
    if which == 125:
        live = 4+2*20480+18-2-2*10252
        assert live == 20476
        weight = (2*20480+live+2-18-4)//2
        assert weight == 30708
        charge0 = 16*(12+4+100)+2*(4*8+12*4+26*2+49)
        toll = 8*16+32*(91+4*26559)
        bound = (charge0 + toll*(2*20480-weight)) << weight
        budget = 64*(bound + 1024*q)
        assert budget <= 1 << (live+10274)
        leading = q >> 10276
        assert leading.bit_length() == 20439
        assert (q-(1<<10274)) >> 10276 == leading == (q+(1<<10274)) >> 10276
        assert int((folder/"leading125.hex").read_text(),16) == leading
    print(f"line {which}: all numeral and conversion checks passed, "
          f"{len(str(r))} binary-scale digits, {len(str(T))} decimal-scale digits",
          flush=True)


if __name__ == "__main__":
    verify(295)
    verify(125)
