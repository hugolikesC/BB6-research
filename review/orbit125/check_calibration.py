"""Independent integer check of each concrete Horner and squaring bound in Start295."""
from pathlib import Path
import re
import sys

sys.set_int_max_str_digits(50000)
src = Path("Geo295.lean").read_text() + Path("Start295.lean").read_text()


def read_literal(name):
    return int(re.search(rf"def {name} : (?:Int|Nat) := (\d+)", src)[1])


def fibonacci(n):
    """Return F_n, F_{n+1} by doubling."""
    a, b = 0, 1
    for i in bin(n)[2:]:
        a, b = a * (2 * b - a), a * a + b * b
        if i == '1':
            a, b = b, a + b
    return a, b


bits = 27392
D = 1 << bits
depth = 192
P, M, A, D3, D7, L, q, r, last = map(read_literal, "P M A D3 D7 L q r last".split())
d = 1 << 26981


def enclosure(n, upper):
    assert 0 < depth <= n
    if upper:
        assert 2 * n <= D
    x = 2 * D if upper else D
    for j in range(depth, 0, -1):
        x = D + (((n + 1 - j) * x) >> bits) // j + upper
    for _ in range(depth):
        x = ((x * x) >> bits) + upper
    return x


def check(name, a, b, l=None, u=None):
    L1, H1 = read_literal(name + "L"), read_literal(name + "H")
    low, high = enclosure(L1, True), enclosure(H1, False)
    assert low * b <= a * D <= high * b, name
    if l is not None:
        assert read_literal("twoH") * l <= L1 * P
        assert H1 * P <= read_literal("twoL") * u
    print(name, "OK", flush=True)


check("two", 2, 1)
check("r", r, d, M, M + 1)
check("s", r + 1, d, M, M + 1)
check("q", q, 1, L, L + 1)
check("three", 3, 1, D3, D3 + 1)
check("seven", 7, 1, D7, D7 + 1)
N = 20000
f, g = fibonacci(N)
for j, shift in enumerate([-A, -A - M, -A + M, -A + M + P, 2 * M, last]):
    F, G = fibonacci(N + j)
    x, y = (F - f, G - g) if j else (F, G)
    assert x * r <= y * d <= x * (r + 1)
    z = N * M + shift
    check(f"start{j}", x, 1, z - 100000, z + 100000)
