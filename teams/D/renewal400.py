"""Exact partial return map for snapshot line 400. See Safe400.lean.

A normal word is a tuple of B(width,value), S(k), Z(j). B is little-endian
d/e digits. S(k) = a^(2k+2) d, Z(j) = a^(2j), a = 01. Z(1) is the usual end.
A C epoch is (n,W) standing for C(a^n d W). No byte strings on the fast path.
"""
from dataclasses import dataclass
from typing import NamedTuple


class B(NamedTuple):
    width: int
    value: int


@dataclass(frozen=True)
class S:
    k: int


@dataclass(frozen=True)
class Z:
    j: int


END = (Z(1),)


def digits(m, v, w):
    """Prepend m low digits, combining adjacent blocks."""
    if not m:
        return w
    assert 0 <= v < (1 << m)
    if isinstance(w[0], B):
        j, u = w[0]
        return (B(j + m, u << m | v),) + w[1:]
    return (B(m, v),) + w


def high(m, w):
    return digits(m, (1 << m) - 1, w)


def full(k):
    return high(k, END)


def carry(w, count):
    """Ordinary carry g^count. A borrow through S(k) performs 2^k carries."""
    assert count >= 0
    out = []
    for pos, head in enumerate(w):
        if not count:
            return tuple(out) + w[pos:]
        if isinstance(head, B):
            m, v = head
            borrow, value = divmod(v - count, 1 << m)
            out.append(B(m, value))
            count = -borrow
        elif isinstance(head, S):
            out.append(head)
            count <<= head.k
        elif isinstance(head, Z):
            if head.j > 1:
                k = head.j - 2
                rest = (S(k),) + carry(full(k), (count - 1) << k)
                return tuple(out) + rest
            # From Z(1), exactly 2^m - 1 carries make e^m Z(1).
            m = (count + 1).bit_length() - 1
            rem = digits(m, (1 << (m + 1)) - 2 - count, END)
            if out and isinstance(out[-1], B):
                rem = digits(*out.pop(), rem)
            return tuple(out) + rem
        else:
            raise ValueError(head)
    raise ValueError("Missing end marker")


def drop(w, m):
    """Remove m leading digits of the first block."""
    j, u = w[0]
    return digits(j - m, u >> m, w[1:])


def drop_high(w):
    if not isinstance(w[0], B):
        return 0, w
    m, v = w[0]
    count = min(m, (v ^ (v + 1)).bit_length() - 1)
    return count, drop(w, count)


class Mixed(NamedTuple):
    width: int
    value: int
    bit: int
    rest: tuple


def mark(bit, w, count):
    """g^count(bit W), canonicalized by moving the bit across leading e's."""
    width = value = 0
    while True:
        size, w = drop_high(w)
        if size:
            rem, v = divmod(((1 << size) - 2 + bit) - count, 1 << size)
            value |= v << width
            width += size
            count = -rem
            bit = 1
        if count <= bit:
            return Mixed(width, value, bit - count, w)
        if isinstance(w[0], S):
            flips = (count + 1 - bit) // 2
            return Mixed(width, value, (count + bit) % 2, carry(w, flips))
        count -= bit + 1
        bit, w = 1, carry(w, 1)


def clear(n, w):
    """Apply safeEra followed by as many safeBlock steps as necessary."""
    power = n // 2 + 2 - n % 2
    n = 2 * (n // 2) + 4
    while True:
        h = w[0]
        count = 1 << power
        if isinstance(h, S):
            w = carry(w[1:], count << h.k)
            k = h.k
        elif isinstance(h, Z) and h.j > 1:
            k = h.j - 2
            w = carry(full(k), (count - 1) << k)
        else:
            if isinstance(h, Z):
                return n, mark(1, END, count - 1)
            if h.value & 1:
                return n, mark(0, drop(w, 1), count - 1)
            return n, mark(1, carry(drop(w, 1), 1), count - 1)
        n += 2 * k + 5
        power = k + 1


def prepend_pairs(k, w):
    """Prepend a^(2k) to a word beginning with d, S, or Z."""
    assert k > 0
    h = w[0]
    if isinstance(h, B):
        assert not h.value & 1
        return (S(k - 1),) + drop(w, 1)
    if isinstance(h, S):
        return (S(h.k + k),) + w[1:]
    return (Z(h.j + k),)


def pair_step(w):
    """On a Pair, f returns C with this word."""
    h = w[0]
    if isinstance(h, S):
        return (h,) + carry(w[1:], 1 << h.k)
    assert isinstance(h, Z) and h.j >= 2
    k = h.j - 2
    return (S(k),) + full(k)


def contact(mixed):
    """Successful shifted carries j, then stop with f(a0W_j) = C(p)."""
    m, v, bit, w = mixed
    if v + 1 == 1 << m:
        j = v
    else:
        if not bit:
            count, w = drop_high(carry(w, 1))
            m += count
        bit = 1 - bit
        j = (1 << m) + v
    p = prepend_pairs(1, w)
    if bit:
        p = pair_step(p)
    if m:
        p = prepend_pairs(m, p)
    return j, p


def lows(w, count):
    """A run of zeros in Fold. Scan the aligned word, prefixing aa."""
    head = w[0]
    if isinstance(head, B):
        assert head.value & 1
        w = (S(0),) + drop(w, 1)
        count -= 1
    elif isinstance(head, Z):
        w = prepend_pairs(1, pair_step(w))
        count -= 1
    k = w[0].k
    return (S(k + count),) + carry(w[1:], ((1 << count) - 1) << k)


def fold(p, j, k):
    """Read k binary digits of j, least significant first."""
    assert 0 <= j < 1 << k
    while k:
        if j & 1:
            m = (j ^ (j + 1)).bit_length() - 1
            p = high(m, p)
        else:
            m = (j & -j).bit_length() - 1 if j else k
            p = lows(p, m)
        k -= m
        j >>= m
    return p


class Late(Exception):
    """An actual open branch. A late collision is not a halt."""


def reset(n, mixed):
    """Apply the first-batch renewal theorem, if its hypothesis holds."""
    k = (n + 1) // 2
    j, p = contact(mixed)
    if j >= 1 << k:
        raise Late(n, mixed, j, p)
    w = fold(p, j, k + 1)  # the last zero supplies the extra aa of the C exit
    if n % 2:
        w = pair_step(w)
    return 2 * w[0].k + 2, w[1:]


def epoch(n, w):
    return reset(*clear(n, w))


def encode(w):
    words = []
    for h in w:
        if isinstance(h, B):
            words.append(''.join('1111' if (h.value >> i) & 1 else '0111'
                                 for i in range(h.width)))
        elif isinstance(h, S):
            words.append('01' * (2 * h.k + 2) + '0111')
        else:
            words.append('0101' * h.j)
    return ''.join(words)


def active(n, w):
    return 'C', '01' * n + '0111' + encode(w)


def shifted(n, mixed):
    m, v, bit, w = mixed
    return 'C', '01' * n + '0111' + encode((B(m, v),)) + str(bit) + encode(w)


def potential(w):
    """The additive value on normal suffixes from the proof."""
    assert isinstance(w[-1], Z) and w[-1].j >= 1
    x = int(w[-1].j == 1)
    for h in reversed(w[:-1]):
        if isinstance(h, B):
            assert h.width > 0 and 0 <= h.value < (1 << h.width)
            x = ((x + 1) << h.width) - 1 - h.value
        else:
            assert isinstance(h, S) and h.k >= 0
            x >>= h.k
    return x


def marked_value(mixed):
    m, v, bit, w = mixed
    return ((2 * potential(w) + 2 - bit) << m) - 1 - v


def invariant(n, w):
    """Only for canonical blocks. Adjacent runs of digits must be combined."""
    if n < 2 or n % 2:
        return False
    b = 1 << (n // 2 - 1)
    x = potential(w)
    if not b - 1 <= x < 3 * b:
        return False
    return x != 0 or not isinstance(w[0], B) or w[0].width <= 2


def checked_epoch(n, w):
    """Check the proof's numerical bounds on one finite example."""
    assert invariant(n, w)
    m, u = clear(n, w)
    f = marked_value(u)
    budget = 1 << ((m + 1) // 2)
    assert potential(u.rest) > 0
    assert f >= 8 and 8 * f < 11 * budget
    assert 2 * f <= budget or (not m % 2 and 9 * budget <= 8 * (f + 1))
    j, p = contact(u)
    r = 1 << ((j + 1).bit_length() - 1)
    assert (f + j + 1) % r == 0 and 3 * r < 2 * f
    assert 4 * potential(p) * r * r <= f + j + 1 + 3 * r
    assert 8 * j <= 7 * budget
    result = reset(m, u)
    assert invariant(*result)
    return result


# At raw time 2727 the head is at cell -15 in C.
SEED = (8, (S(1), B(4, 0), Z(1)))


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cycles", type=int, nargs="?", default=100)
    args = parser.parse_args()
    if not __debug__:
        parser.error("checks require normal Python mode")
    if args.cycles < 0:
        parser.error("negative cycle count")
    state = SEED
    for index in range(args.cycles):
        state = checked_epoch(*state)
    n, w = state
    print(f"Checked {args.cycles} cycles. Final n = {n}, {len(w)} compressed blocks.")
