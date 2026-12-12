"""An exact, partial displacement sweep for line 144 of the 515 list.

Run python3 accelerate144.py 14 to process fourteen shifts. The stack is
written outermost first, the reverse of its Lean list representation.
All arithmetic is integral. A missing decrement or an unsupported exit
is a limitation of the algorithm and gives no halting verdict.

The underlying table is 1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD.
See Shift144.md for the return rules and proof references.
"""

from dataclasses import dataclass
import sys

X, Y, Z = "1111", "0001", "0000"


class Blocked(Exception):
    """The sufficient conditions for this sweep have run out."""


def trailing(value):
    """Number of trailing binary zeros in a positive integer."""
    assert value > 0
    return (value & -value).bit_length() - 1


def runs(value, width):
    """Low bits first. Positive run lengths denote 1 and negative denote 0."""
    while width:
        one = value & 1
        length = min(width, trailing(value + one)) if value else width
        yield length if one else -length
        value >>= length
        width -= length


def append(stack, count):
    """Positive terms stand for P runs, negative terms for Q runs."""
    if not count:
        return
    if stack and (stack[-1] > 0) == (count > 0):
        stack[-1] += count
    else:
        stack.append(count)


def capacities(stack):
    """Numbers ca and ce in Stack144.lean."""
    a = e = 0
    for term in stack:
        if term < 0:
            a >>= -term
            e <<= -term
        else:
            a = ((a + 1) << (term // 2)) - 1
            e = ((e + 1) << (term // 2)) - 1
            if term % 2:
                a, e = 2 * e + 1, a
    return a, e


def decrement(stack, count, side):
    """Apply DecJ or DecE count times in place.

    The J side leaves a trailing P in place and switches to E.
    On a trailing Q it doubles the count and recurses on the prefix.
    The E side reads PP and Q as binary 1 and 0 respectively. A QP
    boundary switches it to J. Save the emitted frames while moving
    left, then put them back in reverse order.
    """
    assert count >= 0 and side in ("J", "E")
    post = []
    while count:
        if not stack:
            raise Blocked("insufficient stack capacity")
        x = stack.pop()
        if side == "J":
            if x < 0:
                count <<= -x
                append(post, x)
            else:
                append(stack, x - 1)
                append(post, 1)
                side = "E"
        elif x < 0:
            length = -x if count == 1 else min(-x, count.bit_length())
            append(stack, x + length)
            if count == 1:
                append(post, 2 * length)
            else:
                low = (-count) & ((1 << length) - 1)
                for d in runs(low, length):
                    append(post, 2 * d if d > 0 else d)
                count = ((count - 1) >> length) + 1
        elif x >= 2:
            length = min(x // 2, count.bit_length())
            append(stack, x - 2 * length)
            low = (~count) & ((1 << length) - 1)
            for d in runs(low, length):
                append(post, 2 * d if d > 0 else d)
            count >>= length
        else:
            if not stack:
                raise Blocked("insufficient stack capacity")
            assert stack[-1] < 0
            stack[-1] += 1
            if not stack[-1]:
                stack.pop()
            append(post, 1)
            append(post, -1)
            side = "J"
    for x in reversed(post):
        append(stack, x)


def ordinary(stack, length):
    """Repeat K -> J(K) Q. Crossing Q doubles the pending decrements."""
    if length:
        decrement(stack, (1 << length) - 1, "J")
        append(stack, -length)


@dataclass
class Word:
    # The complete checkpoint begins with 4*h+2 ones.
    # A block (n, v, k) is n low-first digits of v followed by S_k.
    # The final block has k=None. A tag is one more trailing 1.
    h: int
    blocks: list
    tag: bool

    def length(self):
        return 4 * self.h + 2 + int(self.tag) + sum(
            4 * (n + (k + 2 if k is not None else 0)) for n, _, k in self.blocks)

    def value(self):
        a = 0
        for n, v, k in reversed(self.blocks):
            if k is not None:
                a >>= k
            a = (a << n) + v
        return a

    def bits(self):
        parts = ["1" * (4 * self.h + 2)]
        for n, v, k in self.blocks:
            for d in runs(v, n):
                parts.append(Y * d if d > 0 else Z * (-d))
            if k is not None:
                parts.append(Y + X * (k + 1))
        if self.tag:
            parts.append("1")
        return "".join(parts)


@dataclass
class Exit:
    stack: list
    # A zero row denotes C(Y) or C(Y1). A positive row denotes
    # E(1 X^row Y) or, for a tagged exit, E(1 X^row 1).
    row: int
    tag: bool


def sweep(word):
    """Move the displaced bit to the end or raise Blocked."""
    assert word.h >= 1 and word.blocks and word.blocks[-1][2] is None
    stack = [2 * word.h - 1]
    bit = 1
    value = 0
    for index, (length, digits, k) in enumerate(word.blocks):
        assert length >= 0 and 0 <= digits < (1 << length)
        assert (k is None) == (index == len(word.blocks) - 1)
        value += digits
        if k is None:
            # A tagged end may have explicit zero digits in front of it.
            length = max(length, value.bit_length()) if word.tag else value.bit_length()
        consumed = False
        while length:
            # With incoming 1 the next high digit causes overflow.
            # With incoming 0 it is the second high digit.
            mask = value if bit else value & (value - 1)
            j = min(length, trailing(mask)) if mask else length
            if j:
                ordinary(stack, j)
                if value and trailing(value) < j:
                    bit = 1
                value >>= j
                length -= j
                if not length:
                    break
            assert bit and value & 1
            if length == 1 and k is None and word.tag:
                return Exit(stack, 2, True)
            decrement(stack, 1, "E")
            append(stack, 4)
            if length >= 2:
                bit = (value >> 1) & 1
                value >>= 2
                length -= 2
            else:
                # The second digit is the leading Y of a separator,
                # or the implicit zero digit at a blank end.
                value >>= 1
                consumed = True
                bit = int(k is not None)
                break
        if k is not None:
            if not consumed:
                ordinary(stack, 1)
                value += bit
            append(stack, 2 * k + 2)
            value <<= k
            bit = 1
    assert value == 0
    if word.tag:
        return Exit(stack, 1 if bit else 2, False)
    return Exit(stack, 0, bool(bit))


def segments(exit_state):
    """Encode the pending frames as runs separated by Q on an A answer."""
    stack = exit_state.stack.copy()
    if exit_state.row:
        if stack[0] < 0:
            raise Blocked("the outer frame yields a carry answer")
        # A row in A gains one row level with no further increment.
        stack[0] -= 1
        if not stack[0]:
            stack.pop(0)
        stack.insert(0, -1)
    elif stack[0] > 0:
        # A row in E gains a level with one more batch of increments.
        stack[0] += 2
    else:
        stack.insert(0, 2)

    at_a = False
    width = value = zeros = 0
    for term in stack:
        if term < 0:
            if at_a:
                zeros -= term
            else:
                value <<= -term
                width -= term
            continue
        if at_a:
            if zeros:
                yield width, value, zeros
                width = value = zeros = 0
            term -= 1
        at_a = bool(term % 2)
        n = (term + 1) // 2
        width += n
        value = ((value + 1) << n) - 1
    assert at_a == (exit_state.row == 0)
    yield width + exit_state.row, value, zeros


def fold(exit_state):
    """Return to a 4h+2 checkpoint after one or two complete epochs."""
    it = iter(segments(exit_state))
    h, bits, zeros = next(it)
    value = 0
    blocks = []
    for width, other, count in it:
        assert zeros and bits & 1
        value += bits >> 1
        n = zeros - 1
        blocks.append((n, value & ((1 << n) - 1), width - 1))
        value = (value >> n) << (width - 1)
        bits, zeros = other, count
    if not exit_state.row:
        value += (bits >> 1) + (1 << zeros)
    else:
        value += (bits << (exit_state.row - 1)) + (not exit_state.tag)
    blocks.append((value.bit_length(), value, None))
    return Word(h, blocks, exit_state.tag)


# Epoch 0 begins 9 raw transitions after the blank start. Epoch 8
# starts at step 1,828,818 with the head at -22. Test in test144.py.
def seed():
    return Word(5, [(0, 0, 6), (0, 0, 6), (15, 0b110011110110110, None)], True)


def advance(count):
    epoch, word = 8, seed()
    print("epoch  bits  h  blocks  tag  value")
    for i in range(count + 1):
        print(epoch, word.length(), word.h, len(word.blocks), int(word.tag),
              word.value(), flush=True)
        if i == count:
            break
        exit_state = sweep(word)
        word = fold(exit_state)
        epoch += 1 if exit_state.row else 2
    return epoch, word


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    if steps < 0:
        raise SystemExit("Expected a nonnegative number of shifts.")
    try:
        advance(steps)
    except Blocked as problem:
        raise SystemExit(f"Sweep stopped without a halting verdict ({problem}).")
