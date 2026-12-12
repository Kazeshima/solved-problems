"""Exhaust every level of Theorem 3 for 1 <= M <= 3, including the size formula."""

from itertools import combinations
from math import comb


def gaps(length, ones):
    for positions in combinations(range(length), ones):
        endpoints = (-1, *positions, length)
        yield tuple(b - a - 1 for a, b in zip(endpoints, endpoints[1:]))


def verify(m, r):
    length = 2 * m * (m + 1)
    q = m + r
    target = (m + length - q * (m + 1),) + (m,) * q

    def keep(b):
        return any(x > y for x, y in zip(b, target)) or sum(
            x < y for x, y in zip(b, target)
        ) == r

    bases = {b for b in gaps(length, q) if keep(b)}
    expected = comb(length, q) - comb(m + q, q) + comb(q + 1, r) * comb(m - 1, r - 1)
    if not bases or len(bases) != expected:
        raise AssertionError((m, r, len(bases), expected))

    # All outputs at this level have q ones and length L+M. Check that the
    # one-slot outputs exhaust this entire set, except possibly the target.
    one_slot = set()
    for b in bases:
        for i in range(len(b)):
            one_slot.add(b[:i] + (b[i] + m,) + b[i + 1:])
    if len(one_slot) != comb(length + m, q) - (r > 1):
        raise AssertionError((m, r, "unexpected size of one-slot language"))
    if (target in one_slot) != (r == 1):
        raise AssertionError((m, r, "incorrect one-slot status of target"))

    # Search all bases, making no assumption about which deletion is optimal.
    minimum = min(
        sum(x != y for x, y in zip(b, target))
        for b in bases
        if all(x <= y for x, y in zip(b, target))
    )
    if minimum != r:
        raise AssertionError((m, r, minimum))
    print(f"M={m}, r={r}: {len(bases)} bases, {len(one_slot)} one-slot outputs, target degree {minimum}")


if __name__ == "__main__":
    for m in range(1, 4):
        for r in range(1, m + 1):
            verify(m, r)
