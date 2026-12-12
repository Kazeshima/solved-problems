"""Produce positive definite integer witnesses for the signed cubic comparison.

    python examples.py 3 3
    python examples.py 6 4 --negative --matrices

Use only the Python standard library. The printed coefficients are integers.
"""

import argparse
import json


def add(*matrices):
    return [[sum(entries) for entries in zip(*rows)] for rows in zip(*matrices)]


def scale(b, a):
    return [[b * x for x in row] for row in a]


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def ray(c, *v):
    return [[c * x * y for x in v] for y in v]


def cubic(abc):
    squares = [multiply(a, a) for a in abc]
    s = add(*abc)
    t = add(*squares)
    u = add(*(multiply(a, b) for a, b in zip(abc, squares)))
    left = add(scale(12, u), scale(2, multiply(multiply(s, s), s)))
    right = scale(5, add(multiply(s, t), multiply(t, s)))
    return left, right


def coefficient(a, k):
    """Newton identities for the coefficient of z^k in det(I + z a)."""
    coeff = [1]
    traces = []
    power = identity(len(a))
    for j in range(1, k + 1):
        power = multiply(power, a)
        tr = sum(row[i] for i, row in enumerate(power))
        traces.append(tr if j % 2 else -tr)
        value, rem = divmod(sum(x * y for x, y in zip(traces, reversed(coeff))), j)
        if rem:
            raise ArithmeticError("Nonintegral Newton coefficient")
        coeff.append(value)
    return coeff[-1]


def small():
    i = identity(3)
    return [add(i, q) for q in (
        ray(10**8, 1, 0, 0), ray(10**4, 1, 1, 0), ray(1, 1, 6, 1)
    )]


def block(k, sign):
    """Integral multiples of the rays from the proof, with t = 10^-7."""
    m = 10**7
    if k == 2 and sign == -1:
        return [ray(m, 1, 0), ray(1, 1, 1), ray(0, 0, 0)]
    if k == 3 and sign in (-1, 1):
        return [ray(m*m, 1, 0, 0), ray(m, 1, 1, 0), ray(1, 1, 1 + 5*sign, 1)]
    if k == 4 and sign == -1:
        return [
            add(ray(m**3, 1, 0, 0, 0), ray(1, 0, 7, 94, 1)),
            add(ray(m*m, 1, 1, 0, 0), ray(1, 1, -1, 0, 1)),
            ray(m, 1, 6, 1, 0),
        ]
    raise ValueError("Invalid block")


def parts(k, sign):
    """A signed partition of k into sizes 2, 3 and 4."""
    while k > 4:
        yield 2, -1
        k -= 2
        sign = -sign
    if k == 4 and sign == 1:
        yield 2, -1
        yield 2, -1
    else:
        yield k, sign


def witness(n, k, sign=1):
    """Return integer PD inputs and the two integers e_k(L), e_k(R).

    For sign +1, require 3 <= k <= n. For sign -1, allow k = 2 as well.
    The inequality certified by this routine is sign * e_k(R) > e_k(L).
    """
    if not (2 <= k <= n) or sign not in (-1, 1) or (k == 2 and sign == 1):
        raise ValueError("Require 3 <= k <= n, or 2 <= k <= n for sign -1")
    if n == k == 3 and sign == 1:
        abc = small()
        left, right = (coefficient(a, k) for a in cubic(abc))
        if not right > left > 0:
            raise ArithmeticError("Invalid three-dimensional fixture")
        return abc, left, right

    # Start with zeros on the extra n-k coordinates. Every block is PSD.
    data = [scale(0, identity(n)) for _ in range(3)]
    start = 0
    for size, orient in parts(k, sign):
        triple = block(size, orient)
        p, q = (coefficient(a, size) for a in cubic(triple))
        if not orient * q > p > 0:
            raise ArithmeticError("Invalid determinant sign or magnitude")
        for a, b in zip(data, triple):
            for i, row in enumerate(b):
                a[start+i][start:start+size] = row
        start += size

    # The leading coefficient of sign * e_k(R) - e_k(L), as a polynomial
    # in the common multiplier, is positive by the checked block products.
    unit = identity(n)
    multiplier = 1
    while True:
        abc = [add(unit, scale(multiplier, a)) for a in data]
        left, right = (coefficient(a, k) for a in cubic(abc))
        if sign * right > left > 0:
            return abc, left, right
        multiplier *= 1000


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("--negative", action="store_true")
    parser.add_argument("--matrices", action="store_true")
    args = parser.parse_args()
    sign = -1 if args.negative else 1
    abc, left, right = witness(args.n, args.k, sign)
    record = dict(n=args.n, k=args.k, sign=sign, left=left, right=right)
    if args.matrices:
        record.update(zip("ABC", abc))
    print(json.dumps(record, indent=2))
