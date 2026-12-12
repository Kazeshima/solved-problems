"""Check the rank-one examples in Section 6 by direct rational products."""

from fractions import Fraction as Q
from itertools import product

from check_suranyi import multiply, power, tr


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def projection(u, v, scale=1):
    return tuple(Q(scale) * n / (u * u + v * v) for n in (u * u, u * v, v * u, v * v))


def direct(r, s, t, k):
    mats = [(1, 0, 0, r), projection(1, t), projection(s, 1, r)]
    return sum(
        tr(multiply(multiply(power(a, k), sub(a, b)), sub(a, c)))
        for a, b, c in zip(mats, mats[1:] + mats[:1], mats[2:] + mats[:2])
    )


def closed(r, s, t, k):
    return (
        (2 - 2 * r + r**2) * t**2
        + (r**2 + r**k) * s * t
        + r**k * (1 - 2 * r + 2 * r**2) * s**2
        + 2 * (1 - r) * (1 - r ** (k + 1)) * s**2 * t**2
    ) / ((1 + s**2) * (1 + t**2))


def main():
    for r, s, t, k in product(
        (Q(1, 8), Q(4, 9), Q(31, 32)),
        (Q(1, 2), Q(-13, 7), Q(2)),
        (Q(-1, 512), Q(-7, 5), Q(1, 7)),
        range(1, 9),
    ):
        assert direct(r, s, t, k) == closed(r, s, t, k)

    r, s, t = Q(1, 8), Q(1, 2), Q(-1, 512)
    for k in range(1, 101):
        f = direct(r, s, t, k)
        assert f * (1 + s**2) * (1 + t**2) == (-230 + 6520825 * r**k) / 33554432
        assert (f < 0) == (k >= 5)
    print("Rational 2 by 2 trace formula checked. F_5 =", direct(r, s, t, 5))


if __name__ == "__main__":
    main()
