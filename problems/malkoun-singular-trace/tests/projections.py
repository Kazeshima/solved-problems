"""Exact projection tests and a two-dimensional obstruction to a stronger claim."""
from itertools import product
from math import lcm
from random import Random


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def scale(c, x):
    return [[c*a for a in row] for row in x]


def add(*matrices):
    return [[sum(col) for col in zip(*rows)] for rows in zip(*matrices)]


def transpose(x):
    return list(map(list, zip(*x)))


def mul(x, y):
    yt = transpose(y)
    return [[sum(a*b for a, b in zip(row, col)) for col in yt] for row in x]


def trace(x):
    return sum(row[i] for i, row in enumerate(x))


def elementary(x):
    """Newton's identities on a positive matrix, without diagonalizing."""
    n = len(x)
    traces = [0]
    values = [1]
    power = eye(n)
    for k in range(1, n+1):
        power = mul(power, x)
        traces.append(trace(power))
        z = sum((-1)**(j-1)*traces[j]*values[k-j] for j in range(1, k+1))
        q, r = divmod(z, k)
        assert not r and q >= 0
        values.append(q)
    return values


def inputs(triple):
    s = add(*triple)
    t = add(*(mul(x, x) for x in triple))
    u = add(*(mul(mul(x, x), x) for x in triple))
    return add(scale(6, u), mul(s, mul(s, s))), scale(5, mul(s, t))


def frame(rng, n, r):
    # The first r columns of an integer multiple of an orthogonal matrix.
    q = eye(n)
    for _ in range(2):
        v = [rng.randrange(-2, 3) for _ in range(n)]
        if not any(v):
            v[0] = 1
        z = sum(t*t for t in v)
        h = [[int(i == j)*z - 2*a*b for j, b in enumerate(v)] for i, a in enumerate(v)]
        q = mul(h, q)
    den = sum(t*t for t in q[0])
    assert mul(q, transpose(q)) == scale(den, eye(n))
    if r == 0:
        return scale(0, eye(n)), 1
    v = [row[:r] for row in q]
    return mul(v, transpose(v)), den


def check(rng, n, ranks):
    pp, ds = zip(*(frame(rng, n, r) for r in ranks))
    d = lcm(*ds)
    triple = [scale(d//z, x) for x, z in zip(pp, ds)]
    assert all(mul(x, x) == scale(d, x) for x in triple)
    f, g = inputs(triple)
    assert f == transpose(f) and g == transpose(g)
    assert mul(f, g) == mul(g, f)
    lf, rg = elementary(f), elementary(g)
    assert all(x >= y for x, y in zip(lf, rg))
    assert (lf[1] == rg[1]) == (f == g)
    return any(mul(x, y) != mul(y, x) for x, y in product(triple, repeat=2))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    rng = Random(492315)
    count = mixed = orders = 0
    for n in range(1, 10):
        cases = product(range(n+1), repeat=3) if n < 6 else (
            tuple(rng.randrange(n+1) for _ in range(3)) for _ in range(48))
        for ranks in cases:
            mixed += check(rng, n, ranks)
            count += 1
            orders += n
    print(f'{count} projection triples, {mixed} noncommuting, {orders} order checks')
    a = [[1, 1], [1, 2]]
    b = [[1, -1], [-1, 2]]
    c = [[5, 0], [0, 3]]
    assert add(a, b, c) == scale(7, eye(2))
    assert all(x[0][0] > 0 and x[0][0]*x[1][1] > x[0][1]**2 for x in (a, b, c))
    f, g = inputs([a, b, c])
    assert f == [[1153, 0], [0, 661]] and g == [[1015, 0], [0, 665]]
    print('Positive definite example, smaller singular values 661 < 665')


if __name__ == "__main__":
    main()
