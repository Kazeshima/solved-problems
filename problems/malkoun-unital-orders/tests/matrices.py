"""Independent exact tests for singular and nonsingular central sums.

The examples are real symmetric. The Lean results allow complex entries.
All matrices, traces, and coefficient comparisons here use integers.
"""
from random import Random


def mat(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def add(*xs):
    return mat(len(xs[0]), lambda i, j: sum(a[i][j] for a in xs))


def mul(a, b):
    bt = tuple(zip(*b))
    return mat(len(a), lambda i, j: sum(u*v for u, v in zip(a[i], bt[j])))


def scale(k, a):
    return mat(len(a), lambda i, j: k*a[i][j])


def eye(n, k):
    return mat(n, lambda i, j: k if i == j else 0)


def diag(a, b):
    n = len(a)
    return mat(n+len(b), lambda i, j: a[i][j] if max(i, j) < n
               else b[i-n][j-n] if min(i, j) >= n else 0)


def join(left, right):
    return tuple(diag(a, b) for a, b in zip(left, right))


def gram(rng, n, d):
    x = [[rng.randrange(-3, 4) for j in range(d)] for i in range(n)]
    return mat(n, lambda i, j: sum(u*v for u, v in zip(x[i], x[j])))


def block(rng, n, j):
    if j % 8 == 0:
        return (eye(n, 2),)*3
    if j % 8 == 1:
        return eye(n, 3), eye(n, 0), eye(n, 3)
    a = gram(rng, n, 1 + j % n)
    b = gram(rng, n, 1 + (j+1) % n)
    z = add(a, b)
    # Strict diagonal dominance makes m I - z positive definite.
    m = 1 + max(sum(map(abs, row)) for row in z)
    return a, b, add(eye(n, m), scale(-1, z))


def coefficients(a):
    sums, e, p = [0], [1], eye(len(a), 1)
    for k in range(1, len(a)+1):
        p = mul(p, a)
        sums.append(sum(row[i] for i, row in enumerate(p)))
        value = sum((-1)**(j-1)*sums[j]*e[k-j] for j in range(1, k+1))
        assert value % k == 0
        e.append(value//k)
    return e


def verify(inputs):
    a, b, c = inputs
    s = add(a, b, c)
    assert all(mul(s, x) == mul(x, s) for x in inputs)
    sq = [mul(x, x) for x in inputs]
    l = add(mul(s, mul(s, s)), scale(6, add(*(mul(x, y) for x, y in zip(inputs, sq)))))
    r = scale(5, mul(s, add(*sq)))
    u, v = coefficients(l), coefficients(r)
    p, q = u[1], v[1]
    assert p >= q >= 0
    assert (p == q) == (l == r)
    for j in range(1, len(u)):
        assert 0 <= v[j] <= u[j]
        assert (v[j] == u[j]) == (u[j] == 0 or l == r)
        if j >= 2:
            k = j-1
            assert v[j]*p*(k*p)**k <= u[j]*q*((k+1)*p-q)**k
    return (len(s), int(mul(a, b) != mul(b, a)), int(u[-1] == 0),
            int(l == r), int(s != eye(len(s), s[0][0])))


def main():
    rng = Random(260826)
    out = []
    for n in range(1, 8):
        for j in range(32):
            a = block(rng, n, j)
            b = block(rng, 1+j%3, j+8)
            out.append(verify(a))
            out.append(verify(join(a, b)))
            out.append(verify(join(a, (eye(1, 0),)*3)))
    out.append(verify((eye(4, 0),)*3))
    # Noncommuting inputs with a scalar sum. The second eigenvalue falls.
    a = ((1, 1), (1, 2))
    b = ((1, -1), (-1, 2))
    c = ((5, 0), (0, 3))
    out.append(verify((a, b, c)))
    count, pairs, singular, equal, nonscalar = map(sum, zip(*out))
    print("Central triples:", len(out), "positive orders tested:", count)
    print("Noncommuting triples:", pairs, "nonscalar sums:", nonscalar)
    print("Singular sums:", singular, "equal outputs:", equal)
    print("Newton coefficients, calibrated bound and strictness passed.")


if __name__ == "__main__":
    main()
