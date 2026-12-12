"""Cross-check the length-m family without numerical linear algebra or Lean."""

from functools import reduce

# Row-major integer matrices. Unlike the closed-form derivation, this routine
# never uses the rank of the matrices or a rule for multiplying projections.
U = (50, 10, 10, 2)
V = (36, -18, -18, 9)
D = (53, 0, 0, 27)
I = (1, 0, 0, 1)


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def tr(matrix):
    return matrix[0] + matrix[3]


def power(matrix, n):
    return reduce(multiply, [matrix] * n, I)


def total(matrices):
    return tuple(map(sum, zip(*matrices)))


def sides(k):
    word = [U, V, U] + [D] * k
    m = len(word)
    lhs = (m - 1) * sum(tr(power(a, m)) for a in word)
    lhs += m * tr(reduce(multiply, word, I))
    rhs = tr(multiply(total(word), total(power(a, m - 1) for a in word)))
    return lhs, rhs


def closed(k):
    return (
        (218700 - 11370 * k) * 53**k
        + (32805 * k + 8748) * 27**k
        - 2916 * 52 ** (k + 1)
        - (126 * k + 891) * 45 ** (k + 1)
    )


def main():
    for a, b, c, d in (U, V, D):
        assert b == c and min(a, d, a * d - b * c) >= 0
    assert multiply(U, V) != multiply(V, U)
    assert multiply(multiply(U, V), U) == tuple(1458 * x for x in U)
    assert closed(5) == -117081044688
    left, right = sides(5)
    print(f"m = 8, LHS = {left}, RHS = {right}, difference = {left - right}")
    for k in range(98):
        left, right = sides(k)
        assert left - right == closed(k)
        if k >= 5:
            assert closed(k + 1) < 53 * closed(k) < 0
    print("Exact direct products agree for m = 3 through 100.")


if __name__ == "__main__":
    main()
