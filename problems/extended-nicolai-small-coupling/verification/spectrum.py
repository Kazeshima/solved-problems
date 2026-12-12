"""Exact all-coupling verification for 2, 3, 4, 5 and 6 cells.

Run as 'python verification/spectrum.py' with python-flint 0.8.0 installed.
The matrices are constructed from exterior words in check.py. All arithmetic
is integral or rational, including the isolation of the two transitions.
"""

from __future__ import annotations

from fractions import Fraction
from math import lcm

from flint import fmpz_mat, fmpz_mpoly_ctx, fmpz_poly

from check import Matrix, add, cubic, multiply, plus, primitive, rank, transpose, wedge

CTX = fmpz_mpoly_ctx.get(("t", "z"))
T, Z = CTX.gens()


def reflect(n: int, mask: int) -> tuple[int, int]:
    """Signed site reflection x_i -> x_{-i}, h_i -> -h_{-1-i}."""
    sign = 1
    dest = 0
    for j in reversed(range(2 * n)):
        if mask >> j & 1:
            if j < n:
                k = (-j) % n
            else:
                k = n + (-j - 1) % n
                sign *= -1
            if (dest % (1 << k)).bit_count() % 2:
                sign *= -1
            dest |= 1 << k
    return sign, dest


def translate(n: int, mask: int) -> tuple[int, int]:
    """Simultaneous cyclic shift by one cell, including the two reorderings."""
    a = mask % (1 << n)
    b = mask >> n
    sign = 1
    for row in (a, b):
        if row >> (n - 1) and row.bit_count() % 2 == 0:
            sign *= -1

    def shift(row):
        return ((row << 1) % (1 << n)) + (row >> (n - 1))

    return sign, shift(a) + (shift(b) << n)


def echelon(v: Matrix) -> Matrix:
    pivots = {}
    for c in v:
        while c:
            i = min(c)
            if i not in pivots:
                pivots[i] = primitive(c)
                break
            p = pivots[i]
            c = primitive(plus(c, p, p[i], -c[i]))
    return [pivots[i] for i in sorted(pivots)]


def coordinates(w: Matrix, v: Matrix) -> tuple[int, Matrix]:
    """Compute an integer A and positive c. Check v A = c w explicitly."""
    out = []
    pivots = {min(p): (i, p) for i, p in enumerate(v)}
    den = 1
    for col in w:
        c = {i: Fraction(y) for i, y in col.items()}
        a = {}
        while c:
            i = min(c)
            j, p = pivots[i]
            y = c[i] / p[i]
            a[j] = y
            den = lcm(den, y.denominator)
            c = plus(c, p, 1, -y)
        out.append(a)
    mat = [{i: int(y * den) for i, y in c.items()} for c in out]
    assert multiply(v, mat) == [{i: x * den for i, x in c.items()} for c in w]
    return den, mat


def dense(a: Matrix):
    """Use columns as dense rows. Transposition preserves the characteristic polynomial."""
    return fmpz_mat([[c.get(i, 0) for i in range(len(a))] for c in a])


def blocks(n: int):
    """Split each selected charge, checking independence, span and invariance.

    Reflection and translation only *suggest* a basis. For six cells we
    split by the eigenvalues of shift+shift^T. For eigenvalues +/-1,
    shift-shift^T supplies a second copy, whose action is checked below.
    """
    q = cubic(n)
    size = len(q)
    u = wedge(2 * n, [(1, (i,)) for i in range(n)])
    x = add(u, transpose(u, size))
    d = add(q, transpose(q, size))
    h = multiply(d, d)
    y = add(multiply(x, d), multiply(d, x))
    assert multiply(x, x) == [{i: n} for i in range(size)]
    charge = [n - (i % (1 << n)).bit_count() + (i >> n).bit_count() for i in range(size)]
    assert all(charge[i] == charge[j] for i in range(size) for j in (*h[i], *y[i]))
    shift = [{j: s} for s, j in (translate(n, i) for i in range(size))]
    back = transpose(shift, size)
    central = add(shift, back)
    skew = [plus(a, b, 1, -1) for a, b in zip(shift, back, strict=True)]
    total = 0
    for f in range((n - 1) % 2, n, 2):
        ix = [i for i in range(size) if charge[i] == f]
        all_cols = []
        for sign in (-1, 1):
            v = []
            for i in ix:
                sig, j = reflect(n, i)
                if i < j:
                    v.append({i: 1, j: sig * sign})
                elif i == j and sig == sign:
                    v.append({i: 1})
            values = [2, 1, -1, -2] if n == 6 else [0]
            for target in values:
                double = n == 6 and abs(target) == 1
                if double and sign == 1:
                    continue
                w = v
                for other in values:
                    if other != target:
                        w = echelon([
                            plus(col, src, 1, -other)
                            for col, src in zip(multiply(central, w), w, strict=True)
                        ])
                if not w:
                    continue
                a0, a = coordinates(multiply(h, w), w)
                b0, b = coordinates(multiply(y, w), w)
                # The parity of the x degree commutes with H(0) and flips
                # the coefficient of g. Each characteristic polynomial is even.
                parities = [{(i % (1 << n)).bit_count() % 2 for i in c} for c in w]
                assert all(len(s) == 1 for s in parities)
                assert all(parities[i] == parities[j] for j, c in enumerate(a) for i in c)
                assert all(parities[i] != parities[j] for j, c in enumerate(b) for i in c)
                all_cols.extend(w)
                if double:
                    ww = multiply(skew, w)
                    for op, small, scale in [(h, a, a0), (y, b, b0)]:
                        assert multiply(ww, small) == [
                            {i: scale * x for i, x in col.items()} for col in multiply(op, ww)
                        ]
                    all_cols.extend(ww)
                scale = lcm(a0, b0)
                yield f, dense(a) * (scale // a0), dense(b) * (scale // b0), scale, 1 + double
        assert all(charge[i] == f for col in all_cols for i in col)
        assert rank(all_cols) == len(all_cols) == len(ix)
        total += len(ix)
    assert total * 4 == size


def characteristic(a, b, scale):
    """Interpolate det(z I - (a+g b)/scale) at t=g^2=0,1,4,9,...

    Its t-degree is at most half the matrix size. Interpolation gives
    integer coefficients because the monic polynomial divides the
    characteristic polynomial of an integral matrix pencil.
    """
    d = a.nrows()
    weights = [scale ** (d - i) for i in range(d + 1)]
    w = CTX.constant(1)
    p = CTX.constant(0)
    samples = []
    for k in range(d // 2 + 1):
        m = a + b * k
        q = m.charpoly()
        r = CTX.from_dict({(0, i): x // weights[i] for i, x in enumerate(q) if x})
        assert all(x == r[0, i] * weights[i] for i, x in enumerate(q))
        samples.append(r)
        diff = r - p.subs({"t": k * k})
        p += w * (diff / w(k * k, 0))
        w *= T - k * k
    assert int(p.degrees()[0]) <= d // 2 and int(p.degrees()[1]) == d
    assert all(p.subs({"t": k * k}) == r for k, r in enumerate(samples))
    return p


def factors(n: int):
    """Verify the complete product. Irreducibility plays no role."""
    polys = {}
    mult = {}
    labels = {}
    count = 0
    for f, a, b, scale, copies in blocks(n):
        p = characteristic(a, b, scale)
        unit, pieces = p.factor()
        recomputed = CTX.constant(int(unit))
        for piece, power in pieces:
            power = int(power)
            assert power > 0
            recomputed *= piece**power
            degree = int(piece.degrees()[1])
            assert degree >= 1
            # Normalize all factors to be monic in z.
            top = int(piece[0, degree])
            assert abs(top) == 1
            assert all(i == 0 or j != degree for (i, j), _ in piece.terms())
            q = piece * top
            key = str(q)
            assert key not in polys or polys[key] == q
            polys[key] = q
            mult[key] = mult.get(key, 0) + copies * power
            labels.setdefault(key, set()).add(f)
        assert recomputed == p
        count += 1
    assert sum(int(polys[k].degrees()[1]) * m for k, m in mult.items()) == 4 ** (n - 1)
    print(f"n={n}  computed blocks={count}  factors={len(polys)}  degree={4**(n-1)}", flush=True)
    return [(polys[k], mult[k], labels[k]) for k in polys]


def univariate(p):
    d, e = map(int, p.degrees())
    assert e == 0
    return fmpz_poly([p[i, 0] for i in range(d + 1)])


def variation(p):
    signs = [x > 0 for x in p if x]
    assert signs
    return sum(a != b for a, b in zip(signs, signs[1:]))


def interval_variation(p, lo, hi):
    """Descartes signs after a positive fractional linear substitution.

    Use (lo.num + hi.num*x)/(lo.den + hi.den*x), clearing the denominator.
    A right endpoint at infinity is represented by (1,0).
    """
    u, v = (1, 0) if hi is None else (hi.numerator, hi.denominator)
    assert 0 <= lo and u * lo.denominator > v * lo.numerator
    a = fmpz_poly([lo.numerator, u])
    b = fmpz_poly([lo.denominator, v])
    c = fmpz_poly([0])
    d = fmpz_poly([1])
    for coeff in reversed(list(p)):
        c = c * a + d * coeff
        d *= b
    # Require nonvanishing at every finite positive endpoint, too.
    assert (not lo or c[0]) and c.degree() == p.degree()
    return variation(c)


def at_sample(p, t, z):
    """Count zeros of p(t,.) strictly below z, using only 0 or 1 variation."""
    m, n = map(int, p.degrees())
    c = [0] * (n + 1)
    for (i, j), x in p.terms():
        i, j = int(i), int(j)
        c[j] += x * t.numerator**i * t.denominator ** (m - i) * z.denominator ** (n - j)
    # This is p(t, z - x/z.denominator) times a positive constant.
    q = fmpz_poly(c)(fmpz_poly([z.numerator, -1]))
    assert q[0] and q.degree() == n
    v = variation(q)
    assert v <= 1
    return v


def evaluate(p, x):
    return sum(Fraction(int(c)) * x ** int(i) for (i, j), c in p.terms() if j == 0)


def barrier(family, left, right, num, den, expected, high=False):
    """The threshold is z=num/den, with z = energy - n t.

    In a high interval the variable is |g|. Otherwise it is t=g^2.
    The keys in expected are the z-degrees of active factors. The values
    are pairs (multiplicity in the selected sectors, physical charge).
    """
    assert all(j == 0 for (i, j), _ in num.terms())
    assert den and all(j == 0 and x > 0 for (i, j), x in den.terms())
    lo = Fraction(left)
    hi = None if right is None else Fraction(right)
    if not high:
        lo = lo * lo
        hi = hi * hi if hi else None
    sample = hi if hi else lo
    assert sample > 0
    t = sample**2 if high else sample
    cutoff = evaluate(num, sample) / evaluate(den, sample)
    variable = T * T if high else T
    active = {}
    report = {}
    for p, power, labels in family:
        d = int(p.degrees()[1])
        cleared = univariate(sum(
            c * variable ** int(i) * num ** int(j) * den ** (d - int(j))
            for (i, j), c in p.terms()
        ))
        assert interval_variation(cleared, lo, hi) == 0
        if at_sample(p, t, cutoff):
            assert d not in active and len(labels) == 1
            active[d] = p
            report[d] = (power, next(iter(labels)))
    assert report == expected, (report, expected)
    print(f"  |g| from {left} to {right or 'infinity'}  active z-degrees {sorted(active)}")
    return active


def crossing(a, b, left: str, right: str, digits: int):
    """A single possible coincidence, isolated to an interval of width 10^-12."""
    p = univariate(a.resultant(b, "z"))
    lo = Fraction(left) ** 2
    hi = Fraction(right) ** 2
    assert interval_variation(p, lo, hi) == 1
    u, v = Fraction(digits, 10**12), Fraction(digits + 1, 10**12)
    assert lo < u * u < v * v < hi
    assert interval_variation(p, u * u, v * v) == 1
    print(f"  one crossing, |g| in (0.{digits:012}, 0.{digits+1:012})")


def leading(p, n):
    """Substitute E=t^2 y, strip the largest common t-power, and return Q(t,y)."""
    q = p.compose(T, T**2 * Z - n * T)
    m = min(int(i) for (i, _), _ in q.terms())
    return q / T**m


def series(p, n, coeff):
    """Check that the proposed energy series solves the simple-root equation."""
    q = leading(p, n)
    q0 = q.subs({"t": 0})
    assert q0.degrees() == (0, 1)
    scale = lcm(*(x.denominator for x in coeff))
    poly = sum(int(x * scale) * T**i for i, x in enumerate(coeff))
    d = int(q.degrees()[1])
    check = univariate(sum(
        x * T ** int(i) * poly ** int(j) * scale ** (d - int(j))
        for (i, j), x in q.terms()
    ))
    assert all(check[i] == 0 for i in range(len(coeff)))
    print("  total coefficients from g^4 through g^10", ", ".join(map(str, coeff)))


def run():
    if not __debug__:
        raise RuntimeError("Run without Python optimization so that all assertions are active")
    c = CTX.constant
    # Fields are numerator and denominator for E/t^2 on 0 < |g| <= 1,
    # high-|g| coefficients u,v for z=(v-u|g|)/10, active degree, series.
    simple = {
        2: (c(3), 1 + 2*T, 10, 0, 2, ["2", "-4", "10", "-28"]),
        3: (c(2), 1 + T, 27, 10, 3, ["3/2", "0", "-39/8", "18"]),
        4: (c(3), 1 + T, 41, 15, 6, ["2", "-5/2", "51/4", "-2769/32"]),
        6: (c(9), 2 + 3*T, 69, 27, 46, []),
    }
    for n in range(2, 7):
        f = factors(n)

        def low(left, right, num, den, active):
            return barrier(f, left, right, T*T*num - n*T*den, den, active)

        if n in simple:
            num, den, u, v, d, coeff = simple[n]
            one = {d: (1, n - 1)}
            p = low("0", "1", num, den, one)[d]
            h = barrier(f, "1", None, v - u*T, c(10), one, high=True)
            assert h[d] == p
            if coeff:
                series(p, n, list(map(Fraction, coeff)))
            else:
                q = leading(p, 6).subs({"t": 0})
                target = (
                    9947790*Z**5 - 1778193634*Z**4 + 111585765241*Z**3
                    - 2917034389199*Z**2 + 28270143130250*Z - 71346646339368
                )
                assert q and q * 9947790 == q[0, 5] * target
                print("  confirmed the independent quintic in check.py")
            continue

        a, b, c0 = {5: (1, 2)}, {34: (2, 4)}, {15: (1, 4)}
        p = low("0", "0.095", 63 - 98*T, c(10), a)[5]
        first = low("0.095", "0.098", c(63), c(10), a | b)
        q = low("0.098", "0.125", 646 - 2695*T, c(100), b)[34]
        second = low("0.125", "0.127", c(61), c(10), b | c0)
        r = low("0.127", "1", 66 + 77*T, 10 + 77*T, c0)[15]
        h = barrier(f, "1", None, 21 - 55*T, c(10), c0, high=True)
        assert first == {5: p, 34: q} and second == {34: q, 15: r} and h == {15: r}
        crossing(p, q, "0.095", "0.098", 96480729020)
        crossing(q, r, "0.125", "0.127", 125905658336)
        series(p, 5, list(map(Fraction, ["25/4", "-125/32", "-5625/64", "2015625/2048"])))
    print("All-coupling verification passed.")


if __name__ == "__main__":
    run()
