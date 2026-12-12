"""Verify the full continuum of nonzero real g for 2 by 4 and 2 by 5.

See the paper for the symmetry argument and the large-coupling bound.
The rational knots below are proposed separating values. All inequalities,
matrix products and polynomial coefficient tests are verified on each run.
"""

import os
from fractions import Fraction
from math import lcm

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np

from positive import bernstein, integers, positive
from reduction import blocks
from tiny import interpolate, require


# Each triple gives (coupling, cut after subtracting y*g^2) = (a/b, c/2^27).
KNOTS = {
    4: [
        (1, 6, -14456753),
        (21, 100, -22614744),
        (27, 100, -36542518),
        (37, 100, -65792094),
        (14, 25, -137871612),
        (97, 100, -338441415),
        (223, 100, -1084388210),
        (25, 2, -7687169929),
        (40000, 1, -25921995326158),
    ],
    5: [
        (1, 6, -18216733),
        (19, 100, -23525352),
        (11, 50, -31259404),
        (13, 50, -43085125),
        (8, 25, -63831909),
        (2, 5, -96501183),
        (53, 100, -159702701),
        (3, 4, -287455512),
        (117, 100, -573158777),
        (21, 10, -1282080055),
        (27, 5, -3957017432),
        (42, 1, -34164656501),
        (40000, 1, -33045836886328),
    ],
}


def endpoint(G, A, B, point):
    """Clear denominators by a positive factor."""
    g, cut = point
    d = lcm(cut.denominator, g.denominator)
    u, v = d*cut, d*g
    require(u.denominator == v.denominator == 1, "clearing denominators")
    return A*d + B*v.numerator - G*u.numerator


def inertia_one(M):
    """The leading minors are nonzero with exactly one sign change."""
    sign = 1
    changes = 0
    for i in range(1, len(M)+1):
        det = integers(M[:i, :i]).det()
        require(det != 0, "vanishing leading minor", i)
        new = 1 if det > 0 else -1
        changes += sign != new
        sign = new
    require(changes == 1, "wrong inertia", changes)


# Quadratic trial vectors u0 + g u1 + g^2 u2. Entries are coordinates
# in the ordered target basis constructed in reduction.py.
TRIALS = {
    4: ([0]*6 + [10],
        [0]*4 + [1, -5, 0],
        [0, -4, 8, 5, 0, 0, 0]),
    5: ([0]*15 + [48],
        [0]*13 + [-6, -24, 0],
        [0]*5 + [-15, 21, -4, -39, 3, 9, -3, -24, 0, 0, 0]),
}


def small_trial(G, A, B, y, cost, coordinates, values):
    """Expand u^T M u. Check negativity for 0 < g <= 1/6."""
    h = [0]*9
    vectors = np.array(coordinates, dtype=object)
    for i, u in enumerate(vectors):
        for j, v in enumerate(vectors):
            for r, M in [(0, A), (1, B), (2, y*G), (4, -cost*G)]:
                h[i+j+r] += u @ M @ v
    a, b, c = values
    require(h == [0, 0, 0, 0, a, 0, b, 0, c], "small trial polynomial")
    require(a < 0 and c < 0 and (36*a+max(0, b) < 0 or b*b < 4*a*c), "trial sign")


def common_trials(L, R, depth=0):
    """Certify a negative direction over a segment by rational bisection."""
    require(depth <= 20, "subdivision bound")
    mid = L+R
    # Suggest a vector by minimizing the midpoint form with last entry 1.
    z = integers(mid[:-1, :-1]).solve(integers(-mid[:-1, -1:]))
    u, d = z.numer_denom()
    w = np.array([int(t) for t in u.entries()] + [int(d)], dtype=object)
    # No property of the solver is needed for either inequality.
    if w @ L @ w < 0 and w @ R @ w < 0:
        return 1, depth
    left, dl = common_trials(2*L, mid, depth+1)
    right, dr = common_trials(mid, 2*R, depth+1)
    return left+right, max(dl, dr)


def target(G, A, B, y, knots, cost, coordinates, values):
    """One negative direction and a positive fixed hyperplane on both paths."""
    small_trial(G, A, B, y, cost, coordinates, values)
    bernstein(G[:-1, :-1], A[:-1, :-1], B[:-1, :-1], y, cost)
    matrices = [endpoint(G, A, B, p) for p in knots]
    for M in matrices:
        positive(M[:-1, :-1])
    trials = [common_trials(L, R) for L, R in zip(matrices, matrices[1:])]
    determinant_check(G, A, B, y, knots, cost)
    return sum(n for n, _ in trials), max(d for _, d in trials)


def determinant_check(G, A, B, y, knots, cost):
    """Independent check of the target sign and inertia by interpolation."""
    n = len(G)

    def near(t):
        # g = t / [6(1+t)], with the positive factor [6(1+t)]^4.
        h = 6*(1+t)
        return A*h**4 + B*(t*h**3) + G*(y*t**2*h**2-cost*t**4)

    coeff = interpolate([int(integers(near(t)).det()) for t in range(4*n+1)])
    require(max(coeff) <= 0 and coeff[-1] < 0, "small-coupling determinant")
    inertia_one(near(1))

    matrices = [endpoint(G, A, B, p) for p in knots]
    inertia_one(matrices[0])
    for L, R in zip(matrices, matrices[1:]):
        U, V = integers(L), integers(R)
        coeff = interpolate([int((U+V*t).det()) for t in range(n+1)])
        require(max(coeff) < 0, "determinant on segment")


def verify(y):
    knots = [(Fraction(a, b), Fraction(c, 2**27)) for a, b, c in KNOTS[y]]
    N = 2*y
    threshold = Fraction(N**2, 2) + Fraction(N**3*y**3, 4)
    require(knots[0][0] == Fraction(1, 6) and knots[-1][0] >= threshold,
            "coverage")
    require(all(a[0] < b[0] for a, b in zip(knots, knots[1:])), "order")
    count = dimension = maximum = low = 0
    for k in range(0, y+1, 2):
        for m in range(1, y+1):
            for name, mult, G, A, B in blocks(y, k, m):
                count += 1
                dimension += mult*len(G)
                maximum = max(maximum, len(G))
                try:
                    if name == (y, 0, 1, "0+"):
                        values = {4: (-480, -992, -2336), 5: (-6480, 28725, -120900)}
                        pieces, depth = target(G, A, B, y, knots, 4,
                                               TRIALS[y], values[y])
                        print(f"2 by {y}. Target {name} has order {len(G)}"
                              f" and index one on both paths.", flush=True)
                        print(f"Verified the quadratic trial and {pieces}"
                              f" linear-path pieces, depth at most {depth}.")
                        low += mult
                    else:
                        for point in knots:
                            positive(endpoint(G, A, B, point))
                        bernstein(G, A, B, y)
                except Exception as error:
                    raise ArithmeticError(f"failure in block {name}") from error
    require(dimension == 2**(3*y-3) and low == 1, "total dimension or index")
    print(f"Selected dimension {dimension}, {count} representative blocks,"
          f" maximum order {maximum}.")
    print(f"Certified {count*len(knots)} knot matrices,"
          f" {count*5} Bernstein matrices and {len(knots)}"
          f" determinant cross-checks.")
    print(f"Exact coverage up to {knots[-1][0]}, analytic threshold {threshold}.")
    print(f"Full ground multiplicity {2**(y+3)} for every nonzero real g.",
          flush=True)


if __name__ == "__main__":
    for length in (4, 5):
        verify(length)
