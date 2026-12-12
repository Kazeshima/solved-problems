"""Verify the rotated strips at all nonzero real g.

The model is anisotropic. For horizontal length 4 or 5 and vertical
length 2, the terms, reflection, active sectors and cuts all change.
The matrix certificates are shared with strips.py.
"""

from fractions import Fraction
from math import comb

from strips import endpoint, target
from positive import bernstein, positive
from reduction import blocks
from tiny import require

KNOTS = {
    4: [
        (1, 6, -14563936),
        (11, 50, -24965589),
        (33, 100, -53807571),
        (29, 50, -150656649),
        (77, 50, -683144627),
        (219, 5, -28004016075),
        (40000, 1, -25922037268168),
    ],
    5: [
        (1, 6, -18321480),
        (21, 100, -28783228),
        (29, 100, -53507551),
        (12, 25, -134913579),
        (28, 25, -541869686),
        (34, 5, -5130983550),
        (40000, 1, -33045866073508),
    ],
}

TRIALS = {
    4: ([0]*9 + [10],
        [0]*7 + [-5, 1, 0],
        [0, 0, -3, -2, 1, -5, -5, 0, 0, 0]),
    5: ([0]*25 + [2],
        [0]*23 + [1, 0, 0],
        [0]*11 + [-1, 0, 0, -1, 0, 0, 0, -1, -1] + [0]*6),
}

# In these blocks, verify shorter Bernstein intervals. The denominator
# of the breakpoints is 6 times the last entry in the tuple.
PARTITIONS = {
    (5, 2, -2, "E"): (0, 1, 2, 4),
    (5, 2, 0, "E"): (0, 1, 2),
}


def verify(x):
    knots = [(Fraction(a, b), Fraction(c, 2**27)) for a, b, c in KNOTS[x]]
    N = 2*x
    threshold = Fraction(N**2, 2) + Fraction(N**3*x**3, 4)
    require(knots[0][0] == Fraction(1, 6) and knots[-1][0] >= threshold,
            "coverage")
    require(all(a[0] < b[0] for a, b in zip(knots, knots[1:])), "order")
    count = dimension = maximum = low = tests = 0
    for k in (0, 2):
        for m in range(-x, x+1):
            for name, mult, G, A, B in blocks(x, k, m, rotated=True):
                count += 1
                dimension += mult*len(G)
                maximum = max(maximum, len(G))
                try:
                    if name == (x, 0, 0, "0-"):
                        values = {4: (-120, 768, -592), 5: (-8, 155, -70)}
                        pieces, depth = target(G, A, B, x, knots, 2,
                                               TRIALS[x], values[x])
                        tests += 5
                        print(f"{x} by 2. Target {name} has order {len(G)}"
                              f" and index one on both paths.", flush=True)
                        print(f"Verified the quadratic trial and {pieces}"
                              f" linear-path pieces, depth at most {depth}.")
                        low += mult
                    else:
                        for point in knots:
                            positive(endpoint(G, A, B, point))
                        partition = PARTITIONS.get(name, (0, 1))
                        tests += bernstein(G, A, B, x, 2, partition)
                except Exception as error:
                    raise ArithmeticError(f"failure in block {name}") from error
    require(dimension == (1+comb(x, 2))*4**x and low == 1, "dimension or index")
    print(f"Selected dimension {dimension}, {count} representative blocks,"
          f" maximum order {maximum}.")
    print(f"Certified {count*len(knots)} knot matrices,"
          f" {tests} Bernstein matrices and {len(knots)}"
          f" determinant cross-checks.")
    print(f"Exact coverage up to {knots[-1][0]}, analytic threshold {threshold}.")
    print(f"Full ground multiplicity {4*2**x} for every nonzero real g.",
          flush=True)


if __name__ == "__main__":
    for length in (4, 5):
        verify(length)
