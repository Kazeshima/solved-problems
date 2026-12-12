"""Root counts and pin tests by Sturm variations over the rationals.

u=sec^2(t)/4 increases from 1/4 to infinity for 0<t<pi/2.
Only rational endpoints are used. Squarefree tests are explicit.
"""
from fractions import Fraction as Q
from spins import ID2, X2, check, lift, spins


def strip(f):
    r = list(map(Q, f))
    while r and not r[-1]:
        r.pop()
    return r


def remainder(a, b):
    r = strip(a)
    while len(r) >= len(b):
        t = r[-1]/b[-1]
        for j in range(len(b)):
            r[-1-j] -= t*b[-1-j]
        r = strip(r)
    return r


def gcd(a, b):
    a, b = strip(a), strip(b)
    while b:
        a, b = b, remainder(a, b)
    return a


def sturm(poly):
    a = strip(poly)
    b = strip([j*c for j, c in enumerate(a)][1:])
    seq = [a]
    while b:
        seq.append(b)
        a, b = b, [-v for v in remainder(a, b)]
    check(len(seq[-1]) == 1, "repeated zero", poly)
    return seq


def value(poly, x):
    r = 0
    for v in reversed(poly):
        r = r*x + v
    return r


def changes(seq, x):
    signs = [z > 0 for p in seq if (z := value(p, x))]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def order(base, other):
    """At each base root count the other roots strictly before and up to it."""
    a, b, d = [sturm(f) for f in (base, other, gcd(base, other))]
    lo = Q(1, 4)
    check(value(a[0], lo) and value(b[0], lo))
    hi = 2 + max(abs(v / a[0][-1]) for v in a[0][:-1])
    while not value(b[0], hi):
        hi += 1
    v0 = changes(b, lo)
    result = []

    def visit(l, r):
        n = changes(a, l) - changes(a, r)
        if not n:
            return
        before, through = v0-changes(b, l), v0-changes(b, r)
        common = changes(d, l)-changes(d, r)
        if n == 1 and through-before == common:
            result.append((before, through))
            return
        den = 2
        mid = (l+r)/den
        while not value(a[0], mid) or not value(b[0], mid):
            den += 1
            mid = l+(r-l)/den
        visit(l, mid)
        visit(mid, r)

    visit(lo, hi)
    check(len(result) == len(a[0])-1)
    return result


def compare(n, edges, perms, rule, pin=None):
    m = len(perms[0])
    p, _ = spins(n, edges)
    high, marks = spins(n*m, lift(edges, perms))
    counts = order(p, high)
    for j, (left, right) in enumerate(counts):
        if rule == "exact":
            check((left, right) == (m*j + m//2, m*j + (m+1)//2), j, left, right, perms)
        elif rule == "fibre":
            check(m*j+1 <= left <= right <= m*(j+1)-1, j, left, right)
    if pin is not None:
        for x, q in enumerate(marks):
            if x//m not in pin:
                continue
            before, through = order(p, q)[0]
            check(through > 0 and ((before == 0) == pin[x//m]), x, before, through)
    print(f"{m} sheets on {n} vertices, {rule} test. Strict and inclusive counts {counts}")


def main():
    # A single twisted edge in a graph with cycles in its complement.
    graph = ((0, 1, 2, 3), (0, 2, 3, 5), (1, 2, 1, 3),
             (1, 3, 3, 4), (2, 3, 2, 5), (0, 3, 4, 7))
    for m in (2, 3, 4):
        identity, cycle = tuple(range(m)), tuple((i+1) % m for i in range(m))
        compare(4, graph, (identity,)*5+(cycle,), "exact",
                {i: m == 2 and i in (0, 3) for i in range(4)})
    # K4, every triangle negative. No vertex meets every negative cycle.
    compare(4, graph, (X2,)*6, "exact", {i: False for i in range(4)})
    # The local hypothesis holds at every vertex, the global one fails.
    two = ((0, 1, 1, 2), (0, 1, 3, 7), (1, 2, 4, 7), (2, 3, 2, 3), (2, 3, 5, 6))
    compare(4, two, (X2, ID2, ID2, X2, ID2), "local", {i: False for i in range(4)})
    # The weaker count bound is tested on a noncyclic cover, trivial off 0.
    e, c, t = (0, 1, 2), (1, 2, 0), (1, 0, 2)
    compare(4, graph, (c, e, e, e, e, t), "fibre")


if __name__ == "__main__":
    main()
