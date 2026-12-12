"""Direct spin sums. Only the standard library is needed.

An edge (u,v,a,b) has weight a/b on a cut. We divide out the all-plus
weight. Coefficients below use u = w/4 = z/(1+z)^2, z = exp(-2h).
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import comb, prod

ID2 = (0, 1)
X2 = (1, 0)
DEG = 12


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return c


def divide(a, b, d=DEG):
    check(b[0] == 1, b)
    c = []
    for i in range(d + 1):
        c.append((a[i] if i < len(a) else 0)
                 - sum(x * c[i-j] for j, x in enumerate(b[1:i+1], 1)))
    return c


def polynomial(f):
    """Write a palindromic vector as sum_i p_i z^i (1+z)^(n-2i)."""
    r, n = list(f), len(f)-1
    p = []
    for i in range(n//2+1):
        p.append(r[i])
        for j in range(n-2*i+1):
            r[i+j] -= p[i] * comb(n-2*i, j)
    check(not any(r), f, r)
    return p


def lift(edges, perms):
    m = len(perms[0])
    return tuple((m*u+i, m*v+t[i], a, b)
                 for (u, v, a, b), t in zip(edges, perms) for i in range(m))


@lru_cache(maxsize=400)
def spins(n, edges):
    """Return P and all P g_x, from independent cut sums."""
    z = [0] * (n + 1)
    signed = [[0] * (n+1) for _ in range(n)]
    den = prod(b for _, _, _, b in edges)
    for mask in range(1 << n):
        k = mask.bit_count()
        weight = prod(a if ((mask >> u) ^ (mask >> v)) & 1 else b
                      for u, v, a, b in edges)
        z[k] += weight
        for x in range(n):
            signed[x][k] += -weight if (mask >> x) & 1 else weight
    z = [Q(t, den) for t in z]
    p = polynomial(z)
    nums = []
    for signed_row in signed:
        row = [Q(t, den) for t in signed_row]
        # Divide by 1-z before changing variables.
        h = [row[0]]
        for x in row[1:]:
            h.append(x + h[-1])
        check(h.pop() == 0)
        num = polynomial(h)
        # Second, direct Lagrange inversion from m(z) (no use of P).
        m = divide(row, z)
        direct = [sum(m[j]*comb(2*k, k-j) for j in range(k+1))
                  for k in range(DEG+1)]
        check(divide(num, p) == direct)
        nums.append(num)
    return p, nums


def connected_to_root(edges, perms, chosen, x, sheet):
    """Greedy propagation of the value of a hypothetical section."""
    reached = {x: sheet}
    clash = False
    while True:
        before = len(reached)
        for e in chosen:
            u, v = edges[e][:2]
            if u in reached:
                j = perms[e][reached[u]]
                clash |= reached.setdefault(v, j) != j
            elif v in reached:
                reached[u] = perms[e].index(reached[v])
        if len(reached) == before:
            break
    if not all(edges[e][0] in reached for e in chosen):
        return None
    return set(reached), clash


def obstruction(edges, perms, x, sheet):
    """First rooted nonlifting order and twice its total Mayer weight."""
    best, total = None, 0
    for mask in range(1, 1 << len(edges)):
        chosen = [e for e in range(len(edges)) if (mask >> e) & 1]
        a = connected_to_root(edges, perms, chosen, x, sheet)
        if a is None or not a[1]:
            continue
        vertices = a[0]
        if best is not None and len(vertices) > best:
            continue
        if best is None or len(vertices) < best:
            best, total = len(vertices), 0
        weight = prod(Q(a, b)**((u in vertices)+(v in vertices))
                      for u, v, a, b in edges)
        for e in chosen:
            _, _, a, b = edges[e]
            weight *= Q(b*b-a*a, a*a)
        total += 2*weight
    return best, total


def check_cover(n, edges, perms):
    m = len(perms[0])
    p, num = spins(n, edges)
    h, numh = spins(n*m, lift(edges, perms))
    power = [1]
    for _ in range(m):
        power = multiply(power, p)
    ratio = divide(power, h)
    check(ratio[0] == 1 and min(ratio) >= 0)
    # The first discrepancy formula is unconditional. Later positivity is
    # tested also outside the classes proved in the paper.
    for x in range(n):
        base = divide(num[x], p)
        for i in range(m):
            high = divide(numh[m*x+i], h)
            diff = [u-v for u, v in zip(high, base)]
            order, val = obstruction(edges, perms, x, i)
            first = next((k for k, v in enumerate(diff) if v), None)
            check(first == order, x, i, edges, perms, diff, order)
            check(first is None or (diff[first] == val and val > 0),
                  x, i, diff, order, val)
            check(min(diff) >= 0, x, i, edges, perms, diff)
    return m*n


def test():
    # Spanning tree first. Test every tuple of off-tree permutations.
    cases = [
        (2, ((0, 1, 1, 3), (0, 1, 5, 6), (0, 1, 7, 10)), [2, 3, 4]),
        (4, ((0, 1, 1, 7), (0, 2, 3, 4), (0, 3, 2, 5),
             (1, 2, 5, 6), (2, 3, 4, 9), (3, 1, 3, 5)), [2, 3]),
        (5, ((0, 1, 2, 7), (1, 2, 2, 5), (2, 3, 3, 4), (3, 4, 4, 7),
             (0, 1, 2, 3), (3, 4, 1, 2)), [2]),
        (6, ((0, 1, 5, 7), (1, 2, 3, 7), (2, 3, 6, 7),
             (3, 4, 2, 7), (4, 5, 4, 7), (2, 0, 1, 7), (5, 3, 1, 2)), [2]),
    ]
    tested, roots = 0, 0
    for n, edges, sizes in cases:
        for m in sizes:
            group = tuple(permutations(range(m)))
            for tail in product(group, repeat=len(edges)-n+1):
                perms = (group[0],)*(n-1) + tail
                roots += check_cover(n, edges, perms)
                tested += 1
        # Coefficient comparison under every single-edge addition on the base.
        polys = {}
        for mask in range(1 << len(edges)):
            p, num = spins(n, tuple(e for j, e in enumerate(edges) if (mask >> j) & 1))
            rows = [divide(f, p) for f in num]
            for j in range(len(edges)):
                if mask & (1 << j):
                    prev_p, prev_rows = polys[mask ^ (1 << j)]
                    check(min(divide(prev_p, p)) >= 0)
                    check(all(min(a-b for a, b in zip(row, prev)) >= 0
                              for row, prev in zip(rows, prev_rows)))
            polys[mask] = (p, rows)
    print(f"{tested} covers, {roots} roots, through degree {DEG}. "
          "Cut sums, formal coefficients and first obstructions agree.")


if __name__ == "__main__":
    test()
