"""Independent exact checks of the first two changes in rooted moments.

Only the Python standard library is needed. A positive integer pair (B,A),
B<A, specifies exp(-2J)=B/A. The spin census enumerates subsets of actual
sites in Gray order. The other computation uses only the labelled base,
propagation of sheets, and two-way splits of one vertex at a time.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, prod
from random import Random


def moments(n, edges, roots, k):
    """Return 4^j q_j from the physical partition, for j=0,...,k."""
    incident = [[] for _ in range(n)]
    for i, j, b, a in edges:
        assert i != j and 0 < b < a
        incident[i].append((1 << j, b, a))
        incident[j].append((1 << i, b, a))
    z = [0]*(k+1)
    pinned = {v: [0]*(k+1) for v in roots}
    w0 = prod(a for i, j, b, a in edges)
    mass = w0
    z[0] = mass
    mask = 0
    for step in range(1, 1 << n):
        flip = step & -step
        i = flip.bit_length()-1
        mask ^= flip
        for bit, b, a in incident[i]:
            if bool(mask & bit) == bool(mask & flip):
                mass = mass//b*a
            else:
                mass = mass//a*b
        size = mask.bit_count()
        if size <= k:
            z[size] += mass
            for v, f in pinned.items():
                if mask >> v & 1:
                    f[size] += mass
    den = [z[i] - (z[i-1] if i else 0) for i in range(k+1)]
    answers = {}
    for v, f in pinned.items():
        p = [a-2*b for a, b in zip(z, f, strict=True)]
        g, q = [], []
        for j in range(k+1):
            num = p[j] + (p[j-1] if j else 0)
            g.append((num-sum(den[j-i]*g[i] for i in range(j)))/Q(w0))
            # g(z)=sum_j 4^j q_j z^j (1+z)^(-2j)
            q.append(g[j]-sum((-1)**(j-i)*comb(j+i-1, j-i)*q[i]
                              for i in range(1, j)))
        answers[v] = q
    return answers


def obstruction(vertices, edges, root, sheet):
    """Connected and inconsistent at the prescribed lift."""
    adj = {v: [] for v in vertices}
    for i, j, p in edges:
        adj[i].append((j, p))
        inv = tuple(p.index(k) for k in range(len(p)))
        adj[j].append((i, inv))
    todo = [root]
    label = {root: sheet}
    clash = False
    while todo:
        i = todo.pop()
        for j, p in adj[i]:
            x = p[label[i]]
            if j in label:
                clash |= label[j] != x
            else:
                label[j] = x
                todo.append(j)
    return clash and len(label) == len(vertices)


def splits(vertices, edges, root, sheet, u):
    """Split u into u and -1, with the original copy still the root if u=root."""
    used = [i for i, (a, b, p) in enumerate(edges) if u in (a, b)]
    ans = 0
    for swap in product((False, True), repeat=len(used)):
        g = list(edges)
        for i, move in zip(used, swap, strict=True):
            if move:
                a, b, p = g[i]
                g[i] = -1 if a == u else a, -1 if b == u else b, p
        ans += not obstruction(vertices | {-1}, g, root, sheet)
    return ans


def moving_cycle(vertices, edges, root, sheet):
    """Can a Hamiltonian cycle through the root move this sheet?

    Work directly with transported states on simple paths. Closing a
    two-vertex path via the same edge cannot change the initial sheet.
    """
    jump = {v: [] for v in vertices}
    for l, r, p in edges:
        jump[l].append((r, p))
        jump[r].append((l, tuple(p.index(i) for i in range(len(p)))))

    def visit(i, j, unseen):
        if not unseen:
            return any(v == root and p[j] != sheet for v, p in jump[i])
        return any(visit(v, p[j], unseen - {v})
                   for v, p in jump[i] if v in unseen)

    return visit(root, sheet, vertices - {root})


def compare(n, edges, params, count, all_roots=True):
    m = len(edges[0][2])
    assert len(edges) == len(params)
    chosen = range(n*m) if all_roots else range(0, n*m, m)
    g = [(i, j, *q) for (i, j, _), q in zip(edges, params, strict=True)]
    h = [(i*m+l, j*m+p[l], *q) for (i, j, p), q in zip(edges, params, strict=True)
         for l in range(m)]
    B = moments(n, g, range(n), n+1)
    H = moments(n*m, h, chosen, n+1)
    b = [Q(*q) for q in params]
    tau = [1/c**2-1 for c in b]
    t = [prod(b[i] for i, (u, v, p) in enumerate(edges) if a in (u, v))
         for a in range(n)]
    drift = [2*(1-t[a]) - t[a]*sum(1-b[i]**2 for i, (u, v, _) in enumerate(edges)
                                    if a in (u, v)) for a in range(n)]
    assert min(drift) > 0
    candidates = []
    for mask in range(1, 1 << len(edges)):
        I = [i for i in range(len(edges)) if mask >> i & 1]
        e = [edges[i] for i in I]
        V = {v for x in e for v in x[:2]}
        if len(V) <= len(I):
            weight = prod(t[i] for i in V)*prod(tau[i] for i in I)
            candidates.append((V, e, weight))
    for x in chosen:
        a, j = divmod(x, m)
        diff = [u-v for u, v in zip(H[x], B[a], strict=True)]
        assert B[a][1] == H[x][1] == 2*(1-t[a])
        assert diff[3] >= 4*(1-t[a])*diff[2] >= 0
        bad = [(V, e, w) for V, e, w in candidates
               if a in V and obstruction(V, e, a, j)]
        if not bad:
            assert not any(diff)
            count["trivial"] += 1
            continue
        d = min(len(V) for V, e, w in bad)
        count["roots"] += 1
        count["order", d] += 1
        first = second = lower = cyclic = added = Q(0)
        bounds = Counter()
        actual = Counter()
        for V, e, w in bad:
            if len(V) == d+1:
                added += 2*w
                second += 2*w
                lower += 2*w
            if len(V) != d:
                continue
            count["obstructions"] += 1
            ring = moving_cycle(V, e, a, j)
            if ring:
                cyclic += 2*w
            count["root cycle" if ring else "stem"] += 1
            first += 2*w
            cost = Q(0)
            removable = Q(0)
            for u in V:
                s = splits(V, e, a, j, u)
                if ring and u != a:
                    assert s <= 4
                if not ring and u == a:
                    assert s == 2
                cost += (1 + (a == u))*t[u]*s
                r = sum(obstruction(V, e[:i]+e[i+1:], a, j)
                        for i, edge in enumerate(e) if u in edge[:2])
                removable += 2*t[u]*r
                count["vertices split"] += 1
            assert cost <= 4*(d+1)-4*sum(1-t[i] for i in V)+removable
            if cost > 4*(d+1):
                count["negative individual terms"] += 1
            actual[frozenset(V), ring] += w*(4*(d+1)-cost)
            slack = Q(0)
            for u in V - {a}:
                tax = sum(1-b[i]**2 for i, (l, r, _) in enumerate(edges)
                          if u in (l, r) and (not ring or a in (l, r)))
                saving = 2*(1-t[u]) - (t[a] if ring else t[u])*tax
                assert saving > 0
                slack += saving
            bounds[frozenset(V), ring] += 2*w*(2*(1+ring)*(1-t[a])+slack)
            second += w*(4*(d+1)-cost)
            lower += 2*w*sum(drift[i] for i in V)
        for key in actual:
            assert actual[key] >= bounds[key] > 0
            count["classes"] += 1
        if d == 2:
            assert cyclic == first
        if 0 < cyclic < first:
            count["mixed roots"] += 1
        assert diff[d+1] > 2*(1-t[a])*(first+cyclic) + added
        assert not any(diff[:d])
        assert diff[d] == first > 0
        assert diff[d+1] == second >= lower > 0, (a, j, diff, first, second, lower)
    count["arrays"] += 1


def examples():
    yield 3, 2, [(0, 1), (1, 2), (1, 2)]
    yield 4, 2, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)]
    yield 5, 2, [(i, i+1) for i in range(4)] + [(4, 0), (0, 2), (2, 4)]
    yield 6, 2, [(i, i+1) for i in range(5)] + [(5, 0), (0, 2), (3, 5)]
    yield 6, 2, [(i, i+1) for i in range(5)] + [(5, 0)]
    yield 7, 2, [(i, i+1) for i in range(6)] + [(6, 0)]
    yield 3, 3, [(0, 1), (0, 2), (1, 2), (1, 2)]
    yield 4, 3, [(0, 1), (1, 2), (2, 3), (3, 0), (1, 3)]


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    rng = Random(231206)
    count = Counter()
    for n, m, pairs in examples():
        pool = tuple(permutations(range(m)))
        identity = pool[0]
        for wires in product(pool, repeat=len(pairs)-n+1):
            edges = [(i, j, p) for (i, j), p in
                     zip(pairs, (identity,)*(n-1)+wires, strict=True)]
            compare(n, edges, [(2, 3)]*len(edges), count)
            compare(n, edges, [(rng.randrange(1, 13), 13) for _ in edges], count)
    # A parallel bundle with many possible images of sheet zero.
    for m in range(3, 8):
        pool = [tuple(i if z == 0 else 0 if z == i else z for z in range(m))
                for i in range(m)]
        edges = [(0, 1, p) for p in pool]
        compare(2, edges, [(999, 1000)]*m, count)
        compare(2, edges, [(i+1, 11) for i in range(m)], count)
    for n, m, extra in [(4, 4, 4), (5, 3, 4), (6, 3, 3)]:
        pool = tuple(permutations(range(m)))
        for _ in range(4):
            pairs = [(i, i+1) for i in range(n-1)]
            pairs += [tuple(rng.sample(range(n), 2)) for _ in range(extra)]
            edges = [(i, j, rng.choice(pool)) for i, j in pairs]
            compare(n, edges, [(rng.randrange(1, 21), 21) for _ in edges], count)
    print("Physical arrays and labelled comparisons")
    for key in ("arrays", "roots", "trivial", "obstructions", "vertices split",
                "negative individual terms", "classes", "stem", "root cycle", "mixed roots"):
        print(key, count[key])
    print("Orders", {d: count["order", d] for d in range(2, 8)})


if __name__ == "__main__":
    main()
