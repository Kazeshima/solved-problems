"""Independent exact Fourier and projected-Hamiltonian checks.

All phases are monomials in t = exp(pi*i/lcm(X,Y)). Matrix entries are
integer polynomials in t reduced modulo its cyclotomic polynomial. The
cubic supercharge is multiplied by sqrt(XY), and the free vacuum is
unnormalized. No symbolic or numerical package is required.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import lcm


def require(test, *where):
    if not test:
        raise ArithmeticError(where)


@lru_cache(None)
def cyclotomic(n):
    """Ascending coefficients. Divide z^n-1 by all proper factors."""
    p = [-1] + [0]*(n-1) + [1]
    for k in range(1, n):
        if n % k:
            continue
        d = cyclotomic(k)
        q = [0]*(len(p)-len(d)+1)
        for i in reversed(range(len(q))):
            a = p[i+len(d)-1]
            q[i] = a
            for j, b in enumerate(d):
                p[i+j] -= a*b
        require(not any(p), "cyclotomic division", n, k)
        p = q
    return tuple(p)


class Phases:
    def __init__(self, x, y):
        self.m = lcm(x, y)
        self.n = 2*self.m
        self.step_x = self.m//x
        self.step_y = self.m//y
        self.phi = cyclotomic(self.n)
        self.zero = (0,)*(len(self.phi)-1)
        self.one = self.reduce({0: 1})

    def reduce(self, terms):
        p = [0]*self.n
        for i, a in terms.items():
            p[i % self.n] += a
        d = len(self.phi)-1
        for j in range(len(p)-1, d-1, -1):
            a = p[j]
            if a:
                for k, b in enumerate(self.phi):
                    p[j-d+k] -= a*b
        return tuple(p[:d])

    def coefficient(self, p, q, r):
        """(omega^p-omega^q)(1-zeta^r). Return sparse monomials."""
        z = Counter()
        for u, a in ((p, 1), (q, -1)):
            for v, b in ((0, 1), (r, -1)):
                k = 2*(self.step_x*u + self.step_y*v)
                z[k % self.n] += a*b
        return {k: a for k, a in z.items() if a}

    def modulus_squared(self, p):
        z = Counter()
        for i, a in p.items():
            for j, b in p.items():
                z[i-j] += a*b
        return z


def momentum_terms(x, y, ring):
    """Sum the translations of each antisymmetrized local triple.

    Two c modes are collected in increasing lexicographic order. All d
    modes, including those that will be removed, are tested here.
    """
    sites = list(product(range(x), range(y)))
    terms = []
    for (p, r), (q, s) in combinations(sites, 2):
        for k, t in sites:
            coeff = ring.coefficient(p, q, t)
            if not coeff:
                continue
            raw = Counter()
            for a, b in sites:
                e = 2*((p+q+k)*a*ring.step_x + (r+s+t)*b*ring.step_y)
                for j, v in coeff.items():
                    raw[e+j] += v
            if (p+q+k) % x or (r+s+t) % y:
                require(ring.reduce(raw) == ring.zero, "momentum conservation")
                continue
            raw.subtract({j: x*y*v for j, v in coeff.items()})
            require(ring.reduce(raw) == ring.zero, "Fourier coefficient")
            if ring.reduce(coeff) != ring.zero:
                terms.append(((("c", p, r), ("c", q, s), ("d", k, t)), coeff))
    return terms


def pairing(x, y, ring, terms):
    """Check the linear-in-g coefficient and its lowest two-mode state."""
    pairs = []
    for p in range(1, x):
        for r in range(1, y):
            coeff = ring.coefficient(0, p, -r)
            pair = (("c", p, r), ("d", x-p, y-r))
            require(((("c", 0, 0), *pair), coeff) in terms,
                    "free hopping coefficient", p, r)
            # Lowest pair vector is |00> + t^k |11>. The monomial t^k
            # removes the phase from the hopping coefficient.
            k = r*ring.step_y - p*ring.step_x
            h = Counter()
            for e, v in coeff.items():
                h[e+k] += v
                h[-e-k] -= v
            require(ring.reduce(h) == ring.zero, "real shifted coefficient")
            # Product of the two positive sine multipliers written as
            # -(t^a-t^-a)(t^b-t^-b).
            h = Counter({e+k: v for e, v in coeff.items()})
            for a in (-1, 1):
                for b in (-1, 1):
                    h[a*p*ring.step_x+b*r*ring.step_y] += a*b
            require(ring.reduce(h) == ring.zero, "free energy")
            pairs.append((pair, k))
    return pairs


def symbol(bits, modes, dagger):
    """Act on an occupation string, keeping the fermionic sign."""
    sign = 1
    for i in (modes if dagger else modes[::-1]):
        b = 1 << i
        if bool(bits & b) == dagger:
            return None
        if (bits & (b-1)).bit_count() & 1:
            sign = -sign
        bits ^= b
    return bits, sign


def vacuum(pairs):
    """Sparse product of the lowest two-mode vectors."""
    for x in range(1 << len(pairs)):
        state = phase = 0
        for j, (_, k) in enumerate(pairs):
            if (x >> j) & 1:
                state |= 3 << (2*j)
                phase += k
        yield state, phase


def gram(terms, pairs, nfree, ring):
    """Gram matrix of Q and Q^dagger on the free ground subspace."""
    d = 2**nfree
    gram = defaultdict(Counter)
    vacuum_states = list(vacuum(pairs))
    for dagger in (False, True):
        # Sparse rows of the two rectangular maps.
        rows = defaultdict(lambda: defaultdict(Counter))
        for i in range(d):
            free = i << (2*len(pairs))
            for active, phase in vacuum_states:
                bits = free | active
                for modes, coeff in terms:
                    result = symbol(bits, modes, dagger)
                    if result is None:
                        continue
                    target, sign = result
                    entry = rows[target][i]
                    for e, a in coeff.items():
                        k = phase + (-e if dagger else e)
                        entry[k % ring.n] += sign*a
        # The lower triangle is fixed by Hermiticity.
        for row in rows.values():
            for i, v in row.items():
                for j, w in row.items():
                    if j < i:
                        continue
                    out = gram[i, j]
                    for k, a in v.items():
                        for l, b in w.items():
                            out[(l-k) % ring.n] += a*b
    for (i, j), entry in gram.items():
        if i != j:
            require(ring.reduce(entry) == ring.zero,
                    "off-diagonal projected Hamiltonian", i, j)
    return [gram[i, i] for i in range(d)]


def check(x, y):
    ring = Phases(x, y)
    terms = momentum_terms(x, y, ring)
    pairs = pairing(x, y, ring, terms)
    fast = [f for p, _ in pairs for f in p]
    uniform = ("c", 0, 0)
    a = [("c", 0, r) for r in range(1, y)]
    b = [("c", p, 0) for p in range(1, x)]
    s = [("d", 0, y-r) for r in range(1, y)] if x > 2 else []
    free = [uniform] + a + s + b
    active = fast + free
    spectators = 2*x*y-len(active)
    require(len(active) == len(set(active)), "distinct labels")
    require(set(active) == {op for ops, _ in terms for op in ops} | {uniform},
            "active subspace", x, y)
    require(spectators == (x if x > 2 else y+1), "spectators")
    labels = [(tuple(active.index(f) for f in ops), coeff) for ops, coeff in terms]
    # Each nonzero double derivative uses exactly one paired mode.
    partners = set()
    for ops, _ in terms:
        loose = [f for f in ops if f in free]
        if len(loose) < 2:
            continue
        require(len(loose) == 2 and sum(f in b for f in loose) == 1
                and sum(f in a+s for f in loose) == 1, "edge type", ops)
        partner, = [f for f in ops if f in fast]
        require(partner not in partners, "duplicate edge partner", partner)
        partners.add(partner)
    energy = gram(labels, pairs, len(free), ring)

    # Predicted bipartite interaction, computed independently from the
    # first and second Fourier multipliers. Each term has weight |c|²/(2N).
    edges = []
    for p in range(1, x):
        for r in range(1, y):
            f = ring.modulus_squared(ring.coefficient(0, p, -r))
            edges.append((free.index(a[r-1]), free.index(b[p-1]), f))
            if s:
                t = ring.modulus_squared(ring.coefficient(p, -p, -r))
                edges.append((free.index(s[r-1]), free.index(b[p-1]), t))
    baseline = None
    lowest = []
    for i, diag in enumerate(energy):
        cost = Counter()
        for u, v, weight in edges:
            if ((i >> u) & 1) == ((i >> v) & 1):
                cost.update(weight)
        if ring.reduce(cost) == ring.zero:
            if x == 2:
                charge = (i & ((1 << y)-1)).bit_count()
            else:
                charge = sum((1 if f[0] == "c" else -1)
                             for j, f in enumerate(free) if (i >> j) & 1)
            lowest.append(charge)
        cost_scaled = {k: a * 2**(len(pairs)-1) for k, a in cost.items()}
        diag.subtract(cost_scaled)
        if baseline is None:
            baseline = ring.reduce(diag)
        require(ring.reduce(diag) == baseline, "energy mismatch", x, y, i)
    k = y if x == 2 else x
    require(sorted(lowest) == [0, 1, k-1, k], "polarized grades", x, y)
    print(f"{x} by {y}. Terms {len(terms)}, paired blocks {len(pairs)}, "
          f"{len(free)} free, {spectators} spectators. "
          f"All {len(energy)} residual states checked. Grades {sorted(lowest)}.",
          flush=True)


if __name__ == "__main__":
    for shape in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (4, 2), (5, 2), (3, 3), (4, 3)]:
        check(*shape)
