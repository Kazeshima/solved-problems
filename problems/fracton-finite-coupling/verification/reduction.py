"""Integer bases of the blocks used to certify strips in both orientations.

Use mode order a, b, f. Here y is the long side in either orientation.
For width two, exterior differences remove the uniform f mode. For
height two, all y of the f modes are active.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, gcd

import numpy as np
from scipy import sparse

from tiny import hamiltonian, qterms, require


def csr(entries, m, n):
    """Build from unique positions. Check the bound before any int64 sums."""
    if not entries:
        return sparse.csr_matrix((m, n), dtype=np.int64)
    r, c, v = zip(*entries)
    require(sum(map(abs, v)) < 2**62, "sparse input bound")
    out = sparse.csr_matrix((v, (r, c)), shape=(m, n), dtype=np.int64)
    require(out.nnz == len(entries), "duplicate entry")
    return out


def multiply(L, R):
    """A rigorous bound on absolute partial sums in each sparse product."""
    def bound(Z):
        require(Z.dtype == np.int64 and Z.has_canonical_format, "CSR format")
        if not Z.nnz:
            return 0
        return max(abs(int(Z.data.min())), abs(int(Z.data.max())))

    require(int(L.shape[1])*bound(L)*bound(R) < 2**62, "product bound")
    S = (L @ R).tocsr()
    S.sort_indices()
    return S


@lru_cache(None)
def occupations(y, k):
    return [sum(1 << j for j in c) for c in combinations(range(y), k)]


def states(y, k, m):
    """Basis in the unreduced sector with k a's and m more b's than f's."""
    return [a | (b << y) | (f << (2*y)) for size in range(max(-m, 0), min(y, y-m)+1)
            for a in occupations(y, k) for b in occupations(y, m+size)
            for f in occupations(y, size)]


def eliminate_uniform(y, x):
    """Replace f_i^* by f_i^* - f_last^* in an exterior monomial."""
    last = 1 << (3*y-1)
    if last & x:
        return {}
    out = {x: 1}
    f = x >> (2*y)
    # At most one replacement by the last mode survives.
    for i in range(y-1):
        if (f >> i) & 1:
            phase = (-1)**(1+(f >> (i+1)).bit_count())
            out[x ^ (1 << (2*y+i)) ^ last] = phase
    return out


@lru_cache(None)
def image(y, x, t, r, rotated):
    """Apply T^t R^r to an occupation state, including permutation signs."""
    output = 0
    phase = 1
    for i in range(3*y):
        if (x >> i) & 1:
            j = i % y
            if r:
                if i >= 2*y:
                    j = (-1 if rotated else 1)-j
                    phase = -phase
                else:
                    j = -j
            h = (i // y)*y+(j+t) % y
            if (output >> h).bit_count() & 1:
                phase = -phase
            output |= 1 << h
    return output, phase


def dihedral(y):
    """Tuples (label, polynomial in T, reflection sign, multiplicity)."""
    one = (1,)*y
    yield "0+", one, 1, 1
    yield "0-", one, -1, 1
    if y == 4:
        yield "2+", (1, -1, 1, -1), 1, 1
        yield "2-", (1, -1, 1, -1), -1, 1
        yield "E", (1, 0, -1, 0), 1, 2
    if y == 5:
        yield "E", (4, -1, -1, -1, -1), 1, 2


def project(y, vector, numbers, reflection, rotated):
    out = Counter()
    for x, val in vector.items():
        for i, b in enumerate(numbers):
            if b:
                for r in (False, True):
                    z, phase = image(y, x, i, r, rotated)
                    out[z] += b*phase*val*(reflection if r else 1)
    return {i: a for i, a in out.items() if a}


def accepted(candidate, pivots, prime=65537):
    """Independence modulo the prime implies independence over Q."""
    w = {k: v % prime for k, v in candidate.items() if v % prime}
    while w:
        i = min(w)
        a = w[i]
        if i not in pivots:
            t = pow(a, -1, prime)
            pivots[i] = {k: t*v % prime for k, v in w.items()}
            return True
        for j, v in pivots[i].items():
            b = (w.get(j, 0)-a*v) % prime
            if b:
                w[j] = b
            else:
                w.pop(j, None)
    return False


def columns(y, basis, numbers, reflection, rotated):
    data = []
    index = {v: i for i, v in enumerate(basis)}
    pivots = {}
    for x in basis:
        raw = {x: 1} if rotated else eliminate_uniform(y, x)
        if not raw:
            continue
        vector = project(y, raw, numbers, reflection, rotated)
        if accepted(vector, pivots):
            normal = gcd(*vector.values())
            n = len(pivots)-1
            data.extend((index[i], n, v//normal) for i, v in vector.items())
    return csr(data, len(basis), len(pivots))


def rotated_terms(y):
    """Horizontal length y, vertical length two. Directed bonds give both
    cross terms with the same coefficient in the specified order.
    """
    for i in range(y):
        j = (i+1) % y
        yield (i,), 1, 1
        yield (i, y+j, 2*y+i), -1, 0
        yield (y+i, j, 2*y+i), -1, 0


def blocks(y, k, m, rotated=False):
    """Each result is a Gram matrix and two forms giving A+gB."""
    require(y in (4, 5) and 0 <= k <= y, "sector")
    require((-y if rotated else 1) <= m <= y, "imbalance")
    basis = states(y, k, m)
    entries = ([], [])
    polynomial = rotated_terms if rotated else qterms
    for i, j, r, value in hamiltonian(y, basis, polynomial):
        entries[r].append((i, j, value))
    A, B = [csr(row, len(basis), len(basis)) for row in entries]
    require((A != A.T).nnz == (B != B.T).nnz == 0, "symmetry")
    size = 0
    for ch, num, sgn, mult in dihedral(y):
        M = columns(y, basis, num, sgn, rotated)
        d = M.shape[1]
        if not d:
            continue
        size += mult*d
        # All subsequent dense matrix entries are Python integers.
        L = M.T.tocsr()
        G, U, V = [multiply(L, R).toarray().astype(object)
                   for R in (M, multiply(A, M), multiply(B, M))]
        yield (y, k, m, ch), mult, G, U, V
    nf = y if rotated else y-1
    expected = comb(y, k)*comb(y+nf, nf+m)
    require(size == expected, "dimension", y, k, m, size, expected)
