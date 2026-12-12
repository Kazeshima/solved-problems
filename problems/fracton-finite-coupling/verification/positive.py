"""Exact integer positivity certificates, including the endpoint g -> 0.

Floating computations propose integer matrices. Every acceptance condition
uses integers. Unsuitable proposals raise an exception or fail a check.
"""

from math import comb, gcd
from operator import index

import numpy as np
from flint import fmpq_mat, fmpz_mat
from scipy.linalg import cholesky, null_space, solve_triangular

from tiny import exact_div, require


def integers(A):
    """The index protocol rejects floating point and nonintegral entries."""
    m, n = A.shape
    return fmpz_mat(m, n, list(map(index, A.flat)))


def array(M):
    """Dense array of arbitrary-precision Python integers."""
    return np.array(list(map(index, M.entries())), dtype=object).reshape(
        M.nrows(), M.ncols())


def cholesky_proposal(B):
    """Suggest a square integer matrix P for diagonal dominance testing."""
    R = cholesky(B.astype(float))
    L = solve_triangular(R, np.eye(len(B)))
    return np.rint(L*(2**30/np.max(np.abs(L)))).astype(np.int64)


def positive(A):
    """Certify A positive definite with one integer congruence and row sums."""
    n = len(A)
    require(A.dtype == object and n > 0 and np.array_equal(A, A.T),
            "symmetric form")
    diag = list(map(index, np.diag(A)))
    require(min(diag) > 0, "positive diagonal")
    exponents = [(56-u.bit_length())//2 for u in diag]
    shifts = np.add.outer(exponents, exponents)
    # B = floor(D A D) - n I for D_ii = 2^exponents[i].
    # The discarded fractions form a symmetric matrix of row norm < n.
    left = np.maximum(shifts, 0).astype(object)
    right = np.maximum(-shifts, 0).astype(object)
    B = np.right_shift(np.left_shift(A, left), right)
    B -= n*np.eye(n, dtype=object)
    P = integers(cholesky_proposal(B))
    require((P.nrows(), P.ncols()) == (n, n), "square congruence")
    Z = array((P.transpose()*integers(B))*P)
    require((2*np.diag(Z) > np.abs(Z).sum(axis=1)).all(),
            "strict diagonal dominance")


def kernel_proposal(A):
    """Propose pivot indices and a primitive integer basis of ker A."""
    n = A.nrows()
    R, d, rank = A.rref()
    pivots = []
    j = 0
    for i in range(rank):
        while R[i, j] == 0:
            j += 1
        require(R[i, j] == d, "unexpected echelon form")
        pivots.append(j)
    free = sorted(set(range(n))-set(pivots))
    K = np.zeros((n, len(free)), dtype=object)
    for i, j in enumerate(free):
        K[j, i] = index(d)
    if pivots and free:
        K[pivots, :] = -array(R)[:rank, free]
    for j in range(len(free)):
        K[:, j] //= gcd(*K[:, j])
    return pivots, K


def adjusted_complements(G, K, V, W):
    """Choose nearly orthogonal representatives. Only the integers survive."""
    gram = G.astype(float)
    k = K.astype(float)
    # Move the first-order correction W close to (ker A)^perp.
    adj = np.linalg.solve(k.T @ gram @ k, k.T @ gram)
    for i in range(V.shape[1]):
        if max(map(abs, V[:, i])) < 10**8:
            V[:, i] *= 10**8
            W[:, i] *= 10**8
        a = np.rint(adj @ W[:, i].astype(float))
        W[:, i] -= K @ np.array([int(t) for t in a], dtype=object)
    # Choose the degree-one columns nearly orthogonal to V inside ker A.
    normalized = V.astype(float)
    normalized /= np.max(np.abs(normalized), axis=0)
    T = null_space(normalized.T @ gram @ k)
    return K @ np.rint(T*2**24).astype(np.int64).astype(object)


def basis_proposal(G, A, B, y):
    """Suggest X, Z, d for the Laurent change (X + g Z) diag(g^(-d)).

    Kernel directions in K are assigned degree one. Those in the kernel
    of the second-order Schur complement are assigned degree two, and
    receive the first-order correction W. All auxiliary choices are
    dispensable for soundness. Only the exact congruence below matters.
    """
    n = len(G)
    p, K = kernel_proposal(integers(A))
    if not p or not K.shape[1]:
        degree = 0 if p else 1
        return np.eye(n, dtype=object), np.zeros_like(A), [degree]*n

    F = integers(K)
    H = integers(A[np.ix_(p, p)])
    D = integers(B[p, :])*F
    correction = -H.solve(D)
    J = fmpq_mat((F.transpose()*integers(G)*F)*y) + D.transpose()*correction
    q, T = kernel_proposal(J.numer_denom()[0])
    U = K[:, q]
    V = K @ T
    W = np.zeros_like(V)
    if V.shape[1]:
        W0, denominator = (correction*integers(T)).numer_denom()
        W[p, :] = array(W0)
        V *= index(denominator)
        for i in range(V.shape[1]):
            scale = gcd(*V[:, i], *W[:, i])
            V[:, i] //= scale
            W[:, i] //= scale
        U = adjusted_complements(G, K, V, W)
    S = null_space(K.astype(float).T @ G.astype(float))
    S = np.rint(S*2**20).astype(np.int64).astype(object)
    X = np.hstack((S, U, V))
    Z = np.hstack((np.zeros((n, n-V.shape[1]), dtype=object), W))
    degrees = [0]*len(p) + [1]*len(q) + [2]*V.shape[1]
    return X, Z, degrees


def coefficients(G, A, B, y, cost):
    """Check all negative powers cancel and return H_0,...,H_4."""
    n = len(G)
    X, Z, d = basis_proposal(G, A, B, y)
    require(X.shape == Z.shape == (n, n) and len(d) == n
            and all(type(i) is int and 0 <= i <= 2 for i in d), "shape")
    basis = [integers(X), integers(Z)]
    result = [fmpz_mat(n, n) for _ in range(7)]
    for k, form in [(0, A), (1, B), (2, y*G), (4, -cost*G)]:
        T = integers(form)
        for i, left in enumerate(basis):
            L = left.transpose()*T
            for j, right in enumerate(basis):
                result[k+i+j] += L*right

    shift = np.add.outer(d, d)
    H = [np.zeros((n, n), dtype=object) for _ in range(5)]
    for j, Q in enumerate(result):
        data = array(Q)
        require(not np.any(data[shift > j]) and not np.any(data[shift < j-4]),
                "nonzero Laurent coefficient outside degrees 0 to 4", j)
        for r in range(5):
            cond = shift == j-r
            H[r][cond] = data[cond]
    return H


def weight(i, j, a, b, d):
    """Coefficient of s^(4-j)t^j in d^(4-i)(a*s+b*t)^i(s+t)^(4-i).

    Multiply by 12/binom(4,j) for the common Bernstein normalization.
    """
    factor = exact_div(12, comb(4, j))*d**(4-i)
    return factor*sum(comb(i, r)*a**(i-r)*b**r*comb(4-i, j-r)
                      for r in range(min(i, j)+1))


def bernstein(G, A, B, y, cost=4, partition=(0, 1)):
    """Certify each quartic Bernstein matrix on a partition of [0,1/6]."""
    require(len(partition) >= 2 and partition[0] == 0, "partition start")
    require(all(type(v) is int for v in partition), "integer partition")
    d = 6*partition[-1]
    H = coefficients(G, A, B, y, cost)
    for a, b in zip(partition, partition[1:]):
        require(a < b, "partition order")
        # Cover [a/d,b/d]. All five coefficients must be positive.
        for j in range(5):
            C = sum(H[i]*c for i in range(5) if (c := weight(i, j, a, b, d)))
            positive(C)
    return 5*(len(partition)-1)
