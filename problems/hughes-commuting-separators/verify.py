"""Direct finite checks of the word statements. No matrices are used."""

from collections import Counter
from itertools import combinations, product


def words(alphabet, limit, empty=False):
    return ["".join(w) for n in range(0 if empty else 1, limit + 1)
            for w in product(alphabet, repeat=n)]


def commute(a, b):
    return a + b == b + a


def root(p):
    for i in range(1, len(p) + 1):
        if len(p) % i == 0 and p[:i] * (len(p) // i) == p:
            return p[:i]
    raise ValueError("the primitive root needs a nonempty word")


def one(u, v, w):
    return any(v[:i] + u + v[i:] == w for i in range(len(v) + 1))


def degree(u, v, w):
    """Minimum run count on the grid of source positions."""
    assert len(u) + len(v) == len(w)
    current = {(0, False): 0}
    for t, z in enumerate(w):
        nxt = {}
        for (i, active), val in current.items():
            j = t - i
            if i < len(u) and u[i] == z:
                s = i + 1, True
                nxt[s] = min(nxt.get(s, len(w) + 1), val + int(not active))
            if j < len(v) and v[j] == z:
                s = i, False
                nxt[s] = min(nxt.get(s, len(w) + 1), val)
        current = nxt
    return max(1, min(current.values()))


def words_after_exchange(L, a, P, b, Q, c, R):
    return (L + P + a + b + Q + c + R, L + a + b + P + Q + c + R,
            L + a + P + Q + b + c + R, L + a + P + b + c + Q + R)


def check_mask(L, a, P, b, Q, c, R, stats):
    assert commute(P, Q)
    u, v, w = a + b + c, L + P + Q + R, L + a + P + b + Q + c + R
    stats["masks"] += 1
    if degree(u, v, w) != 3:
        return
    stats["minimum"] += 1
    outputs = words_after_exchange(L, a, P, b, Q, c, R)
    fails = all(one(u, v, z) for z in outputs)
    T = root(P)
    assert root(Q) == T
    assert fails == (root(a + b) == T == root(b + c))
    if not fails:
        assert any(degree(u, v, z) == 2 for z in outputs)
        return
    stats["repaired"] += 1
    assert 0 < len(b) < len(T) and P.endswith(b)
    D = P[:-len(b)]
    assert D and P + Q == D + b + Q
    assert w == L + a + D + b + (b + Q) + c + R
    shifted = words_after_exchange(L, a, D, b, b + Q, c, R)
    assert tuple(degree(u, v, z) for z in shifted) == (2, 1, 1, 2)


def masks(alphabet, limit):
    """Choose six boundaries, allowing both exterior contexts to be empty."""
    stats = Counter()
    for n in range(5, limit + 1):
        for i, j, k, l, m, r in combinations(range(n + 1), 6):
            for letters in product(alphabet, repeat=n):
                w = "".join(letters)
                P, Q = w[j:k], w[l:m]
                if commute(P, Q):
                    check_mask(w[:i], w[i:j], P, w[k:l], Q, w[m:r], w[r:], stats)
    print(f"Alphabet {alphabet}, length <= {limit}", dict(stats))


def periodic():
    stats = Counter()
    for T in ("010", "0101x010", "01201"):
        assert root(T) == T
        for d in range(1, len(T)):
            if T[:d] != T[-d:]:
                continue
            b = T[:d]
            for i, j, k, l in product(range(1, 4), repeat=4):
                a, c = (i * T)[:-d], (j * T)[d:]
                for L, R in [("", ""), ("110", "012"), ("x", "0")]:
                    check_mask(L, a, k * T, b, l * T, c, R, stats)
    print("Periodic family", dict(stats))
    assert stats["repaired"] > 0


def two_powers(alphabet, limit, padding):
    core = words(alphabet, limit)
    contexts = words(alphabet, padding, empty=True)
    stats = Counter()
    first = None
    for x, y, T in product(core, repeat=3):
        if commute(x, T) or commute(y, T):
            continue
        stats["triples"] += 1
        found = set()
        for i in range(1, 5):
            for L, R in product(contexts, repeat=2):
                v = L + i * T + R
                w = L + x + i * T + y + R
                if one(x + y, v, w):
                    found.add(i)
                    if first is None or i > first[0]:
                        first = i, x, y, T, L, R
        assert len(found) <= 1, (x, y, T, found)
        stats["attained once"] += int(bool(found))
    print(f"Two-power test over {alphabet}", dict(stats), "example", first)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    two_powers("01", 3, 2)
    two_powers("012", 2, 1)
    masks("01", 10)
    masks("012", 8)
    periodic()
    print("All checks passed.")


if __name__ == "__main__":
    main()
