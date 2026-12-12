"""Direct enumeration from the definitions, including tests beyond the theorems."""
from collections import Counter
from itertools import permutations, product
from math import factorial


def avoid_23_1_4(w):
    # The first two pattern positions are consecutive.
    for i, (a, b) in enumerate(zip(w, w[1:])):
        if a < b:
            for j in range(i + 2, len(w) - 1):
                if w[j] < a and b < max(w[j + 1:]):
                    return False
    return True


def avoid_110(w):
    for j in range(1, len(w) - 1):
        if w[j] in w[:j] and min(w[j + 1:]) < w[j]:
            return False
    return True


def minima(w):
    return [v for i, v in enumerate(w) if all(v < u for u in w[i + 1:])]


def avoid_12_0(w):
    return not any(x < y and min(w[i + 2:]) < x
                   for i, (x, y) in enumerate(zip(w[:-2], w[1:])))


def perm_data(w):
    size = len(w)
    r = tuple(sorted(-v for v in minima(tuple(-a for a in w))))
    d = size - w[-1] if size else 0
    return (d, len(r), len(minima(w[::-1])),
            sum(a < b for a, b in zip(w, w[1:])), r)


def inv_data(w):
    # Reverse the value scale so that the minimum encodes the last letter
    # on both sides. The transformation is invertible at every fixed n.
    size = len(w)
    r = tuple(sorted(size - v for v in minima(w)))
    d = w[-1] if size else 0
    return (d, len(r), sum(i == v for i, v in enumerate(w)),
            size - len(set(w)), r, w.count(0))


def project(table, cols):
    result = Counter()
    for data, count in table.items():
        result[tuple(data[i] for i in cols)] += count
    return result


def compare(left, right, cols, fail, n, key):
    a, b = project(left, cols), project(right, cols)
    if a != b and key not in fail:
        example = min(a - b)
        fail[key] = (n, example, a[example], b[example])


def run(limit=9):
    raw = 0
    failures = {}
    for n in range(limit + 1):
        p, e, v = Counter(), Counter(), Counter()
        p_count = e_count = 0
        for w in permutations(range(1, n + 1)):
            p_count += 1
            if avoid_23_1_4(w):
                p[perm_data(w)] += 1
        for w in product(*(range(1 + i) for i in range(n))):
            e_count += 1
            if avoid_110(w):
                e[inv_data(w)] += 1
            if avoid_12_0(w):
                v[inv_data(w)] += 1
        if p_count != e_count or p_count != factorial(n):
            raise AssertionError((n, p_count, e_count))
        raw += p_count
        for a, b, cols in [(p, e, (0, 1, 2, 3)), (p, v, (0, 1)), (v, e, (0, 1, 5)), (v, e, (4, 5))]:
            x, y = project(a, cols), project(b, cols)
            if x != y:
                raise AssertionError((n, cols, x - y, y - x))
        for cols in [(4,), (4, 2), (4, 3), (4, 2, 3)]:
            compare(p, e, cols, failures, n, cols)
        for cols in [(0, 1, 2), (0, 1, 3)]:
            compare(e, v, cols, failures, n, cols)
        print(n, p_count, sum(p.values()), len(project(p, (0, 1, 2, 3))),
              len(project(e, (4, 5))), flush=True)
    print("Raw objects per family", raw)
    # Each example states a tuple, its first length and its two counts.
    expected = {
        (0, 1, 2): (4, (0, 1, 3), 1, 0),        # 110 versus 12-0
        (0, 1, 3): (4, (0, 1, 1), 1, 0),
        (4,): (9, ((6, 7, 9),), 3174, 3173),   # 23-1-4 versus 110
        (4, 2): (9, ((6, 7, 9), 2), 1056, 1055),
        (4, 3): (9, ((6, 7, 9), 5), 784, 783),
        (4, 2, 3): (9, ((6, 7, 9), 2, 5), 340, 339),
    }
    if failures != {k: v for k, v in expected.items() if v[0] <= limit}:
        raise AssertionError(failures)
    for k in failures:
        print(k, failures[k])
    return failures


if __name__ == "__main__":
    run()
