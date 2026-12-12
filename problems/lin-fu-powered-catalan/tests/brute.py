"""Direct enumeration from the definitions, with no history encoding."""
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


def per_stats(w):
    n = len(w)
    rm = [-v for v in minima(tuple(-u for u in w))]
    rises = [y for x, y in zip(w, w[1:]) if x < y]
    top = min(rises, default=n + 1)
    first = w[0] if n else 0
    early = tuple(sorted(x for x in rm if x < top))
    return (len(minima(w)), len(minima(w[::-1])), len(rm), len(rises),
            first, top, early)


def inv_stats(w):
    n = len(w)
    mex = next(i for i in range(n + 1) if i not in w)
    maxima = [j + 1 for j, v in enumerate(w) if v == j]
    rm = minima(w)
    early = tuple(sorted(x + 1 for x in rm if x < mex and w.count(x) == 1))
    return (w.count(0), len(maxima), len(rm), n - len(set(w)),
            max(maxima, default=0), mex + 1, early)


def distributions(words, avoid, stats):
    six, marked, both = Counter(), Counter(), Counter()
    seen = 0
    for w in words:
        seen += 1
        if not avoid(w):
            continue
        row = stats(w)
        six[row[:-1]] += 1
        marked[row[1:]] += 1
        both[row] += 1
    return seen, six, marked, both


def run(limit=9):
    checked = 0
    failure = None
    for n in range(limit + 1):
        p = permutations(range(1, n + 1))
        e = product(*(range(1 + i) for i in range(n)))
        u, s, t, p_all = distributions(p, avoid_23_1_4, per_stats)
        v, a, b, e_all = distributions(e, avoid_110, inv_stats)
        if u != v or u != factorial(n) or s != a or t != b:
            raise AssertionError((n, u, v, s - a, a - s, t - b, b - t))
        checked += u
        if failure is None and p_all != e_all:
            issue = min(p_all - e_all)
            failure = n, issue, p_all[issue], e_all[issue]
        print(n, u, sum(s.values()), len(s), len(t))
    print("Both distributions agree. Raw objects per side:", checked)
    print("Retaining both arity and marks first fails at:", failure)
    if limit >= 4 and failure != (4, (2, 1, 2, 2, 1, 3, (2,)), 1, 0):
        raise AssertionError(failure)
    sample = (2, 4, 3, 2, 6, 5, (4,))
    if per_stats((6, 3, 7, 2, 1, 5, 4)) != sample or inv_stats((0, 1, 2, 0, 2, 5, 3)) != sample:
        raise AssertionError("Worked split")
    return failure


if __name__ == "__main__":
    run()
