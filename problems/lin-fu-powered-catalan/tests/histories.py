"""Separate growth-rule checks. Actions are in chronological order."""
from collections import Counter

from brute import avoid_110, inv_stats


def paths(k, n):
    if n == 0:
        yield (), k
        return
    for s, w in paths(k, n - 1):
        yield s + (None,), w + 1
        for b in range(w):
            for i in range(w - b):
                yield s + ((i, b, w - b - i - 1),), w - b


def closed(n):
    if not n:
        yield (), 0
    else:
        for t, w in paths(1, n - 1):
            yield t + ((0, w - 1, 0),), w


def tick(o):
    return o is not None and (o[0] == 0 or o[1] > 0)


def data(w, letters):
    labelled = list(zip(reversed(letters), w, strict=True))
    hits = [x for x, o in labelled if o is not None and o[2] == 0]
    births = [x for x, o in labelled if o is None]
    flags = {x for x, o in labelled if o is not None and o[:2] == (0, 0)}
    return (len(hits), sum(map(tick, w)), len(births),
            max(hits, default=0), min(births, default=1 + max(letters, default=0)), flags)


def unwrap(t):
    w = [0]
    for o in t:
        zeros = [j for j, v in enumerate(w) if not v]
        selected = set()
        if o is not None:
            i, b, r = o
            if len(zeros) != i + b + r + 1:
                raise ArithmeticError(o)
            selected = {zeros[r], *zeros[len(zeros) - b:]}
        w = [0] + [v + int(v > 0 or j in selected) for j, v in enumerate(w)]
    return tuple(w)


def check(n):
    # Sparse positive alphabet for both right-component identities.
    letters = tuple(j * j + j + 1 for j in range(n))
    frequencies = [Counter() for _ in range(4)]
    seen = set()
    for c, (count, marks) in enumerate(zip(frequencies[::2], frequencies[1::2])):
        for t, k in (paths(0, n) if c == 0 else closed(n)):
            _, b, a, p, f, flags = data(t, letters)
            d = min(p, f) if c and t else f
            a += int(c == 1 and n > 0)
            b += int(c == 0 and n > 0)
            count[k, a, b, d] += 1
            marks[a, b, d, frozenset(i for i in flags if i < d)] += 1
            if c != 1 or not t:
                continue
            e = unwrap(t[:-1])
            l, b, a, p, f, flags = data(t, range(1, n + 1))
            expected = (k, l, b, a, p, f, tuple(sorted(i for i in flags if i < f)))
            if e in seen or len(e) != n or not avoid_110(e) or inv_stats(e) != expected:
                raise ArithmeticError((e, expected, inv_stats(e)))
            if not all(0 <= v <= j for j, v in enumerate(e)):
                raise ArithmeticError(e)
            age = next((n - 1 - i for i, o in enumerate(t[:-1]) if tick(o)), 0)
            if e[-1] != age:
                raise ArithmeticError((t, age, e))
            seen.add(e)
    a, b, c, d = frequencies
    if a != c or b != d:
        raise ArithmeticError(n, a - c, c - a, b - d, d - b)
    print(n, sum(a.values()), len(a), len(b), len(seen))
    return len(seen)


if __name__ == "__main__":
    total = sum(check(n) for n in range(9))
    print("Both right-component identities checked. Nonempty histories:", total)
