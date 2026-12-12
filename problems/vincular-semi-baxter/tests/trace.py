"""An all-positions implementation of the two-rise test.

Choose the leftmost out-of-order pair of runs, as opposed to insertion
sort in the Lean code. Check multiplicities by actual values, even with
repeated letters. Only existence per tuple is needed in the Lean proof.
"""
from collections import Counter
from itertools import permutations, product


def runs(w):
    start = 0
    for i in range(1, len(w)):
        if w[i-1] >= w[i]:
            yield w[start:i]
            start = i
    if w:
        yield w[start:]


def flip(w):
    blocks = list(runs(w))[::-1]
    i = 0
    while i + 1 < len(blocks):
        if blocks[i][-1] < blocks[i+1][0]:
            blocks[i], blocks[i+1] = blocks[i+1], blocks[i]
            i = max(i-1, 0)
        else:
            i += 1
    v = sum(blocks, ())
    assert list(runs(v)) == blocks
    return v


def ordered(w):
    result = Counter()
    for i in range(len(w)-1):
        a, b = w[i:i+2]
        for j in range(i+2, len(w)-1):
            c, d = w[j:j+2]
            if a < c < b < d:
                result[(a, b, c, d)] += 1
            if c < a < d < b:
                result[(a, b, c, d)] += 1
    return result


def check(family):
    tested = pairs = 0
    for w in family:
        v = flip(w)
        assert flip(v) == w
        assert sorted(v) == sorted(w)
        source = ordered(w)
        assert ordered(v) == Counter({(c, d, a, b): k
                                      for (a, b, c, d), k in source.items()})
        pairs += source.total()
        tested += 1
    print(f"{tested} words, {pairs} occurrences. All checks passed.")


if __name__ == "__main__":
    print("Permutations of sizes 0 to 9")
    check(w for n in range(10) for w in permutations(range(1, n+1)))
    print("All words on five letters of lengths 0 to 8")
    check(w for n in range(9) for w in product(range(5), repeat=n))
