"""Exhaust the two-word by nineteen-word example using raw source masks.

This check never uses gap lists or a characterization of the minimum
degree. It is independent of the Lean proof. No third-party packages.
"""

from collections import Counter
from itertools import combinations, product


def base_words():
    for length in (2, 4, 6):
        for bits in product("01", repeat=length):
            word = "".join(bits)
            if word.count("1") == 2 and ("0" not in word or "00" in word):
                yield word


def shuffles(inserted, base):
    """Enumerate all masks, including distinct masks for the same output."""
    size = len(inserted) + len(base)
    for positions in combinations(range(size), len(inserted)):
        consume = iter(base)
        supply = iter(inserted)
        word = "".join(next(supply if i in positions else consume) for i in range(size))
        cost = sum(i - 1 not in positions for i in positions)
        yield word, cost


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def main():
    inserted = ("0", "000")
    bases = tuple(base_words())
    require(len(bases) == 19, "wrong number of bases")
    degrees = {}
    second = set()
    singleton_spectra = Counter()
    count = 0
    for u, v in product(inserted, bases):
        local = {}
        for word, cost in shuffles(u, v):
            count += 1
            local[word] = min(local.get(word, cost), cost)
            degrees[word] = min(degrees.get(word, cost), cost)
        spectrum = tuple(sorted(set(local.values())))
        require(spectrum == tuple(range(1, len(u) + 1)), (u, v, spectrum))
        singleton_spectra[spectrum] += 1
        second.update(word for word, k in local.items() if k == 2)

    require(set(degrees.values()) == {1, 3}, "wrong spectrum")
    require((count, len(degrees), len(second)) == (1498, 70, 54), "incorrect mask or output counts")
    require([w for w in degrees if degrees[w] == 3] == ["01010"], "wrong exception")
    require(second and all(degrees[w] == 1 for w in second), "erasure failed")
    print(f"{count} masks across {len(inserted) * len(bases)} source pairs")
    print(f"Singleton spectra and frequencies: {dict(singleton_spectra)}")
    print(f"{len(second)} distinct singleton degree-2 outputs all drop to degree 1")
    print(f"Distinct outputs by minimum degree: {dict(sorted(Counter(degrees.values()).items()))}")
    print("Unique degree-3 word: 01010")


if __name__ == "__main__":
    main()
