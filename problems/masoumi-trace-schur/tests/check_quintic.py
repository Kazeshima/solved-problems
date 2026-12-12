"""An exact independent checker for the degree-five trace certificate.

No numeric solver is involved.  Words are tuples of five letters, quotiented by
cyclic rotation, reversal, and simultaneous permutation of the three indices.
Symmetric positive definiteness is checked by rational Gaussian elimination.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations
import json
from pathlib import Path


LETTERS = "abcxyz"
WEIGHTS = ({"a": 1}, {"x": 1}, {"a": 4, "b": -1, "c": -1, "x": 1})


def orbit(word):
    for p in permutations(range(3)):
        t = "".join(LETTERS[p[LETTERS.index(s) % 3] + (3 if s in "xyz" else 0)] for s in word)
        for u in (t, t[::-1]):
            for i in range(5):
                yield u[i:] + u[:i]


def positive_definite(matrix):
    n = len(matrix)
    assert n > 0 and all(len(row) == n for row in matrix)
    assert all(type(a) is int for row in matrix for a in row)
    assert matrix == [list(row) for row in zip(*matrix)]
    q = [list(map(Fraction, row)) for row in matrix]
    for k in range(n):
        pivot = q[k][k]
        assert pivot > 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q[i][j] -= q[i][k] * q[k][j] / pivot


def check(cert):
    scale = cert["factor"]
    assert type(scale) is int and scale > 0
    residual = Counter()
    dimensions = []
    for block in cert["blocks"]:
        w = block["weight"]
        assert w in ("a", "x", "p")
        weight = WEIGHTS["axp".index(w)]
        gram = block["gram"]
        positive_definite(gram)
        dimensions.append(len(gram))
        basis = block["basis"]
        assert len(basis) == len(gram)
        assert all(
            len(s) == 2 and set(s) <= set(LETTERS) and type(z) is int
            for v in basis for s, z in v.items()
        )
        for i, u in enumerate(basis):
            for j, v in enumerate(basis):
                for left, r in u.items():
                    for right, s in v.items():
                        # trace W (u_i)* u_j
                        value = r * s * gram[i][j]
                        for letter, c in weight.items():
                            residual[letter + left[::-1] + right] += c * value

    for tail, z in cert["zero_terms"].items():
        assert len(tail) == 3 and set(tail) <= set(LETTERS) and type(z) is int
        # The two spectral parts p, x are orthogonal.
        for letter, c in WEIGHTS[2].items():
            residual["x" + letter + tail] += c * z

    # Subtract a^3 (a-b) (a-c) before summing over the six permutations.
    for s, c in (("aa", 1), ("ac", -1), ("ba", -1), ("bc", 1)):
        residual["aaa" + s] -= scale * c
    reduced = Counter()
    for word, c in residual.items():
        reduced[min(orbit(word))] += c
    failed = {word: c for word, c in reduced.items() if c}
    assert not failed, failed
    return dimensions, len(reduced)


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[1] / "quintic.json"
    certificate = json.loads(path.read_text(encoding="utf-8"))
    sizes, classes = check(certificate)
    print(f"Positive definite Gram blocks {sizes}. All {classes} word classes cancel.")
