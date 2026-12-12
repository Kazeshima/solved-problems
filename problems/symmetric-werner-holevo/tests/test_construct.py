"""Exercise the public matrix generator separately from the exact proofs."""
import unittest
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import isclose

from construct import entries, exact_entries, size


class GeneratorTests(unittest.TestCase):
    def assert_close(self, z: complex, w: complex) -> None:
        self.assertAlmostEqual(abs(z - w), 0.0, delta=2e-10)

    def verify_basis(self, n: int) -> None:
        # Accumulate the coefficient matrix of the channel on upper-triangle
        # coordinates. Symmetry gives every other coefficient by reflection.
        gram = defaultdict(complex)
        for t in range(size(n)):
            mat = entries(n, t)
            rows = defaultdict(list)
            for (a, b), z in mat.items():
                self.assertTrue(0 <= a < n and 0 <= b < n)
                self.assertEqual(mat[b, a], z)
                rows[a].append((b, z))
            self.assertEqual(len(rows), n)
            for i, row in rows.items():
                if n % 2 == 0:
                    self.assertEqual(len(row), 1)
                elif n >= 13:
                    self.assertLessEqual(len(row), 4)
                self.assertTrue(isclose(sum(abs(z)**2 for _, z in row), 1, abs_tol=1e-12))
            for i, k in combinations(range(n), 2):
                self.assert_close(sum(z * mat.get((k, j), 0j).conjugate() for j, z in rows[i]), 0)
            upper = sorted((ab, z) for ab, z in mat.items() if ab[0] <= ab[1])
            for (ab, z), (cd, u) in combinations_with_replacement(upper, 2):
                gram[ab, cd] += z * u.conjugate()
        for ab in combinations_with_replacement(range(n), 2):
            self.assert_close(gram.pop((ab, ab)), n if ab[0] == ab[1] else n/2)
        self.assertTrue(all(abs(v) < 2e-10 for v in gram.values()))

    def test_map_on_matrix_units(self):
        for n in range(1, 28):
            with self.subTest(n=n):
                self.verify_basis(n)

    def test_large_indices(self):
        for n in (64, 69, 71, 73, 99, 101, 105, 127, 131):
            for t in (0, n, 2*n-1, 2*n, size(n)-1):
                with self.subTest(n=n, term=t):
                    raw = exact_entries(n, t)
                    self.assertTrue(all((48*n) % z.turns.denominator == 0
                                        and 0 <= z.turns < 1 and z.d in (1, 2, 3, 7)
                                        for z in raw.values()))
                    self.assertEqual({i for i, _ in raw}, set(range(n)))
                    self.assertTrue(all(raw[j, i] == z for (i, j), z in raw.items()))

    def test_bad_arguments(self):
        for pair in ((0, 0), (3, 6), (11, -1), (12, 0.5), (False, 0)):
            with self.assertRaises(ValueError):
                entries(*pair)
        for n in (3, 5, 7, 9, 11):
            with self.assertRaises(ValueError):
                exact_entries(n, 0)


if __name__ == "__main__":
    unittest.main()
