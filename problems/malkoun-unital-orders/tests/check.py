"""Check the real trace identity by literal expansion of noncommuting words."""
from collections import Counter
from itertools import permutations


class Polynomial(dict):
    """Integer coefficients. Multiplication concatenates words."""

    def __add__(self, other):
        out = Counter(self)
        out.update(other)
        return Polynomial((key, v) for key, v in out.items() if v)

    def __neg__(self):
        return Polynomial((key, -v) for key, v in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __rmul__(self, n):
        if not isinstance(n, int):
            return NotImplemented
        return Polynomial((key, n*v) for key, v in self.items() if n*v)

    def __mul__(self, other):
        out = Counter()
        for u, a in self.items():
            for v, b in other.items():
                out[u+v] += a*b
        return Polynomial((key, v) for key, v in out.items() if v)

    def adjoint(self):
        return Polynomial((key[::-1], v) for key, v in self.items())

    def trace(self):
        out = Counter()
        for word, c in self.items():
            if word:
                # The four letters are Hermitian. Real trace permits reversal.
                key = min(t[i:]+t[:i] for t in (word, word[::-1]) for i in range(len(t)))
            else:
                key = ""
            out[key] += c
        return out


unit, A, B, X, Y = (Polynomial({s: 1}) for s in ("", "A", "B", "X", "Y"))
C = unit - A - B
T = A*A + B*B + C*C
L = unit + 6*(A*A*A + B*B*B + C*C*C)
channel = A*X*A + B*X*B + C*X*C
target = 360*(Y*Y) + 72*(X*L*X*T) - 360*(Y*(T*X+channel))


def packet(a, b, c):
    u = 2*a-b-c
    v = c-b
    z = 2*(X-3*Y)
    p = (
        z + 3*u*X - 2*X*u - u*X*u + 3*v*X*v,
        z + 2*u*X - X*u + 2*u*X*u,
        z + u*X*u + 3*v*X*v - u*X*v + v*X*u,
        2*v*X - X*v - 2*u*X*v,
        -v*X + u*X*v + v*X*u,
    )
    return sum((w*a*r*r.adjoint() for w, r in zip((1, 1, 3, 3, 3), p)), Polynomial())


def main():
    squares = sum((packet(a, b, c) for a, b, c in permutations((A, B, C))), Polynomial())
    s, t = squares.trace(), target.trace()
    keys = s.keys() | t.keys()
    assert s == t
    assert squares != target  # Omitting the trace must not pass.
    assert (squares - A*Y*Y).trace() != t
    print("Five squares x six permutations. Noncommutative expansion passed.")
    print("Words on the two sides:", len(squares), len(target))
    print("Real trace classes checked:", len(keys), "nonzero:", sum(bool(t[k]) for k in keys))


if __name__ == "__main__":
    main()
