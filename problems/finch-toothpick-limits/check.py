"""Reproduce the two covers and test the original lattice processes.

Run with Python 3.10 or later, without -O. No downloads or extra packages.
"""

from collections import Counter
import hashlib
from math import comb, isqrt
from pathlib import Path
import re


# SHA-256 of comma-separated decimal terms, ASCII, no final newline.
# Robert Price's https://oeis.org/A260239/b260239.txt at indices 0..291.
PRICE_POSITIONS = "18829ba604a58c53cd12a3d19da77ddb93f3e95e0494df6df827b5b28b73dc7a"
# https://oeis.org/A195853 terms 0..47, https://oeis.org/A261313 terms 0..86.
DIGITS_T = "af172a8cb39a1c24b7478c02aab548f1c781ee796b33cbe3ce8d802d5df16465"
DIGITS_U = "32660ae558a249723b6ce62d3805d0f62218fedeb101ea2efb6ab8617a14c7e0"


def digest(values):
    return hashlib.sha256(",".join(map(str, values)).encode("ascii")).hexdigest()


def hull(r):
    """Exposed vertices. Aggregate slopes below N/2, discard slopes above 4*N."""
    n = 1 << r
    x, y = n, n*n
    events = Counter()
    q = 1
    for k in range(1, r+1):
        q *= 3
        if 2*q < n:
            x += 1
            y += q
        elif q <= 4*n:
            events[q] += 1
        d = 3*q
        b = min(r-k, max(0, r-d.bit_length()))
        x += (1 << b)-1
        y += d*((1 << (2*b))-1)//3
        for e in range(b, r-k):
            slope = d << e
            if slope > 4*n:
                break
            assert 2*slope >= n
            events[slope] += 1 << e
    yield x, y
    for slope, step in sorted(events.items()):
        x += step
        y += slope*step
        yield x, y


def best(points, c):
    """Minimize (4*A(x)-c)/x^2 by cross multiplication. Keep all ties."""
    p, v, tied = 1, None, []
    for x, y in points:
        u = 4*y-c
        z = -1 if v is None else u*p*p-v*x*x
        if z < 0:
            p, v, tied = x, u, []
        if z <= 0:
            tied.append((x, y))
    return tied


def profile(n):
    """Use the highest nonzero bit first. Return A(n)."""
    total, w = 0, 1
    while n:
        p = n.bit_length()-1
        total += w << (2*p)
        n -= 1 << p
        w *= 3
    return total


def cut(m, scale, limit, target=None):
    """Breadth-first proof with integer arithmetic. Abort if depth runs out."""
    level = [(1, 1, 3)]
    depth = total = kept = 0
    while level:
        assert depth <= limit
        children = []
        total += len(level)
        for p, a, w in level:
            if m*(p+1)**2 <= scale*a:
                continue
            if target:
                z, d = target
                if z << depth <= p*d and (p+1)*d <= (z+1) << depth:
                    kept += 1
                    continue
            children.extend([(2*p, 4*a, w), (2*p+1, 4*a+w, 3*w)])
        depth += 1
        level = children
    return depth-1, total, kept


def certificate(digits):
    r = 4*digits-1
    winners = best(hull(r), 0)
    assert len(winners) == 1
    p, a = winners[0]
    assert profile(p) == a and p.bit_length() == r+1
    scale = 10**digits
    m = (2*scale*a)//(3*p*p)
    assert 2*scale*a < 3*(m+1)*p*p
    depth, total, _ = cut(3*m, 2*scale, r)
    print(f"{digits} decimal places of T, depth {depth}, {total} nodes")
    assert (2*m)//10 == (2*m+1)//10
    print(f"T  0.{m}")
    print(f"U  0.{2*m//10}")
    if digits >= 101:
        d = 10**(digits-1)
        z = (p*d) >> r
        depth, total, kept = cut(a, p*p, r, (z, d))
        print(f"Localization depth {depth}, {total} nodes, {kept} retained cylinders")
        print(f"z  {(z//d)}.{z%d:0100d}")
    return m, p, a, z


def greedy(r, slope):
    x, w = 1, 3
    for i in reversed(range(r-1)):
        high = slope >= 3*w << i
        x = 2*x+high
        if high:
            w *= 3
    return 2*x+1


def check_minima():
    positions = []
    for r in range(292):
        points = list(hull(r))
        if r <= 14:
            assert all(profile(x) == y for x, y in points)
        u = best(points, 1)
        assert len(u) == (2 if r == 2 else 1)
        x, y = u[0]
        assert x % 2 == 1 and profile(x) == y
        positions.append(x)
        if 1 <= r <= 14:
            candidates = {greedy(r, 0)}
            candidates.update(greedy(r, 3**i << j) for i in range(r+1) for j in range(r+1))
            for c in (0, 1):
                exhaustive = best(((n, profile(n)) for n in range(1 << r, 2 << r)), c)
                assert best(points, c) == exhaustive
                assert best(((n, profile(n)) for n in sorted(candidates)), c) == exhaustive
    assert digest(positions) == PRICE_POSITIONS
    print("Both minimization algorithms agree with exhaustive search for r=1..14.")
    print("First U minimizer agrees with A260239 at all 292 tabulated indices.")


def sticks(stop):
    """Grow perpendicular sticks at exposed endpoints. Keep both orientations."""
    used = set()
    centers = set()
    frontier = {(0, 0): 0}  # vertical 0, horizontal 1
    counts = [0]
    for _ in range(stop):
        pending = {}
        for (x, y), d in frontier.items():
            assert (x, y) not in centers and (x+y) % 2 == d
            centers.add((x, y))
            used.add((x, y))
            for s in (-1, 1):
                q = x+s*d, y+s*(1-d)
                if q in used:
                    pending.pop(q, None)
                else:
                    pending[q] = 1-d
                used.add(q)
        frontier = pending
        counts.append(len(centers))
    return counts


def lattice(d, stop, extra=False):
    """Direct incidence updates. No use of the digital or doubling laws to grow."""
    dirs = [tuple(s*int(i == j) for j in range(d)) for i in range(d) for s in (-1, 1)]
    if extra:
        dirs.extend([(1,)*d, (-1,)*d])
    q = len(dirs)-1
    live = set()
    new = {(0,)*d}
    touches = Counter()
    states = []
    total = 0
    for stage in range(1, stop+1):
        live.update(new)
        total += q**(stage-1).bit_count()
        assert q*len(live)+1 == (q+1)*total
        if stage % 2 == 0:
            s = states[stage//2-1]
            doubled = {tuple(2*i for i in x) for x in s}
            mids = {tuple(i+j for i, j in zip(x, y)) for x in doubled for y in dirs}
            assert doubled.isdisjoint(mids)
            assert live == doubled | mids
        states.append(live.copy())
        frontier = set()
        for x in new:
            for y in dirs:
                v = tuple(i+j for i, j in zip(x, y))
                if v not in live:
                    touches[v] += 1
                    frontier.add(v)
        new = {v for v in frontier if touches[v] == 1}
    name = "plus body diagonal" if extra else "coordinate directions"
    print(f"Dimension {d}, {name}, {stop} stages, {len(live)} final live cells.")
    return [0]+list(map(len, states))


def direct():
    t = sticks(256)
    u = lattice(2, 128)
    lattice(3, 32)
    assert lattice(4, 16) == lattice(3, 16, True)
    for i, y in enumerate(u[1:], 1):
        assert 4*profile(i) == 3*y+1 and y < 2*t[i]
    for i in range(1, 257):
        k = 1 << (i.bit_length()-1)
        if i == k:
            assert 3*t[i] == 2*i*i+1
        else:
            assert t[i]+1 == t[k]+2*t[i-k]+t[i-k+1]
    print("Toothpick recurrence agrees with 256 stages of direct endpoint growth.")


def discrepancy():
    limit = 1 << 17
    a, b = [0], [0]
    peak = 0
    for i in range(1, limit+1):
        r = i.bit_length()-1
        k = 1 << r
        a.append(a[-1]+3**(i-1).bit_count())
        b.append(k*k if i == k else k*k+2*b[i-k]+b[i-k+1])
        assert a[i] <= b[i]
        peak = max(peak, b[i]-a[i])
        if i != k:
            continue
        assert peak <= a[k]-a[k-r]
        h = isqrt(r)+1
        t = r//3
        s = t.bit_length()
        assert s <= r
        lens = a[k]-a[k-t]
        hi = a[k]-a[k-h]
        assert peak >= b[k-t]-a[k-t]
        assert (peak-lens)*9*h*h <= hi*(9*h*h+2*r+(r-3*t)**2)
        assert (lens-b[k-t]+a[k-t])*9*h*h <= hi*(9*h*h+2*(r-s)+(r-s-3*t)**2)
        for n in {0, 1, k//3, k-1, k-t, k}:
            expected = sum(comb(r, j)*2**(r-j)*a[min(k, n+j)] for j in range(r+1))
            assert 3**r*b[n] <= expected
    print(f"Peak and binomial bounds through 2^17, final peak {peak}.")


def drift():
    for q in (1, 2, 3, 5, 7, 9):
        a = [0, 1]
        f = [0, 1]
        used = 0
        for r in range(10):
            k = 2**r
            h = (r*r+2*r) % 5
            z = (q+1)**r
            for j in range(1, k):
                a.append(z+q*a[j])
                u, v = f[max(0, j-h)], f[min(k, j+h)]
                assert u <= v
                # Shift monotonically here. The theorem needs no monotonicity of f.
                f.append(z+(q-1)*u+v)
            a.append(z*(q+1))
            f.append(z*(q+1))
            used += h
            for i in range(2*k+1):
                assert a[max(0, i-used)] <= f[i] <= a[min(2*k, i+used)]
                assert abs(a[i]-f[i]) <= a[-1]-a[max(0, 2*k-used)]
            if 2*k <= 128:
                for i in range(2*k+1):
                    for j in range(2*k+1):
                        assert a[i]+a[j] <= a[min(i+j, 2*k)]+a[max(i+j-2*k, 0)]
    print("Checked drift envelopes through 1024 and cyclic inequalities through 128 for six q.")


def check_digits():
    m, p, a, z = certificate(101)
    assert digest(str(m)[:48]) == DIGITS_T
    assert digest(str(2*m)[:87]) == DIGITS_U
    root = Path(__file__).parent / "Finch"
    sources = (root / "Digits.lean").read_text(encoding="utf-8")
    sources += (root / "Location.lean").read_text(encoding="utf-8")
    for name, value in (("m101", m), ("p101", p), ("a101", a), ("z100", z),
                        ("u100", 2*m//10)):
        matched = re.search(r"def " + name + r" : ℕ :=\s*(\d+)", sources)
        assert matched and int(matched[1]) == value
    print("Both OEIS digit lists and all five Lean certificate constants agree.")
    m2, _, _, z2 = certificate(1001)
    assert m2//10**900 == m and z2//10**900 == z


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    direct()
    discrepancy()
    drift()
    check_minima()
    check_digits()
