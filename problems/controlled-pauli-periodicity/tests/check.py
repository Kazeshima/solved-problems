"""Bit-level checks for the three circuits. Only Python's standard library is needed.

This is a convenience test for the formulas in the paper. All parameter values,
including the hierarchy claims, are covered independently in Lean.
"""
from itertools import product
from random import Random


def require(condition):
    if not condition:
        raise AssertionError("an expected gate identity failed")


def power(gate, t, state):
    for _ in range(t):
        state = gate(state)
    return state


def step(length):
    """Bits of a register are z_1,...,z_{L-1},p_0,a_1,p_1,...,p_{L-1}."""
    delta = (1 << (length - 1).bit_length()) - length

    def wiring(x):
        def z(i):
            return 1 if i == 0 else (x >> (i - 1)) & 1

        out = sum(z(i - 1) << (i - 1) for i in range(1, length))
        offset = length - 1
        for j in range(length):
            a = z(delta) if j == 0 else (x >> (offset - 1)) & 1
            out |= (a & z(length - 1 - j)) << offset
            if j + 1 < length:
                p = (x >> offset) & 1
                out |= (p & a) << (offset + 1)
            offset += 2
        return out

    return wiring


def check_counter(length):
    width = 3 * length - 2
    count = 1 << width
    f = step(length)
    table = [f(x) for x in range(count)]
    gate = [(b << width) | (a ^ table[b]) for a in range(count) for b in range(count)]
    m = length + (length - 1).bit_length()
    for _ in range(m - 1):
        gate = [gate[x] for x in gate]
    require(any((x ^ gate[x]) != gate[0] for x in range(len(gate))))
    gate = [gate[x] for x in gate]
    tick = (1 << (width - 1)) * (count + 1)
    require(all((x ^ gate[x]) == tick for x in range(len(gate))))
    print(f"counter L={length}, n={2*width}, m={m}, all {len(gate)} states")


def check_two(r):
    width = 2**r + 1
    mask = (1 << width) - 1

    def gate(state):
        c, a, b, x, y = state
        return c, x, y, a ^ (((y << 1) & mask) if c else 0), b ^ (0 if c else x)

    def alternate(state):
        return gate((1 - state[0], *state[1:]))

    origin = (0,) * 5
    start = (1, 0, 0, mask, 0)
    t = 2 ** (r + 2)
    require(power(alternate, t, origin) == origin)
    out = power(alternate, t, start)
    require((out[3] ^ start[3]) == 1 << (width - 1))
    require(power(gate, 2, origin) == origin)
    test = (0, 0, 0, 1, 0)
    require(power(gate, 2, test) != test)
    n = 4 * width + 1
    if r <= 1:
        for v in product(range(2), *[range(1 << width)] * 4):
            require(power(gate, 4, v) == v)
        print(f"short r={r}, n={n}, fourth power on all {2**n} states")
    else:
        require(power(gate, 4, start) == start)
        print(f"short r={r}, n={n}, selected states")


def check_three(length):
    f = step(length)
    width = 3 * length - 2
    rng = Random(7391 + length)
    limit = 1 << width
    top = limit >> 1
    t = 1 << (2 + (length - 1).bit_length() + length)

    def gate(state):
        c, a, b, s, d, x, y, w, z = state
        return c, x, y, w, z, a ^ (0 if c else z), b ^ f(x), s ^ y, d ^ (w if c else 0)

    def alternate(state):
        return gate((1 - state[0], *state[1:]))

    def states():
        if length == 1:
            yield from product(range(2), repeat=9)
        else:
            for c in (0, 1):
                yield (c,) + (0,) * 8
                for _ in range(3):
                    yield (c, *(rng.randrange(limit) for _ in range(8)))

    for v in states():
        require(power(gate, 8, v) == v)
        require(power(alternate, t, v)[1] ^ v[1] == (top if v[0] else 0))
    left = (1,) + (0,) * 8
    right = (1, 0, 0, 0, 0, 0, 1, 0, 0)
    require(power(gate, 4, left)[-1] != power(gate, 4, right)[-1])
    print(f"long L={length}, n={8*width+1}, {sum(1 for _ in states())} states")


def main():
    for length in (3, 4):
        check_counter(length)
    for r in range(8):
        check_two(r)
    for length in range(1, 8):
        check_three(length)


if __name__ == "__main__":
    main()
