"""Exact two-parity classification at (5,3). No external dependencies."""
from itertools import permutations


def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 256:
            a ^= 0x11D
    return out


def power(a, n):
    out = 1
    while n:
        if n & 1:
            out = mul(out, a)
        a = mul(a, a)
        n >>= 1
    return out


def div(a, b):
    assert b
    return mul(a, power(b, 254))


def span(xs):
    space = {0}
    for x in xs:
        space |= {y ^ x for y in space}
    return space


def map_from_basis(xs, beta, p, q):
    v = span(xs)
    w = {mul(beta, x) for x in v}
    if len(v) == 16 and v & w == {0}:
        return {x ^ y: mul(p, x) ^ mul(q, y) for x in v for y in w}
    return None


def helper_ranks(mapping, helpers, e):
    ranks = []
    for a in helpers:
        image_size = len({x ^ mul(a ^ e, mapping[x]) for x in range(256)})
        assert image_size & (image_size - 1) == 0
        ranks.append(image_size.bit_length() - 1)
    return ranks


def parameters(helpers, e):
    for ordered in permutations(helpers):
        p, q, h, d = [div(1, a ^ e) for a in ordered]
        beta = div(h ^ p, h ^ q)
        rho = div(div(d ^ p, d ^ q), beta)
        degree = next(i for i in (2, 4, 8) if power(rho, 2**i) == rho)
        assert rho not in (0, 1)
        yield ordered, p, q, beta, rho, degree


def optimum_below_18(helpers, e):
    found = []
    for ordered, p, q, beta, rho, degree in parameters(helpers, e):
        if degree == 2:
            # Here F2(rho)=F4. A must be an F4-plane.
            if power(beta, 4) == beta:
                continue
            # If beta is quartic over F4, 1,beta,beta^2,beta^3 is a basis.
            # For beta in F16 minus F4 choose a basis 1,2 over F16.
            t = power(beta, 2) if power(beta, 16) != beta else 2
            xs = [1, rho, t, mul(rho, t)]
        else:
            # Forced by the common four-term orbit in two_parity.md.
            xs = [power(rho, i) for i in range(4)]
        mapping = map_from_basis(xs, beta, p, q)
        if mapping is not None:
            ranks = helper_ranks(mapping, helpers, e)
            assert sum(ranks) <= 17
            found.append((sum(ranks), ordered, ranks, [mapping[1 << i] for i in range(8)]))
    return min(found) if found else None


def witness_for_18(helpers, e):
    # Two small families suffice for these five points. Only upper bounds use this search.
    for ordered, p, q, beta, rho, degree in parameters(helpers, e):
        for v in range(2, 256):
            if degree == 8:
                xs = [1, rho, mul(rho, rho), v]
            else:
                if power(v, 16) != v:
                    continue
                xs = [1, v, 2, mul(2, v)]
            mapping = map_from_basis(xs, beta, p, q)
            if mapping is not None:
                ranks = helper_ranks(mapping, helpers, e)
                if sum(ranks) == 18:
                    return 18, ordered, ranks, [mapping[1 << i] for i in range(8)]
    raise AssertionError("18-bit certificate not found")


def run(points, expected):
    for e, target in zip(points, expected, strict=True):
        helpers = [a for a in points if a != e]
        result = optimum_below_18(helpers, e) or witness_for_18(helpers, e)
        assert result[0] == target
        print(f"erased {e}, bandwidth {result[0]}, helper ranks {result[2]}, "
              f"map on the bit basis {result[3]}")


if __name__ == '__main__':
    z16 = power(2, 17)
    assert power(z16, 4) ^ z16 ^ 1 == 0 and power(2, 16) != 2
    run([0, 1, z16, power(z16, 2), power(z16, 3)], [18, 18, 16, 18, 18])
    run(list(range(5)), [17, 17, 17, 18, 17])
