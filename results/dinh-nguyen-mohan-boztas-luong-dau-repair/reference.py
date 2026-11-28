#!/usr/bin/env python3
"""Replay the two published worst-erasure bandwidths in Table II at (5,3).

All arithmetic uses polynomial bytes and the Conway polynomial 0x11d.
The explicit schemes were reconstructed locally from the reported bandwidths.
"""
import argparse
import json
from functools import reduce
from operator import xor


def multiply(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        b >>= 1
        a <<= 1
        if a & 256:
            a ^= 0x11D
    return product


def power(a, n):
    result = 1
    for _ in range(n):
        result = multiply(result, a)
    return result


def inverse(a):
    assert a
    return power(a, 254)


def product(elements):
    return reduce(multiply, elements, 1)


def span(values):
    space = {0}
    for v in values:
        space |= {w ^ v for w in space}
    return space


def rank(values):
    return len(span(values)).bit_length() - 1


def points_for(family, n):
    if family == 'ISAL':
        return list(range(n))
    assert family == 'F16' and 2 <= n <= 16
    s = power(2, 17)
    assert s == 152 and (power(s, 4) ^ s ^ 1) == 0
    return [0] + [power(s, i) for i in range(n - 1)]


# Row pairs (target value, slope) specify g(x) = target value + (x+erasure)*slope.
SCHEMES = {
    'ISAL': [
        [(1,1),(214,214),(4,4),(127,127),(3,143),(103,189),(12,6),(129,206)],
        [(1,1),(214,214),(12,12),(129,129),(5,3),(169,103),(60,20),(191,158)],
        [(1,142),(214,107),(2,1),(177,214),(70,201),(109,208),(140,143),(218,189)],
        [(1,244),(214,185),(2,245),(177,111),(166,83),(74,37),(81,166),(148,74)],
        [(1,71),(214,187),(4,1),(127,214),(143,122),(189,210),(6,245),(206,111)],
    ],
    'F16': [
        [(1,1),(78,78),(153,10),(68,214),(2,2),(156,156),(47,20),(136,177)],
        [(1,1),(152,152),(69,146),(11,215),(2,2),(45,45),(138,57),(22,179)],
        [(1,11),(214,153),(221,79),(78,69),(2,22),(177,47),(167,158),(156,138)],
        [(1,69),(78,1),(10,215),(214,221),(2,138),(156,2),(20,179),(177,167)],
        [(1,221),(152,69),(79,146),(146,215),(2,167),(45,138),(158,57),(57,179)],
    ],
}
def scaled_dual(points, primal):
    return [
        inverse(multiply(p, product(x ^ y for y in points if x != y)))
        for x, p in zip(points, primal, strict=True)
    ]


def isal_primal(points, k):
    return [inverse(product(x ^ y for y in points[:k] if x != y)) for x in points]


def paper_example():
    points = list(range(9))
    primal = isal_primal(points, 6)
    assert primal == [power(2, i) for i in (177, 177, 5, 5, 234, 234, 208, 208, 119)]
    dual = scaled_dual(points, primal)
    normalized = [multiply(x, inverse(dual[-1])) for x in dual]
    assert normalized == [power(2, i) for i in (47, 82, 171, 239, 221, 144, 75, 199, 0)]


def replay(points, p, checks, primal):
    weights = scaled_dual(points, primal)
    rows = [
        [multiply(w, v ^ multiply(slope, x ^ points[p]))
         for x, w in zip(points, weights, strict=True)]
        for v, slope in checks
    ]
    for i in range(3):
        generator = [multiply(w, power(x, i)) for w, x in zip(primal, points, strict=True)]
        for row in rows:
            assert reduce(xor, (multiply(v, w) for v, w in zip(row, generator, strict=True))) == 0
    ranks = [rank(col) for col in zip(*rows, strict=True)]
    assert ranks[p] == 8
    return ranks


def cases():
    return [dict(family=family, points=points_for(family, 5), erasure_index=p, checks=checks)
            for family, schemes in SCHEMES.items() for p, checks in enumerate(schemes)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', action='store_true', help='emit only the ten reconstructed schemes')
    args = parser.parse_args()
    if args.json:
        print(json.dumps(cases()))
        return
    paper_example()
    print('Section III-B 9,6 primal and normalized dual multipliers agree')
    for family, schemes in SCHEMES.items():
        points = points_for(family, 5)
        costs = []
        for p, checks in enumerate(schemes):
            ranks = replay(points, p, checks, [1] * 5)
            if family == 'ISAL':
                assert replay(points, p, checks, isal_primal(points, 3)) == ranks
            upper = sum(ranks) - 8
            costs.append(upper)
            print(f'{family} target {points[p]:3}: column ranks {ranks}; {upper} helper bits')
        assert max(costs) == 18
        print(f'{family} attained {costs}, worst {max(costs)}')


if __name__ == '__main__':
    main()
