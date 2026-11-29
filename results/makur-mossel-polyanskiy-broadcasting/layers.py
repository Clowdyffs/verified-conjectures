"""Finite grid laws as polynomials in edge-flip odds, with integer coefficients."""
from collections import Counter
from fractions import Fraction
import sys
from itertools import product
from math import comb

GATES = {"AND": lambda x,y: x & y, "NAND": lambda x,y: 1-(x & y),
         "XOR": lambda x,y: x ^ y, "IMP": lambda x,y: (1-x) | y}


def next_layer(law, gate, left=int, right=int):
    # c_j counts edge assignments with j flips. Each step adds 2*width edges.
    width = len(next(iter(law)))
    new = {}
    for row, coeff in law.items():
        choices = [[(left(row[0]),0),(left(1-row[0]),1)]]
        for x,y in zip(row,row[1:]):
            choices.append([(gate(x^a,y^b),a+b) for a,b in product(range(2), repeat=2)])
        choices.append([(right(row[-1]),0),(right(1-row[-1]),1)])
        branches = Counter((tuple(bit for bit,_ in t),sum(n for _,n in t)) for t in product(*choices))
        for (word,n),m in branches.items():
            out = new.setdefault(word,[0]*(len(coeff)+2*width))
            for j,c in enumerate(coeff):
                out[j+n] += m*c
    edges = width*(width+1)
    assert [sum(v[j] for v in new.values()) for j in range(edges+1)] == [comb(edges,j) for j in range(edges+1)]
    return new


def layer_tv(difference, p):
    edges=len(next(iter(difference.values())))-1
    a,b=p.numerator,p.denominator
    weights=[a**j * (b-a)**(edges-j) for j in range(edges+1)]
    return Fraction(sum(abs(sum(x*y for x,y in zip(c,weights))) for c in difference.values()),2*b**edges)


def boundary_rows():
    """Every conditional row probability, encoded as a numerator over d^(k(k+1))."""
    for gate_code, left_code, right_code in product(range(16), range(4), range(4)):
        def gate(a, b):
            return (gate_code >> (2*a+b)) & 1

        def left(a):
            return (left_code >> a) & 1

        def right(a):
            return (right_code >> a) & 1

        laws = [{(b,): [1]} for b in (0, 1)]
        for depth in range(1, 4):
            laws = [next_layer(law, gate, left, right) for law in laws]
            edges = depth*(depth+1)
            for denominator in (3, 4, 10):
                weights = [(denominator-1)**(edges-i) for i in range(edges+1)]
                for law in laws:
                    numerators = [sum(c*w for c, w in zip(law.get(row, ()), weights))
                                  for row in product(range(2), repeat=depth+1)]
                    if sum(numerators) != denominator**edges:
                        raise ArithmeticError("Whole-layer law failed normalization")
                    yield ",".join(map(str, numerators))


if __name__ == "__main__":
    if sys.argv[1:] == ["--boundaries"]:
        for row in boundary_rows():
            print(row)
        sys.exit(0)
    # AND's deterministic forced zero blocks an unknown input. XOR's root
    # coefficient is Pascal's triangle mod 2, including identity endpoints.
    for k in range(1,5):
        root = [comb(k,j)%2 for j in range(k+1)]
        prev = [comb(k-1,j)%2 for j in range(k)]
        assert root == [prev[0]]+[a^b for a,b in zip(prev,prev[1:])]+[prev[-1]]
    for name,gate in GATES.items():
        laws = [{(s,):[1]} for s in (0,1)]
        for k in range(1,5):
            laws = [next_layer(law,gate) for law in laws]
            diff = {y:[b-a for a,b in zip(laws[0][y],laws[1][y])] for y in laws[0]}
            print(name,k,*(layer_tv(diff,p) for p in [Fraction(1,100),Fraction(1,10),Fraction(1,4)]))
            if k == 2 and name == "NAND":
                print("NAND k=2 coefficients of the root-1 minus root-0 law in the flip-count basis:")
                for y,c in sorted(diff.items()):
                    print("".join(map(str,y)),*c)
