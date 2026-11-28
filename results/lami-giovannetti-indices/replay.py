"""Exact homogeneous Pauli-transfer calculation and simplicial positivity certificate."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
import json
import sys


class Poly(dict):
    """Integer polynomials in four variables, using base-32 packed exponents.

    Every intermediate has total degree at most 16, so key addition adds exponents.
    """
    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly({0: other})
        out = self.copy()
        for key, value in other.items():
            out[key] = out.get(key, 0) + value
        return Poly((k, v) for k, v in out.items() if v)

    __radd__ = __add__

    def __neg__(self):
        return Poly((k, -v) for k, v in self.items())

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return other + -self

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly((k, v * other) for k, v in self.items() if v * other)
        out = {}
        for a, x in self.items():
            for b, y in other.items():
                out[a+b] = out.get(a+b, 0) + x*y
        return Poly((k, v) for k, v in out.items() if v)

    __rmul__ = __mul__

    def __pow__(self, n):
        return self * self**(n-1) if n else Poly({0: 1})


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return [a[(i+1)%3]*b[(i+2)%3] - a[(i+2)%3]*b[(i+1)%3] for i in range(3)]


def compose(f, g):
    h, m, t = f
    s, a, u = g
    return h*s, [[dot(row, col) for col in zip(*a)] for row in m], [
        dot(row, u) + v*s for row, v in zip(m, t)]


def rotation(q):
    w, x, y, z = q
    s = dot(q, q)
    return s, [[s-2*(y*y+z*z), 2*(x*y-w*z), 2*(x*z+w*y)],
               [2*(x*y+w*z), s-2*(x*x+z*z), 2*(y*z-w*x)],
               [2*(x*z-w*y), 2*(y*z+w*x), s-2*(x*x+y*y)]], [0]*3


def determinant(f, sign=-1):
    s, m, t = f
    k = dot(t, t) + sum(dot(row, row) for row in m)
    cof = [cross(m[(i+1)%3], m[(i+2)%3]) for i in range(3)]
    v = [dot(col, t) for col in zip(*m)]
    return (s*s-k)**2 - 4*(sum(dot(row, row) for row in cof) + dot(v,v)
                           - 2*sign*s*dot(m[0], cof[0]))


noise = (33, [[26,0,0],[0,19,0],[0,0,17]], [2,0,9])


def three(outer, inner):
    state = noise
    for q in (inner, outer):
        state = compose(noise, compose(rotation(q), state))
    return state


def half_simplex(p, a, b):
    """Replace vertex b by the midpoint of vertices a,b. Multiply by 2^16."""
    ia, ib = 1 << (5*a), 1 << (5*b)
    out = {}
    for key, value in p.items():
        ea, eb = key//ia%32, key//ib%32
        for j in range(ea+1):
            target = key+j*(ib-ia)
            add = value*comb(ea,j) << (16-eb-j)
            out[target] = out.get(target, 0) + add
    return {k: v for k, v in out.items() if v}


def certify(p, vertices, depth=0):
    if all(v >= 0 for v in p.values()):
        assert all(p.get(16 << (5*i), 0) > 0 for i in range(4))
        return 1
    assert depth < 24, "incomplete covering"
    def distance(pair):
        a,b = pair
        return sum((u-v)**2 for u,v in zip(vertices[a],vertices[b]))
    a,b = max(combinations(range(4),2), key=distance)
    midpoint = tuple(Fraction(u+v,2) for u,v in zip(vertices[a],vertices[b]))
    children = 0
    for i,j in ((a,b),(b,a)):
        v = list(vertices)
        v[j] = midpoint
        children += certify(half_simplex(p,i,j), v, depth+1)
    return children


def replay():
    assert determinant(noise, 1) == 41388
    two = compose(noise, noise)
    assert Fraction(determinant(two),two[0]**4) == Fraction(-38990423705,52089208083)
    mixed = three((15,0,1,0), (19,0,1,0))
    val = Fraction(determinant(mixed),mixed[0]**4)
    assert val == Fraction(-1960004025837403447747745901389,97291320336557114527438066558977147)
    # For a channel preserving the xz-plane, the partial transpose in the
    # computational basis is real symmetric. Evaluate one integer vector.
    s, m, t = mixed
    a, b, c, d, e = m[0][0],m[0][2],m[2][0],m[2][2],m[1][1]
    h,k = t[0],t[2]
    pt = [[s+k+d,h+b,c,a-e],[h+b,s-k-d,a+e,-c],
          [c,a+e,s+k-d,h-b],[a-e,-c,h-b,s-k+d]]
    v = [-23,113,-59,12]
    witness = Fraction(dot(v,[dot(row,v) for row in pt]),4*s)
    assert witness == Fraction(-159865,66819951)
    print(f"v^T J^PT v = {witness}")
    q = [Poly({1 << (5*i): 1}) for i in range(4)]
    p = determinant(three(q,q))
    def exp(key):
        return [(key>>(5*i))%32 for i in range(4)]
    assert all(sum(exp(k)) == 16 for k in p)
    vertices = [tuple(int(i==j) for j in range(4)) for i in range(4)]
    leaves = []
    for sx,sy,sz in product((1,-1),repeat=3):
        signs = (1,sx,sy,sz)
        signed = {k: v*(-1)**sum(n for n,s in zip(exp(k),signs) if s==-1)
                  for k,v in p.items()}
        leaves.append(certify(signed, vertices))
    assert leaves == [63,37,22,9,37,63,9,22]
    print(f"variable-filter det(4 J^PT) = {val}")
    print(f"fixed-filter positive cover = {sum(leaves)} simplices; {len(p)} monomials")
    print("max_U n(U phi) = 3; N_U(phi) >= 4")
    if len(sys.argv) == 2:
        with open(sys.argv[1],'w') as f:
            json.dump([[*exp(k),str(v)] for k,v in p.items()], f)


if __name__ == "__main__":
    replay()
