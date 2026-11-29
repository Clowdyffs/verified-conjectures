"""Exact coefficientwise cycle test for all real noise values in an interval.

Run directly for a test of the printed grid potentials in Bresler--Guo--Polyanskiy.
Only the Python standard library is used.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, lcm
from layers import GATES

def words(n):
    return list(product(range(3), repeat=n))

def convolution(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return out

@lru_cache(None)
def edge_pair(gate,left,right,numerator,denominator):
    """Each incoming wire independently copies or resets. 2 denotes unknown."""
    g=GATES[gate]
    weight=[0,0,0]
    for i,a in [(left,denominator-2*numerator),(0,numerator),(1,numerator)]:
        for j,b in [(right,denominator-2*numerator),(0,numerator),(1,numerator)]:
            values={g(x,y) for x in ((0,1) if i==2 else (i,)) for y in ((0,1) if j==2 else (j,))}
            weight[next(iter(values)) if len(values)==1 else 2]+=a*b
    assert sum(weight)==denominator**2
    return tuple(weight)

def mixed_pair(gate,x,y,a,b,d):
    # An edge alternates between the laws at a/d and b/d. The middle
    # coefficient is recovered exactly by evaluating both edges at their midpoint.
    lo=edge_pair(gate,x,y,a,d)
    hi=edge_pair(gate,x,y,b,d)
    mid=edge_pair(gate,x,y,a+b,2*d)
    return [(l,m-l-h,h) for l,m,h in zip(lo,mid,hi)]

@lru_cache(None)
def kernel(gate,n,lo,hi):
    d=lcm(lo.denominator,hi.denominator)
    a,b=int(lo*d),int(hi*d)
    pairs={(x,y):mixed_pair(gate,x,y,a,b,d) for x,y in words(2)}
    targets=words(n)
    transitions=[]
    for s in words(n+1):
        row=[]
        for t in targets:
            poly=[1]
            for i,child in enumerate(t):
                poly=convolution(poly,pairs[s[i:i+2]][child])
            row.append(poly)
        transitions.append(row)
    return d**(2*n), transitions

def cycles_nonnegative(n, weights):
    # All vertex distances start at zero, the same as a zero-cost supersource.
    count=3**n
    dist=[0]*count
    edges=[(i//3,i%count,w) for i,w in enumerate(weights)]
    for _ in range(count):
        changed=False
        for u,v,w in edges:
            if dist[v]>dist[u]+w:
                dist[v]=dist[u]+w
                changed=True
        if not changed: return True
    return False

def test(gate,n,lo,hi,pol):
    """Affine weights in lexicographic order. Return coefficient indices with negative cycles."""
    pol=[tuple(map(Q,line)) for line in pol]
    den=lcm(*(z.denominator for c in pol for z in c),lo.denominator,hi.denominator)
    scale=den**2
    w=[[int(scale*(u+v*p)) for p in [lo,hi]] for u,v in pol]
    mass,rows=kernel(gate,n,lo,hi)
    degree=2*n+1
    drift=[[] for _ in range(degree+1)]
    lower=[[],[]]
    for i,(s,row) in enumerate(zip(words(n+1),rows)):
        pref=i//3
        for j in range(2):
            lower[j].append(w[pref][j]-int(s[0]==2)*scale)
        positive=convolution(w[pref],[mass*comb(2*n,k) for k in range(2*n+1)])
        for child,poly in enumerate(row):
            for k,c in enumerate(convolution(w[child],poly)):
                positive[k]-=c
        for k,val in enumerate(positive):
            drift[k].append(val)
    return ([k for k,v in enumerate(lower) if not cycles_nonnegative(n,v)],
            [k for k,v in enumerate(drift) if not cycles_nonnegative(n,v)])

def published(gate):
    # Positive common denominator in (28) may be dropped; we test domination afresh.
    if gate=='NAND':
        coeff=[(0,-1),(2,3),(0,4),(2,2),(2,2),(0,1),(1,1),(1,-1),(2,0),(2,Q(3,2)),
               (1,Q(223,108)),(1,Q(439,108)),(1,2),(2,-4),(1,Q(73,432)),(2,-1),
               (1,-4),(2,-Q(29,48)),(2,-1)]
    elif gate=='IMP':
        coeff=[(40,Q(6175,38)),(80,Q(611,19)),(40,0),(80,0),(80,Q(200,19)),
               (80,-Q(1611,19)),(40,-1),(80,0),(80,Q(7521,38)),(120,Q(11807,38)),
               (40,0),(80,0),(80,0),(-40,Q(1481,38)),(-40,-Q(2941,38)),(-20,-Q(747,19)),
               (-19,0),(10,Q(2373,19)),(40,Q(5138,19))]
    it=iter(coeff)
    return [next(it) if 2 in s else (0,0) for s in words(3)]

if __name__ == "__main__":
    for gate in ("NAND", "IMP"):
        for i in range(10):
            failures = test(gate, 3, Q(i,20), Q(i+1,20), published(gate))
            if failures != ([], []):
                raise SystemExit(f"{gate} interval {i} failed coefficient checks {failures}")
        print(f"{gate}: ten closed intervals cover [0,1/2]; every coefficient cycle check passed.")
