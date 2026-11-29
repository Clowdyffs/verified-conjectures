"""Count the forced-centre slice retaining every three-port signature, including joined occurrences."""
from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction as Q
WORD = (0, 1, 2, 3, 1, 0, 4, 5, 6, 3, 2, 7, 6, 5, 4, 8, 9, 7, 2, 9, 8)

def one_branch():
    # Ports 0,1 at the occurrence, 2,3 at the centre. Vertices 4,5 are private.
    edges = [(0, 4), (1, 5), (4, 2), (5, 3), (4, 5)]
    table = Counter()
    for flags in product((False, True), repeat=5):
        p = list(range(6))
        for take, (u, v) in zip(flags, edges):
            if take:
                a, b = p[u], p[v]
                if a == b:
                    break
                p = [a if j == b else j for j in p]
        else:
            norm = {}
            key = tuple(norm.setdefault(j, len(norm)) for j in p[:4])
            table[key] += 64 ** (5 - sum(flags))
    return table


def three_ports():
    table = Counter()
    for (x,y,a,b), weight in one_branch().items():
        if a == b:
            continue
        v = [a if z==b else z for z in (x,y,a)]
        key=tuple(v.index(j) for j in v)
        table[key]+=weight
    separate=table[0,1,2]
    tied=Q(table[0,0,2],separate)
    low=Q(table[0,1,0],separate)
    high=Q(table[0,1,1],separate)
    triple=Q(table[0,0,0],separate)
    m=1065924
    triple=m*triple + m*(m-1)*(tied*low + tied*high + low*high)
    tied,low,high=m*tied,m*low,m*high
    triple+=(low+high)/64
    tied+=Q(1,64)
    return [Q(1),tied,low,high,triple]


def fixed(same):
    n=len(WORD)
    def port(i,s):
        return 0 if i==n-1 and s==int(not same) else 2*i+s
    steps=[];ws=three_ports()
    from math import lcm
    den=lcm(*(x.denominator for x in ws))
    zs=[int(x*den) for x in ws]
    for i,a in enumerate(WORD):
        x,y=port(i,0),port(i,1);c=2*n+a
        if i:
            for s in (0,1):
                steps.append([(64,[]),(1,[(port(i-1,s),port(i,s))])])
        steps.append(list(zip(zs,[[],[(x,y)],[(x,c)],[(y,c)],[(x,c),(y,c)]])))
    scopes=[list(dict.fromkeys(v for _,es in step for e in es for v in e)) for step in steps]
    last={v:i for i,vs in enumerate(scopes) for v in vs}
    dp={():1};live=[]
    for i,(step,vs) in enumerate(zip(steps,scopes)):
        names=list(dict.fromkeys(live+vs))
        take=[k for k,v in enumerate(names) if last[v]>i]
        opts=[(w,[(names.index(x),names.index(y)) for x,y in es]) for w,es in step]
        acc=defaultdict(int)
        for st,weight in dp.items():
            p=st+tuple(range(len(live),len(names)))
            for z,es in opts:
                labels=p
                for u,v in es:
                    a,b=labels[u],labels[v]
                    if a==b:break
                    labels=tuple(a if v==b else v for v in labels)
                else:
                    kept=[labels[k] for k in take]
                    acc[tuple(kept.index(v) for v in kept)]+=weight*z
        dp=acc;live=[names[k] for k in take]
    return dp[()]


if __name__ == '__main__':
    same_wired, cross_wired = fixed(True), fixed(False)
    assert cross_wired < same_wired
    print("same-wired", same_wired)
    print("cross-wired", cross_wired)
    print("scaled gap", cross_wired-same_wired)
