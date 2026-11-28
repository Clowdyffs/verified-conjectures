E = [(0,3),(0,5),(0,7),(1,2),(1,4),(1,7),(2,5),
     (2,6),(3,4),(3,6),(4,6),(4,7),(5,6),(5,7)]
I, V = 10000, range(8)
for mask in range(1 << len(E)):
    D = [[0 if i == j else I for j in V] for i in V]
    d = 16 if mask & 1 else 48
    D[0][3], D[3][0] = d, -d
    far = []
    for j, (u,v) in enumerate(E):
        if (mask >> j) & 1:
            D[u][v], D[v][u] = min(D[u][v],32), min(D[v][u],32)
        else:
            far.append((u,v))
    for k in V:
        for i in V:
            for j in V:
                if D[i][k] != I and D[k][j] != I:
                    D[i][j] = min(D[i][j], D[i][k]+D[k][j])
    assert all(D[i][i] == 0 for i in V)
    def find(k, A):
        if k == len(far):
            return [min(0, *(A[j][i] for j in V)) for i in V]
        u, v = far[k]
        for s,t in ((u,v), (v,u)):
            if A[t][s] < 33:
                continue
            B = [row[:] for row in A]
            for i in V:
                for j in V:
                    if A[i][s] != I and A[t][j] != I:
                        B[i][j] = min(B[i][j], A[i][s]-33+A[t][j])
            x = find(k+1,B)
            if x is not None:
                return x
        return None
    x = find(0,D)
    assert x is not None and x[3]-x[0] == d
    assert all((abs(x[u]-x[v])<=32) == bool((mask>>j)&1)
               for j,(u,v) in enumerate(E))
    translated = [v-min(x) for v in x]
    assert max(translated)<512
    print(sum(v << (9*i) for i,v in enumerate(translated)))
