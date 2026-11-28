"""Exact, independent replay of the cubic witness and bounded cyclic Sidon examples."""
from collections import deque
from itertools import combinations_with_replacement, product

def verify(n, m, landmarks):
    vertices = list(product(range(n), range(m)))
    # Distances by ordinary graph BFS, independently for each landmark
    patterns = {v: set() for v in vertices}
    for x, i in landmarks:
        distances = {(x, i): 0}
        queue = deque(distances)
        while queue:
            a, j = queue.popleft()
            nbrs = [((a+1)%n,j), ((a-1)%n,j)] + [(a,b) for b in range(m) if b!=j]
            assert len(set(nbrs)) == m+1
            for w in nbrs:
                if w not in distances:
                    distances[w] = distances[a,j]+1
                    queue.append(w)
        assert len(distances) == len(vertices)
        for (a,j), r in distances.items():
            assert r == min((a-x)%n, (x-a)%n) + (i!=j)
            patterns[a,j].add(r)
    assert len({tuple(sorted(s)) for s in patterns.values()}) == len(vertices)
    return [sum(1<<r for r in patterns[v]) for v in vertices]

def compact_sites(size):
    # Small greedy ruler, unlike the proof's explicit integer polynomial family.
    ruler, sums = [], set()
    candidate = 0
    while len(ruler) < size:
        new = {candidate + x for x in ruler} | {2*candidate}
        if sums.isdisjoint(new):
            sums.update(new)
            ruler.append(candidate)
        candidate += 1
    sites = [2*x for x in ruler]
    period = 2*max(sites)+2
    assert len({(a+b)%period for a,b in combinations_with_replacement(sites,2)}) == size*(size+1)//2
    return period, sites

if __name__ == "__main__":
    marks = [(0,1),(1,0),(6,0),(7,0),(7,1),(8,1)]
    cubic = verify(11, 2, marks)
    assert cubic == [50,125,101,114,122,100,124,56,60,24,94,44,111,102,39,87,22,47,12,30,28,62]
    print("Cubic prism: 22 vertices, 6 landmarks, 22 distinct distance sets.")
    for m in (3,4,5):
        n, sites = compact_sites(3*m)
        verify(n, m, [(q,j//3) for j,q in enumerate(sites)])
        print(f"Degree {m+1}: {n*m} vertices, {len(sites)} landmarks, {n*m} distinct distance sets.")
