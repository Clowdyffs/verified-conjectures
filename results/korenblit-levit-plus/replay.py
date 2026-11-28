"""Truth tables for all monotone functions on at most four named variables."""
from itertools import combinations
from collections import deque


def minima(n):
    # Construct the AND closure at each allowed OR cost. Combining formulas
    # with AND adds their two costs too, even though the root gate is free.
    cols = [sum(1 << i for i in range(2**n) if i >> k & 1) for k in range(n)]
    best = dict.fromkeys(cols, 0)
    todo = deque(cols)
    while todo:
        a = todo.popleft()
        for b, cb in list(best.items()):
            for tt, c in [(a & b, best[a] + cb), (a | b, best[a] + cb + 1)]:
                if tt not in best or c < best[tt]:
                    best[tt] = c
                    todo.append(tt)
    return cols, best


def readonly(cols):
    if len(cols) == 1:
        yield cols[0], 0
        return
    for k in range(1, len(cols)):
        for lhs in combinations(range(1, len(cols)), k - 1):
            left = {0, *lhs}
            for a, ca in readonly([v for i, v in enumerate(cols) if i in left]):
                for b, cb in readonly([v for i, v in enumerate(cols) if i not in left]):
                    yield a & b, ca + cb
                    yield a | b, ca + cb + 1


for n in range(1, 5):
    cols, best = minima(n)
    for tt, c in readonly(cols):
        assert best[tt] == c

a, b, c, d, e, f = [1 << k for k in range(6)]
paths = {a | b | d, a | b | e, a | c | d, a | c | e, f | d, f | e}
for mask in range(64):
    def on(i):
        return bool(i & mask)
    assert ((on(a) and (on(b) or on(c)) or on(f)) and (on(d) or on(e))) == any(
        path & mask == path for path in paths
    )
print("Source example: 6 paths, 3 plus operators")
print("All read-once functions with up to 4 variables attain the minimum over positive formulas.")
