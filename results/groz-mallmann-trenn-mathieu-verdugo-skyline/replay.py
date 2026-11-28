"""Exhaustive tests for the comparison model. Input coordinates are private to less()."""
from functools import cmp_to_key
from itertools import product


def skyline(n, d, less):
    def compare(i, j, axis):
        if less(i, j, axis):
            return -1
        return int(less(j, i, axis))

    def lex(i, j):
        for axis in range(d):
            c = compare(i, j, axis)
            if c:
                return c
        return 0

    def budgeted(b):
        batches = []
        for start in range(0, n, b):
            ids = list(range(start, min(start + b, n)))
            columns = []
            ranks = {i: [] for i in ids}
            for axis in range(d):
                col = sorted(ids, key=cmp_to_key(lambda i, j: compare(i, j, axis)))
                columns.append(col)
                rank = 0
                for t, i in enumerate(col):
                    if t and less(col[t-1], i, axis):
                        rank = t
                    ranks[i].append(rank)
            batches.append((sorted(ids, key=ranks.get), columns, ranks))
        out = []
        active = set(range(n))
        for step in range(b + 1):
            heads = []
            for ids, _, _ in batches:
                while ids and ids[-1] not in active:
                    ids.pop()
                if ids:
                    heads.append(ids[-1])
            if not heads:
                return out
            if step == b:
                return None
            p = max(heads, key=cmp_to_key(lex))
            for ids, cols, ranks in batches:
                lo_ranks, hi_ranks = [], []
                for a, col in enumerate(cols):
                    def boundary(after_equal):
                        lo, hi = 0, len(col)
                        while lo < hi:
                            mid = (lo + hi) // 2
                            left = (not less(p, col[mid], a)) if after_equal else less(col[mid], p, a)
                            if left:
                                lo = mid + 1
                            else:
                                hi = mid
                        return lo
                    lo_ranks.append(boundary(False))
                    hi_ranks.append(boundary(True))
                for i in ids:
                    if i in active and all(x < hi for x, hi in zip(ranks[i],hi_ranks)):
                        active.remove(i)
                        if all(x >= lo for x,lo in zip(ranks[i],lo_ranks)):
                            out.append(i)
        raise AssertionError

    if not n:
        return []
    b = min(2, n)
    while True:
        out = budgeted(b)
        if out is not None:
            return sorted(out)
        assert b < n
        b = min(n, b*b)


def check():
    count = calls = 0
    for n, d, alphabet in [(4, 2, range(3)), (4, 3, range(2)), (5, 2, range(2))]:
        for pts in product(list(product(alphabet, repeat=d)), repeat=n):
            def less(i, j, a):
                nonlocal calls
                calls += 1
                return pts[i][a] < pts[j][a]
            expected = [i for i, p in enumerate(pts) if not any(
                p != q and all(x <= y for x, y in zip(p, q)) for q in pts)]
            assert skyline(n, d, less) == expected
            count += 1
    print(f"Skyline: {count} ordered inputs, {calls} atomic comparisons, all output IDs agree.")


if __name__ == "__main__":
    check()
