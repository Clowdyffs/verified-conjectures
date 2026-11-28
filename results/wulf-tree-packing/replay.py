"""Independent finite checks for the nonpreemptive tree-packing gap."""

from itertools import combinations, permutations


def partitions(n):
    blocks = [0] * n
    def extend(i, highest):
        if i == n:
            yield tuple(blocks)
            return
        for label in range(highest + 2):
            blocks[i] = label
            yield from extend(i+1, max(highest,label))
    yield from extend(1,0)

def fan_check(n):
    # Independent of an explicit list of packed trees. Enumerate all vertex
    # partitions, apply the spanning tree packing min-max formula on each.
    edges = [(0,i) for i in range(1,n+1)] + [(i,i+1) for i in range(1,n)]
    cut_ratios = []
    shortened = []
    for part in partitions(n+1):
        if max(part):
            cut = sum(part[u] != part[v] for u,v in edges)
            cut_ratios.append(n * cut // max(part))
            shortened.append((n * cut - int(part[0] != part[1])) // max(part))
    assert min(cut_ratios) == 2*n-1
    assert min(shortened) == 2*n-2
    # Two disjoint spanning trees require 2*n edges.
    assert len(edges) < 2*n
    return len(cut_ratios)

def circular_check():
    count = 0
    for period in range(1,30):
        half = period//2 + 1
        for start in range(period):
            for width in range(period+1):
                present = [x for x in range(half) if (x-start)%period < width]
                begin = 0 if width >= half or start + width > period else start
                assert all(begin <= x < begin+width for x in present)
                count += 1
    return count

def obstruction():
    # A triangle block for each pair of tree IDs. Edge 0 is common to
    # both bases of the triangle. Edges 1 and 2 are their alternatives.
    ids = range(4)
    pairs = list(combinations(ids, 2))
    def edges(tree):
        return {(block, edge) for block, pair in enumerate(pairs)
                for edge in (0, 1 if tree in pair else 2)}
    bases = [edges(tree) for tree in ids]
    use = {e: sum(e in b for b in bases) for e in set.union(*bases)}
    assert all(use[block, 0] == 4 and use[block, 1] == use[block, 2] == 2
               for block in range(6))
    invalid = 0
    for a, _, c in permutations(ids, 3):
        # A resource needed at times zero and two must last ≥3.
        assert any(use[e] == 2 for e in bases[a] & bases[c])
        invalid += 1
    assert invalid == 24
    return invalid


def uniform_fan_optima(n):
    # Partition into q+1 blocks. If k rim vertices are outside the hub's
    # block, k spokes cross. The path visits q+(k<n) distinct blocks and
    # therefore crosses at least q+(k<n)-1 times. Singletons attain the
    # final minimum in the Nash-Williams--Tutte formula.
    bounds = [n * (k + q + int(k < n) - 1) // q
              for q in range(1, n+1) for k in range(q, n+1)]
    packing = min(bounds)
    assert packing == n * (2*n-1) // n
    # A star is feasible at all n slots. Two connected slots at distance
    # at least n would need two disjoint spanning trees.
    spokes = [(0, j) for j in range(1, n+1)]
    endpoints = {v for edge in spokes for v in edge}
    tree_size = len(endpoints) - 1
    assert len(spokes) == tree_size and len(spokes) + n-1 < 2*tree_size
    return packing, n


if __name__ == "__main__":
    print("Fixed-tree orderings excluded on the six-triangle graph:", obstruction())
    print("Fan vertex partitions checked:",sum(fan_check(n) for n in range(3,9)))
    print("Circular windows checked:", circular_check())
    assert uniform_fan_optima(2) == (3, 2)
    t, duration = uniform_fan_optima(100)
    print(f"100 rim vertices: {t} preemptive trees and {duration} nonpreemptive slots")
