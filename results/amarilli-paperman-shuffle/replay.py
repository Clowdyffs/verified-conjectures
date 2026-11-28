"""Construct and independently validate labeled interleavings, then emit test vectors."""
from collections import Counter
from itertools import combinations_with_replacement, product


def witness(words):
    """Output chain IDs in consumption order, or None for an infeasible list."""
    n = sum(map(len, words))
    if n % 2:
        return None
    if n == 0:
        return []
    h = n // 2
    longest = max(range(len(words)), key=lambda i: len(words[i]))
    d = len(words[longest])
    heads = [0] * len(words)
    out = []

    def emit(i, j):
        a, b = words[i][heads[i]], words[j][heads[j]]
        out.extend((i, j) if a <= b else (j, i))
        heads[i] += 1
        heads[j] += 1

    if d <= h:
        ids = [i for i, w in enumerate(words) for _ in w]
        for i, j in zip(ids[:h], ids[h:]):
            assert i != j
            emit(i, j)
    else:
        outside = iter(i for i, w in enumerate(words) if i != longest for _ in w)
        w = words[longest]
        required = d - h
        marked = set()
        pos = 0
        while pos + 1 < d and len(marked) < required:
            if w[pos] <= w[pos+1]:
                marked.add(pos)
                pos += 2
            else:
                pos += 1
        if len(marked) < required:
            return None
        while heads[longest] < d:
            if heads[longest] in marked:
                out.extend((longest, longest))
                heads[longest] += 2
            else:
                emit(longest, next(outside))
    return out


def vectors():
    yield (), []
    for maxlen, arity in [(4, 3), (3, 4)]:
        words = [''.join(w) for n in range(1, maxlen+1) for w in product('ab', repeat=n)]
        for k in ([1, 2, 3] if arity == 3 else [4]):
            for case in combinations_with_replacement(words, k):
                yield case, witness(case)
    for case in [('',), ('', 'ba'), ('', 'b', 'a', '')]:
        yield case, witness(case)


def main():
    import sys
    seen = Counter()
    with open(sys.argv[1], 'w') as dest:
        for words, ids in vectors():
            if ids is not None:
                cursors = [iter(w) for w in words]
                output = ''.join(next(cursors[i]) for i in ids)
                assert all(next(c, None) is None for c in cursors)
                assert len(output) % 2 == 0
                assert all(output[i:i+2] in ('aa', 'ab', 'bb') for i in range(0,len(output),2))
            print(int(ids is not None), len(words), *[w or '-' for w in words], file=dest)
            seen[ids is not None] += 1
    print(f'{seen.total()} chain families; {seen[True]} have a legal shuffle')


if __name__ == '__main__':
    main()
