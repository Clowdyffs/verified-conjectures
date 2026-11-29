"""Count forests with the specified probe edge initially contracted."""
from collections import Counter, defaultdict

WORD = (0, 1, 2, 3, 1, 0, 4, 5, 6, 3, 2, 7, 6, 5, 4, 8, 9, 7, 2, 9, 8)


def count(wired_side):
    def port(i, side):
        if i == len(WORD) - 1 and side == wired_side:
            return 0
        return 2 * i + side

    steps = []
    for i, letter in enumerate(WORD):
        if i:
            steps.append([(port(i - 1, s), port(i, s)) for s in (0, 1)])
        steps.append([(port(i, s), 2 * len(WORD) + letter) for s in (0, 1)])

    vertices = [list(dict.fromkeys(v for edge in choice for v in edge)) for choice in steps]
    remaining = Counter(v for bag in vertices for v in bag)
    active = []
    weights = {(): 1}
    for choices, bag in zip(steps, vertices):
        old = len(active)
        active.extend(v for v in bag if v not in active)
        remaining.subtract(bag)
        keep = [i for i, v in enumerate(active) if remaining[v]]
        ends = [(active.index(x), active.index(y)) for x, y in choices]
        after = defaultdict(int)
        for state, weight in weights.items():
            labels = state + tuple(range(old, len(active)))
            for u, v in ends:
                a, b = labels[u], labels[v]
                if a == b:
                    continue
                kept = [a if labels[j] == b else labels[j] for j in keep]
                after[tuple(kept.index(x) for x in kept)] += weight
        weights = after
        active = [active[j] for j in keep]
    return weights[()]


if __name__ == "__main__":
    total, red_wired, blue_wired = (count(side) for side in (None, 0, 1))
    same, cross = total - red_wired, total - blue_wired
    assert (total, same, cross) == (1040863067876, 92660781210, 92660782664)
    print(f"admissible {total}\nsame {same}\ncross {cross}\ngap {same-cross}")
