"""Two definitions of the classical hierarchy, compared on bounded exact arguments."""
from functools import cache

@cache
def classical(level, j):
    if level == 1:
        return 2**j
    if j == 1:
        return classical(level-1, 2)
    return classical(level-1, classical(level, j-1))

def iterate(level, j):
    if level == 1:
        return 2**j
    value = 2
    for _ in range(j):
        value = iterate(level-1, value)
    return value

for level, j, expected in [(1, 3, 8), (2, 2, 16), (3, 1, 16), (2, 3, 65536)]:
    assert classical(level,j) == iterate(level,j) == expected
    print(f"A({level},{j}) = {expected}")
