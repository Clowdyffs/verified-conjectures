"""Check the position certificate and score using the bit lengths of the gaps."""
from collections import Counter

position = [18, 11, 19, 4, 10, 26, 20, 1, 5, 8, 13, 25, 29, 16, 22, 2,
            0, 6, 3, 9, 7, 12, 14, 24, 27, 28, 30, 17, 15, 21, 23]
levels = 5
n = 2**levels - 1
assert sorted(position) == list(range(n))
histogram = Counter(abs(position[i] - position[(i-1)//2]).bit_length()
                    for i in range(1, n))
bits = sum(cost * count for cost, count in histogram.items())
published = (5*n + 2)//3 - levels - 1
assert histogram == {1: 19, 2: 7, 3: 4}
assert bits == 45 < 46 == published
print("31 vertices: layout cost 45, conjectured minimum 46")
print("edge counts by bit length: 19, 7, 4")
