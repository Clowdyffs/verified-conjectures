# A layout below the proposed minimum

Label the vertices of the five-level complete binary tree in breadth-first order starting at zero. Each nonroot vertex i has parent ⌊(i−1)/2⌋. Assign the vertices these positions, reading by vertex label:

```text
18 11 19 4 10 26 20 1 5 8 13 25 29 16 22 2 0 6 3 9 7 12 14 24 27 28 30 17 15 21 23
```

Every integer from 0 through 30 appears once. Translation of all positions by one gives the paper's indexing and leaves every edge length unchanged. For children 1 through 30, subtracting their parents' positions and taking absolute values gives

```text
7 1 7 1 7 1 3 1 2 3 1 3 4 2 1 1 1 2 1 1 1 1 1 2 1 1 1 1 1 1
```

The cost of a length d is its binary bit length. Nineteen edges cost one bit each, seven cost two, and four cost three. Thus the minimum is at most 19 + 14 + 12 = 45. At five levels the proposed minimum is ⌈155/3⌉ − 5 − 1 = 46. This strict inequality disproves the conjecture.
