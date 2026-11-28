# An eight-vertex counterexample

Number the vertices from 0 to 7. In the following order the edges are

```
03 05 07 12 14 17 25 26 34 36 46 47 56 57
```

Every pair is distinct, and each lists its smaller endpoint first. The graph has 14 edges. At order 8 the proposed upper bound is 13.

Fix a palette of integers from 0 to 511 and threshold 32. Encode a labeling by the integer whose bit of index j is set exactly when edge j is near, starting at index zero. The certificate in `Conjectures/PupyrevThreshold/Data.lean` gives one packed integer for each labeling in increasing order. Consecutive nine-bit digits of that integer give the colors at vertices 0 through 7. For each row, form an integer by setting the bit for edge uv precisely when the two colors differ by at most 32. This integer equals the index of the row in every case. The first index is 0 and the last is 16,383, so the rows realize every labeling. This proves total threshold colorability and contradicts the proposed upper bound.

The arithmetic certificate is part of the proof. The Lean lemma `sound` proves by induction on a list of rows that a successful check gives a coloring for each index in its interval. `join` combines consecutive intervals; the root covers the full range. The kernel checks the lists in blocks of 64.

The graph even admits a plane embedding. In increasing vertex order take cyclic neighbor orders (3,5,7), (2,4,7), (1,5,6), (0,4,6), (1,6,3,7), (0,6,2,7), (2,5,3,4), (0,5,1,4). Following the incident darts gives faces bounded by 0347, 3056, 507, 1257, 2146, 417, 526 and 436. The connected orientable surface determined by this rotation system has Euler characteristic 8−14+8=2, so it is the sphere. Planarity is an additional observation outside the formal theorem.

For a further consequence, identify all copies of the edge 03 in k disjoint copies, matching vertices 0 and 3. For each labeling, the stored coloring has color at 3 minus color at 0 equal to 16 if 03 is near and 48 otherwise. The generator checks this additional equality in every row. Translate each copy to make its color at 0 zero; the colors at 3 now agree as well. Translating the entire coloring again puts it in a common palette of at most 1,023 colors, since each translated color lies between −511 and 511. The glued graph has 6k+2 vertices and 13k+1 edges, exceeding the proposed bound by k. Thus the edge-to-vertex ratio tends to 13/6. This extension is a written consequence of the exact anchor checks. The formal headline theorem concerns the single graph.

The Python discovery replay orients each far edge, imposes a gap of at least 33, and imposes two difference inequalities on each near edge. The shortest-path bounds give integer potentials. It directly checks all 14 inequalities on every witness before packing. An independent C++ search uses repeated relaxation and starts from fresh potentials at each node. Neither search procedure enters the Lean trust base.
