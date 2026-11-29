# A counterexample on 31 vertices

Let the base graph consist of a path on consecutive vertices $p_0,\ldots,p_{20}$ and ten additional vertices $c_0,\ldots,c_9$. Give each $p_i$ one additional edge to $c_{w_i}$, where

    w = 0 1 2 3 1 0 4 5 6 3 2 7 6 5 4 8 9 7 2 9 8.

The ten centres are precisely the posts. Compare paths from the red copy of $p_0$ to the red and blue copies of $p_{20}$. There are 20 path edges and 21 spokes. Orienting them for enumeration leaves their undirected connectivity unchanged.

For each of the 41 base edges, choose one of its two lifted copies. Contract the ten forced post edges. Since these form a matching, a configuration before contraction is a forest exactly when its contraction is a forest, retaining loops and parallel edges in the test. A chosen edge within a component creates a cycle. An edge between components merges them.

Let $N$ be the number of admissible colourings. For a terminal $v$ let $A(v)$ count colourings remaining acyclic with an additional probe edge from the source to $v$. There is no such edge in the original graph. Adding it preserves a forest exactly when the two terminals are disconnected. Hence $N-A(v)$ counts the connected colourings. We may process the probe first, identifying its endpoints.

To evaluate $A(v)$, process the spokes in increasing order of $i$. Immediately before each spoke except the first, process the preceding path edge. A state is a partition of the vertices already seen that occur in a future choice. Start with the empty partition and multiplicity one. For each of the two possible lifted edges, insert any unseen vertices as singletons and test the endpoints' blocks. Drop the choice when the blocks agree. Otherwise join the blocks, restrict to vertices occurring later and add the multiplicity to the resulting state. A forgotten vertex cannot be incident with a future chosen edge. Induction gives exactly one summand for each acyclic partial colouring, with its exact equivalence relation on the remaining vertices. The final empty partition has weight $A(v)$.

| Endpoint identified with the source | Admissible after identification | Connected in the original |
|---|---:|---:|
| None | 1,040,863,067,876 | — |
| Red copy of the last occurrence | 948,202,286,666 | 92,660,781,210 |
| Blue copy of the last occurrence | 948,202,285,212 | 92,660,782,664 |

Subtracting gives $-1454/N$ for red-to-red probability minus red-to-blue probability. A check that avoids the probe identity keeps the three terminals in every partition to the end and directly counts each event. [Probe computation](replay.py) · [Direct computation](independent.mjs)

The Lean proof constructs the 31-vertex graph, proves that the edge list enumerates its edge set without repetition, and establishes the probe identity for the lifted graph. Both counts are certified by backward tables. Every relevant row checks both continuations against a raw colouring recurrence on the original vertex labels. The table can be regenerated from the word, and malformed continuations cannot establish the induction. [Graph and probe theorem](../../lean/Conjectures/AyyerLinussonRavichandranAlternate/AlternateWitness.lean) · [Raw recurrence checks](../../lean/Conjectures/AyyerLinussonRavichandranAlternate/RawColourings.lean) · [Generator](alternate_certificate.py)

If admissible paths and cycles are required to project to simple objects in the base graph, the same witness works. A repeated internal non-post on a simple lifted path or cycle would use four distinct incident base edges, since each base edge has just one colour. Every non-post has degree at most three. An endpoint encountered again internally would require three incident edges there, whereas both endpoints have degree two. Each post is a single vertex after contraction. The two terminal degrees and the fixed post set also ensure that the endpoint colours really are the first and last horizontal colours.
