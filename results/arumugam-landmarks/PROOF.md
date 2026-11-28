# A regular graph with a distance-pattern distinguishing set at every degree

For a graph with markers $M$, a vertex $v$ sees the set of lengths of shortest paths from $v$ to the elements of $M$. Equal radii contribute just once. We construct graphs in which those sets determine $v$.

### A cyclic Sidon set

Call a subset $Q$ of a cyclic group Sidon if equal sums of two of its elements, allowing repeats, have the same unordered summands. For an integer $m\ge3$, take $t=3m$, $B=4t^2+2$, $q_u=2(Bu+u^2)$ for $0\le u<t$, and $N=4(q_t+1)$. The $q_u$ form a Sidon set of even residues in $\mathbb Z/N$. Indeed, every pair sum is less than $N$, so equality holds over the integers. After dividing by two, the sum of the two squares is less than $B$. Division with remainder by $B$ therefore recovers the sum of the indices and the sum of their squares. These determine their product and hence their unordered pair. The positions are distinct since the defining function increases.

For $s\ne0$, at most one $a\in Q$ satisfies $a+s\in Q$. Two such positions give $(a+s)+b=(b+s)+a$, forcing $a=b$ or $s=0$. For any $h$, at most two $a\in Q$ satisfy $h-a\in Q$, since every such unordered pair has sum $h$.

Write $d(x,a)$ for circular distance. Equal distances $d(x,a)=d(y,b)$ imply $b=a+y-x$ or $b=x+y-a$, by the two possible signs of displacements of a given circular length. If the sets of distances to $Q$ coincide at $x,y$ with $x\ne y$, every $a\in Q$ has either a translate mate or a reflection mate in $Q$. This accounts for at most three positions. Our set has $3m\ge9$, so these full distance sets identify the cycle coordinate.

### Recovering the column without marker identities

Partition $Q$ into disjoint triples $A_i=\{q_{3i},q_{3i+1},q_{3i+2}\}$ for $0\le i<m$. In $C_N\mathbin\square K_m$, put a marker at $(a,i)$ whenever $a\in A_i$. The vertices are connected and simple. Each has two cycle neighbors plus $m-1$ other neighbors in its complete-graph fiber. Its degree is $m+1$. Its distance to $(a,j)$ from $(x,i)$ is $d(x,a)+[i\ne j]$, as a shortest walk can change the coordinates successively, and every walk must make enough steps in each.

Every $d(x,a)$ for $a\in Q$ has the parity of $x$, since $N$ and the positions are even. The three markers in the column of $x$ contribute at most three radii of that parity. The others contribute at least $3m-3-2\ge4$ different radii of the opposite parity. Indeed, remove the at most two positions that have a mate under $a\mapsto2x-a$. On the remaining positions distance from $x$ is injective. Thus the smaller parity class gives precisely the same-column radii. Subtract one from each radius in the larger class and unite the two classes. This recovers all distances to $Q$, hence $x$.

At this fixed $x$, distinct columns $i,j$ cannot have equal same-column radii. For each $a\in A_i$ there would be a $b\in A_j$ at equal distance, and disjointness forces $b=2x-a$. This supplies three reflection mates in $Q$ where at most two exist. We have therefore recovered $i$ as well. Setting $m=k-1$ proves the claim for $k\ge4$.

### The cubic case

In $C_{11}\mathbin\square K_2$ mark $(0,1),(1,0),(6,0),(7,0),(7,1),(8,1)$. Encoding a set of radii $R$ by $\sum_{r\in R}2^r$, the 22 masks in lexicographic vertex order are

```
50 125 101 114 122 100 124 56 60 24 94 44 111 102 39 87 22 47 12 30 28 62
```

They are pairwise distinct. Independent breadth-first search computes them from edges. The Lean proof checks distance zero, the lower bound along every edge, and a descending edge toward every distinct destination. Induction gives both an attaining walk and the lower bound for every walk. It checks all 22 cubic vertices and all their distance sets. Together the two cases give the required connected regular graph at every degree.
