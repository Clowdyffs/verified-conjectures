# Six evaluations separate the repair bandwidths

The six-node, dimension-two Reed–Solomon code over $E=\mathbf F_{256}$ has optimal worst-erasure repair bandwidth **11 bits on the specified subfield list and 10 bits on the ISA-L list**. Every one of the six ISA-L erasures admits a ten-bit repair. Erasing byte 78 on the subfield list requires at least eleven bits, even if every helper can use arbitrary binary-linear functions. The second subfield erasure attaining eleven is byte 153. This case has redundancy four and appears in Table IV of Dinh et al., where the reported feasible bandwidth is twelve bits for each list. [Original question and tables](https://arxiv.org/pdf/2205.11015v1#page=3)

## Evaluation lists and admissible plans

Use the polynomial basis of $E=\mathbf F_2[z]/(z^8+z^4+z^3+z^2+1)$, with the coefficient of $z^i$ at bit $i$. Write $s=z^{17}$, byte 152. It satisfies $s^4+s+1=0$ and has multiplicative order 15. The subfield list begins $0,1,s,s^2,\ldots$ and the ISA-L list begins with consecutive byte encodings $0,1,2,\ldots$. The paper specifies the root polynomial for $s$. Each alternative root is its binary Frobenius conjugate. Conjugating the entire subfield code and its helper functions preserves each optimum. The six-element prefixes in this basis are
$$
(0,1,152,78,10,153),\qquad (0,1,2,3,4,5).
$$

For an ordered list $A$ of distinct points, $\operatorname{RS}(A,k)$ stores evaluations of a polynomial of degree $<k$. A helper may send any fixed binary-linear functionals of its own byte and may send zero bits. The received bits must determine the erased byte for every message. Write $b(A,k,a)$ for the minimum total helper bits at erasure $a$ and $B(A,k)=\max_{a\in A}b(A,k,a)$. The scheme may depend on $a$.

The paper's ISA-L Cauchy GRS code multiplies coordinate $x$ by a known nonzero weight $v_x$. The helper can undo that scaling before computing its answers, and the receiver can restore the target scaling after decoding. Thus these weights preserve the optimum. The associated dual weights are $[v_x\prod_{y\ne x}(x-y)]^{-1}$ up to a common nonzero scalar. Multiplying a binary check column by its dual weight preserves its rank. These facts justify calculating the same costs using ordinary evaluations. [Dinh et al., §§III-B and IV-A](https://arxiv.org/pdf/2205.11015v1#page=2)

## Optimum with two information symbols

Fix $k=2$ and an erasure $a$. Write the unknown polynomial as $f(X)=v+(X-a)t$. Both $v$ and $t$ range independently over $E$. For every helper $x$ set $d_x=(x-a)^{-1}$. Choose a helper $x_0$ and put
$$
S=\operatorname{span}_{\mathbf F_2}\{d_x+d_{x_0}:x\in A\setminus\{a\}\},\qquad h=\dim S.
$$
Changing $x_0$ translates the list of reciprocals by another of its own points and leaves its difference space unchanged. Since $n>2$, at least two helper reciprocals are distinct and $h\ge1$. We prove
$$
b(A,2,a)=8+\left\lceil\frac8h\right\rceil. \tag{1}
$$

The trace pairing $(u,y)\mapsto \operatorname{Tr}_{E/\mathbf F_2}(uy)$ is nondegenerate. Every local binary-linear measurement at helper $x$ therefore has a unique weight $u$. Its coefficients on $(v,t)$ are $(u,(x-a)u)=(d_xw,w)$ for some $w\in E$. Let $D$ be the binary span of the transmitted coefficient pairs and let $W$ be its projection onto the second coordinate. Exact decoding is equivalent to $E\times\{0\}\subseteq D$. In one direction this containment recovers every binary functional of $v$. In the other, any two messages with identical downloads must have identical $v$. Each functional of $v$ therefore vanishes on the common kernel of the observed rows and belongs to their span. This argument also allows arbitrary decoding of the transmitted bits. Under the containment, $D=E\times W$ and the cost is at least $8+\dim W$.

For fixed $W$, all permitted rows with second coordinate in $W$ span the sum of the graph $\{(d_{x_0}w,w):w\in W\}$ and $\langle SW\rangle\times\{0\}$, where $\langle SW\rangle$ denotes the binary span of field products. Indeed, adding the rows from $x$ and $x_0$ with the same $w$ gives $((d_x+d_{x_0})w,0)$. Conversely every row from $x$ is the sum of such a horizontal row and a graph row. Consequently decoding is possible for this $W$ exactly when $\langle SW\rangle=E$. When it is possible, a basis chosen from the actual helper rows uses exactly $8+\dim W$ bits. Bilinearity gives $\dim\langle SW\rangle\le h\dim W$, proving the lower bound in (1).

For attainment, given binary subspaces $U,V\subseteq E$, choose a scalar $c\ne0$ with
$$
\dim(U+cV)=\min(8,\dim U+\dim V).
$$
If the dimensions sum to at most eight, the forbidden ratios $u/v$ of nonzero elements number at most $(2^{\dim U}-1)(2^{\dim V}-1)<255$. Any other scalar makes the intersection zero. When the dimensions sum to at least eight, apply the preceding argument to the trace annihilators of $U$ and $V$. Since $(cV)^\perp=c^{-1}V^\perp$, their trivial intersection makes $U+cV=E$. Starting from $U=0$, add scalar copies of $S$ until they span $E$. This takes $\lceil8/h\rceil$ copies. Take $W$ to be the span of the chosen scalars. The dimension lower bound forces $\dim W=\lceil8/h\rceil$, proving (1).

## Six-node certificate

For each row below the four differences are $d_x+d_{x_0}$ for the four helpers after the first helper in list order. Entries are decimal encodings of binary vectors. Their ordinary binary ranks give all twelve optima by (1).

| List | Erased byte | Four differences | Binary rank | Repair bits |
|---|---:|---|---:|---:|
| Subfield | 0 | 10, 68, 220, 221 | 4 | 10 |
| Subfield | 1 | 221, 146, 153, 10 | 4 | 10 |
| Subfield | 152 | 215, 220, 79, 10 | 4 | 10 |
| Subfield | 78 | 214, 146, 215, 147 | 3 | 11 |
| Subfield | 10 | 69, 153, 79, 146 | 4 | 10 |
| Subfield | 153 | 215, 221, 10, 147 | 3 | 11 |
| ISA-L | 0 | 143, 245, 70, 166 | 4 | 10 |
| ISA-L | 1 | 245, 143, 166, 70 | 4 | 10 |
| ISA-L | 2 | 122, 143, 244, 52 | 4 | 10 |
| ISA-L | 3 | 122, 245, 78, 142 | 4 | 10 |
| ISA-L | 4 | 224, 61, 253, 70 | 4 | 10 |
| ISA-L | 5 | 224, 29, 221, 166 | 4 | 10 |

For example, at subfield byte 78 the first two differences XOR to 68 and the last two also XOR to 68. The first three differences are independent. A ten-bit plan would have $\dim W\le2$ and would produce at most $3\cdot2=6$ independent horizontal directions. Decoding requires eight.

Explicit ISA-L plans are especially short. With erased byte $a$ choose $c=10$ for $a=0,1,2,3$ and $c=4$ for $a=4,5$. Each of the five other bytes $x$ sends
$$
\operatorname{Tr}(d_x f(x)),\qquad \operatorname{Tr}(c d_x f(x)).
$$
XOR each helper's first answer with the first answer from the anchor, and do the same for their second answers. The resulting eight bits have weights on $v$ equal to the four differences from the table and their four multiples by $c$. These eight byte vectors have binary rank eight in each of the six rows. This explicitly repairs every failed coordinate in ten bits. Together with the unrestricted lower bound at byte 78, this refutes the proposed worst-erasure ordering. The exact profiles also rule out componentwise dominance for any pairing of these two six-point lists.

## A second counterexample at full list length

At $n=16$, each erased subfield point has fifteen distinct inverse helper gaps in $\mathbf F_{16}$. Their binary affine dimension is exactly four because an affine three-space has only eight elements. Equation (1) gives ten bits at every erasure. The sixteen ISA-L points form an additive binary four-space, so translating any erasure to zero preserves that list. At zero, helpers 1 through 9 give reciprocal differences from the first reciprocal equal to
$$
143,245,70,166,123,187,172,156.
$$
These eight vectors are independent. The nine helpers can each send one bit with weight $1/x$, and subtracting the first answer from each other answer recovers eight independent traces of the erased byte. Equation (1) also bounds the cost from below by nine. Thus at length sixteen and dimension two the exact worst-erasure optima are ten and nine bits.

The entry's theorem concerns the universal ordering. The dimension-two formula above is a written proof. The exact replays use ordinary binary ranks and test actual helper messages. The formal declarations and their individual coverage are listed in the [entry](README.md).
