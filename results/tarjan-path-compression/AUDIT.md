# Internal audit

Checked 2026-11-28 UTC. Tarjan asks for a proof method in Dagstuhl 25191 §5.3. The target is the numerical implication from the existing top-down recurrence to the classical bound. Simplicity is a judgment for the reader. [Question](https://doi.org/10.4230/DagRep.15.5.1)

| Source ingredient | Formal location | Interpretation |
|---|---|---|
| §1 classical Ackermann convention | Statement.row, density, alpha | Formal row number k corresponds to A(k+1,·). The inverse takes the least level strictly exceeding the ceiling of log base two. The density uses one for the low-m range. |
| Lemma 2, dissection | Statement.Recurrence.cut | m_b+m_t≤m, dissection adds ≤2n+m_t. The original adds the number of bottom nodes plus m_t. |
| Lemma 4, balanced rank forest | Statement.Recurrence.cut | Height and mass inequalities apply to each induced instance. The kernel takes these published inequalities as premises. |
| Parent jumps, before Corollary 6 | Statement.Recurrence.trivialCost | At most max(h−1,0) changes per node. |
| Lemma 9, weight forest | PROOF.md, final paragraph | Integer mass handles the weighted instance using the published level-size bounds. |
| Universal recurrence bound | Proof.direct, inverseBound, resolution | All levels and all problem sizes. Proof.examples checks finite values; Proof.singleLeaf witnesses a nonempty valid class. |

[Author manuscript](https://www.cs.tau.ac.il/~michas/ufind.pdf) · [Journal article](https://doi.org/10.1137/S0097539703439088)

Searches combined Seidel, Sharir, Tarjan, top-down, classical Ackermann, direct proof, path compression, Dagstuhl, 2026, GitHub and solved conjectures. The Seidel–Sharir proof iterates the slower auxiliary J functions. Classical rank-block or potential proofs establish the same time bound by another argument. Neither method supplies the induction requested in §5.3. We found no earlier resolution (search dated 2026-11-28). This is a statement about the search, limited to the specified proof-method question.

Erickson §§11.5–11.6 derives iterated logarithms and then identifies a forward hierarchy for a one-parameter inverse. Princeton COS 528 derives the two-parameter inverse using a shifting lemma. [Erickson’s notes](https://jeffe.cs.illinois.edu/teaching/algorithms/notes/11-unionfind.pdf) · [Princeton notes](https://www.cs.princeton.edu/courses/archive/spring13/cos528/PathCompressionAnalysis1.pdf)

Fresh-context internal review examined the source dissection, the three induction cases and the priority risk. The initial formal inverse used the floor of log₂ n. The release source now uses the ceiling explicitly. The review also explained the floor-mass bridge for weighted trees, now in PROOF.md. A fresh private checkout of 9cb39dbf983cfa3b05e49cfacd1dec14a4ee247f used the pinned dependency cache and an empty project build directory. verify.sh passed the exact numeral replay, the Lake build, five axiom audits and leanchecker replay of Statement and Proof.
