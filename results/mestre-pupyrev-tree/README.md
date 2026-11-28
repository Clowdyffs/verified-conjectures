# A 31-vertex counterexample for minimum logarithmic arrangement
Solved 2026-11-28 UTC, commit `e2044418d096f9d39179069946cc22083cb1fd4b`.

A layout of the complete binary tree on 31 vertices costs 45 bits. The conjectured minimum is 46. The witness gives an upper bound on the true optimum. [Certificate and proof](PROOF.md)

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **False** (disproof) |
| **Source** | J. Mestre and S. Pupyrev, Approximating the Minimum Logarithmic Arrangement Problem, ISAAC 2022, [doi:10.4230/LIPIcs.ISAAC.2022.7](https://doi.org/10.4230/LIPIcs.ISAAC.2022.7) |
| **Posed** | 2022 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`MestrePupyrev.conjecture_false`](../../lean/Conjectures/MestrePupyrev/Proof.lean#L18) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/MestrePupyrev/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/mestre-pupyrev-tree/verify.sh` |
| **Solved** | 2026-11-28 (UTC), development commit `e2044418d096` |
| **Lean source hash** | `32df105f885b907a8f2075a458c5dd15a63b8a40`, the git tree of `lean/Conjectures/MestrePupyrev` at the solve commit |
| **Literature check** | 2026-11-28, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Original statement

> We conjecture that the bound given by Lemma 6 is optimal for complete binary trees

Mestre and Pupyrev formulate this conjecture immediately after Lemma 6. For a tree with k positive levels and n = 2ᵏ−1 vertices, the bound is ⌈5n/3⌉ − k − 1. Layouts are unrestricted bijections and an undirected edge of length d costs 1 + ⌊log₂ d⌋. The authors report computational checks through 15 vertices. [ISAAC 2022, pp. 7:6–7:7](https://doi.org/10.4230/LIPIcs.ISAAC.2022.7)

## Verification and trust

Run `./verify.sh` from this directory with Python 3, Node.js and the pinned Lean toolchain available. Python checks the permutation by vertex position and totals edge bit lengths. JavaScript traverses the tree from the root in one-based notation, counts power-of-two thresholds, and reconstructs the proposed score from the authors' recurrences. The Lean kernel checks the permutation, cost, formula and negation of the universal statement. The final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Its only library import is Lean's standard library. [Formal statement](../../lean/Conjectures/MestrePupyrev/Statement.lean) · [Proof](../../lean/Conjectures/MestrePupyrev/Proof.lean)

## Prior work and credits

The authors' construction gives the stated upper bound. The counterexample disproves its exact optimality on complete binary trees. Other tree-layout objectives, including the weighted edge product, have different scoring functions. We found no earlier resolution (search dated 2026-11-28). [Audit](AUDIT.md)

Julián Mestre and Sergey Pupyrev posed the conjecture. Nimbus supplied the original private witness. OpenAI Codex (GPT-6.2 Astra) assisted with the formalization, exact replay, literature review and writing. Unrefereed, internal review only.
