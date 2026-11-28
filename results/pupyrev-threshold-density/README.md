# A counterexample to the proposed edge bound for total threshold colorability

**Solved 2026-11-28 UTC.** Private solve commit `592f2a142269bc0defb42e2b275bce7ed58e0942`.

An eight-vertex graph with fourteen edges realizes every one of its 16,384 near/far edge labelings with integer colors between 0 and 511 and a common threshold of 32. The proposed upper bound is thirteen. The exact maximum density remains open in this work.

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **False** (disproof) |
| **Source** | Sergey Pupyrev, Open Problems, Threshold Coloring, revision 83be5e5 (2020) |
| **Posed** | 2020 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`PupyrevThreshold.conjecture_false`](../../lean/Conjectures/PupyrevThreshold/Proof.lean#L16) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/PupyrevThreshold/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/pupyrev-threshold-density/verify.sh` |
| **Solved** | 2026-11-28 (UTC), development commit `592f2a142269` |
| **Lean source hash** | `047c1a9f7caa4302cd1b8f7f3790dfa6faea0838`, the git tree of `lean/Conjectures/PupyrevThreshold` at the solve commit |
| **Literature check** | 2026-11-28, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Original statement

> What is the maximum density of a total-threshold-colorable graph? We conjecture such a graph contains at most 2n-3 edges.

The first bullet refers to finite graphs. Only the third bullet introduces a planarity requirement. The witness also has a planar embedding. We checked the 2020 and current versions. [Pinned problem page](https://github.com/spupyrev/spupyrev.github.io/blob/83be5e587ca7aee33d344ba07c6ce501a91996ff/openproblems.html#L196) · [Current statement](https://spupyrev.github.io/openproblems.html#threshold)

## Verification

From the repository root run `results/pupyrev-threshold-density/verify.sh` with Lean 4.35.0, Python 3 and a C++17 compiler. The final declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. The kernel checks the graph, its simplicity, every labeling and the contradiction in the proposed bound. The optional embedding and edge-gluing argument are given in the written proof. The only Lean import outside the entry is Std. The shared package uses mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```
8 vertices, 14 edges, bound 13
16384 of 16384 labelings realized at threshold 32
```

[Proof and certificate format](PROOF.md) · [Statement audit and search record](AUDIT.md)

## Prior work and credits

Alam and coauthors introduced total threshold colorability. Angelini and coauthors obtained a general dimension-dependent density bound under the equivalent terminology of pandichotomous graphs. Their bound permits the example above. We found no earlier resolution of the proposed numerical upper bound (search dated 2026-11-28). [Threshold coloring](https://doi.org/10.1016/j.dam.2015.09.003) · [Pandichotomic dimension](https://doi.org/10.4230/LIPIcs.SoCG.2025.9)

Sergey Pupyrev posed the density question. The private Nimbus research pass supplied the graph and difference-constraints construction. OpenAI Codex (GPT-6.2 Astra) assisted with source tracing, the formal proof, numerical replay and preparation of this entry. Unrefereed, internal review only.
