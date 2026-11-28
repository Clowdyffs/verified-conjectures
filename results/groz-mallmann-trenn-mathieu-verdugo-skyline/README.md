# Noiseless skyline computation with output-sensitive coordinate comparisons

The Pareto skyline of $n$ points in $d$ dimensions can be computed deterministically using $O(nd\log(h+1))$ noiseless same-coordinate comparisons, where $h$ counts distinct maximal vectors. The constant is independent of the dimension. The algorithm handles coordinate ties and returns the IDs of all copies of a maximal vector.

**Solved 2026-11-28 UTC.** A fresh private checkout of `506e4b18610d3881a6fe3955c1b151b60b908e80` passed both independent replays, the Lean build, its axiom audit and the secondary kernel checks.

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **True** (proof) |
| **Source** | Groz, Mallmann-Trenn, Mathieu and Verdugo, Skyline Computation with Noisy Comparisons, IWOCA 2020 |
| **Posed** | 2020 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`SkylineAudit.noiseless_upper_bound`](../../lean/Conjectures/GrozSkyline/Proof.lean#L5) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/GrozSkyline/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/groz-mallmann-trenn-mathieu-verdugo-skyline/verify.sh` |
| **Solved** | 2026-11-28 (UTC), development commit `506e4b18610d` |
| **Lean source hash** | `6b05fb03cf198364e526ffe6d64f7a739dfb390c`, the git tree of `lean/Conjectures/GrozSkyline` at the solve commit |
| **Literature check** | 2026-11-28, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Original question

> Even in the noiseless case, it is not lear [sic] whether the skyline could be computed in $O(nd\log k)$ comparisons.

Here $k$ denotes skyline size. The 2020 paper gives a deterministic $O(nd\log(dk))$ upper bound and singles out the noiseless question for arbitrarily large dimension. The 2017 version formulated a stronger conjecture in the noisy model. [Groz et al., v2, §6](https://arxiv.org/pdf/1710.02058v2#page=11) · [v1, Future Work](https://arxiv.org/pdf/1710.02058v1#page=15)

## Algorithm

Within each batch, sort the IDs by each coordinate and by lexicographic order. The greatest remaining batch head gives a global maximal vector. Two binary searches per coordinate identify which IDs the pivot dominates and which are its exact copies. Emit the copies and remove the dominated IDs. If a budget of $b$ pivots runs out, repeat with batch size $\min(b^2,n)$. The proof bounds the sum of the oracle calls across all attempts. [Proof](PROOF.md)

## Verification

Run `results/groz-mallmann-trenn-mathieu-verdugo-skyline/verify.sh` from the repository root. The Python and JavaScript implementations each compare every output ID with an exhaustive dominance specification on 11,681 ordered inputs. JavaScript also exercises high dimension, singleton and empty inputs, and three consecutive exhausted budgets. Both use only strict comparisons to access the input coordinates in their search paths.

Lean 4.35.0 checks `SkylineAudit.noiseless_upper_bound` using only `propext`, `Classical.choice` and `Quot.sound`. All module dependencies come from the pinned Lean standard library. The Lean reference charges the calls made by its batch sorts, head selection and insertion searches. The paper also describes a rank-array implementation with $O(ndh+nd\log(h+1))$ elementary operations and $O(nd)$ words of auxiliary space. These ordinary-work and space estimates have written proofs. The theorem concerns the number of oracle calls. [Statement](../../lean/Conjectures/GrozSkyline/Statement.lean) · [Audit](AUDIT.md)

## Prior work and credit

Chan and Lee group planar points and search each group’s staircase as they find successive maxima. Groz and Milo used iterative lexicographic extraction. The restart schedule follows the output-sensitive technique associated with Chan. The present argument uses batch-local sorting and two insertion searches per coordinate to remove the dimension from the logarithm. The literature search dated 2026-11-28 found no earlier resolution of this upper-bound question. [Chan and Lee, §2.1](https://tmc.web.engr.illinois.edu/comp.pdf) · [Groz and Milo](https://doi.org/10.1145/2745754.2745775) · [Chan](https://doi.org/10.1007/BF02712873)

Benoît Groz, Frederik Mallmann-Trenn, Claire Mathieu and Victor Verdugo posed the explicit noiseless question. Nimbus produced the initial private algorithmic draft. OpenAI Codex (GPT-6.2 Astra) developed the handling of ties, the formal proof, the replay implementations and this manuscript. Unrefereed, internal review only.
