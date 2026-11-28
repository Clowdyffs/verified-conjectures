# The sharp preemption gap in spanning-tree packing

Wulf asked “Is the integrality gap unbounded?” in Question 2 at IWOCA 2021. For a finite connected simple graph with at least two vertices and nonnegative integral edge lifetimes, write T for its maximum preemptive spanning-tree packing and N for its maximum duration of nonpreemptive connectivity. For T>0 we prove **N ≥ ⌊T/2⌋+1**. Thus T/N is strictly below 2 on each positive instance and has supremum 2. A fan with m rim vertices gives T=2m−1 and N=m. Shortening one spoke by one gives T=2m−2 and the same N (m≥2). The lower bound on N is therefore best possible for each positive T. [Original problem](https://tomasz-radzik.github.io/IWOCA/problems/Wulf2021.pdf)

Solve date 2026-11-28 UTC. The exact private proof snapshot passed clean replay and fresh-context internal review. Collection credit: Clowdyffs. Manuscript by Alex Ashworth.

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **True** (proof) |
| **Source** | Lasse Wulf, Non-preemptive tree packing, 6 July 2021, p. 2 |
| **Posed** | 2021 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`Wulf.bounded_gap`](../../lean/Conjectures/WulfTreePacking/Proof.lean#L13) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/WulfTreePacking/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/wulf-tree-packing/verify.sh` |
| **Solved** | 2026-11-28 (UTC), development commit `c5ef3c83564f` |
| **Lean source hash** | `68cf376765834ced39e8c4de348a96c9d1d12dd5`, the git tree of `lean/Conjectures/WulfTreePacking` at the solve commit |
| **Literature check** | 2026-11-28, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Proof and formal scope

[Read the proof](PROOF.md). Run `bash results/wulf-tree-packing/verify.sh` from the development checkout with its pinned Lean dependencies. Lean checks the unconditional declarations `Wulf.bounded_gap` and `Wulf.sharp_upper` in the ordinary finite simple-graph model. The proof constructs the graphic matroid, proves the independent-arc theorem using closure under pushes, passes to the dual, and retains a linear window. The source's three-vertex example admits a packing of three trees and a schedule of two slots (`Wulf.triangle_schedule`). The only axioms used are propext, Classical.choice and Quot.sound.

The fan sharpness calculation is kernel-checked in a separate explicit edge model. Its identification with ordinary graph paths is written. The verified answer to Question 2 is the universal upper bound, which holds independently of the fan calculation. Both exact numerical implementations reproduce the 100-rim example.

The 2022 journal article on N-TreePack discusses cyclic matroid scheduling. Its approximation question also requires efficient construction. This result concerns the value gap. We found no earlier resolution (search dated 2026-11-28). See the [audit](AUDIT.md) for the exact sources and limitations.

The private exploratory argument was prepared with AI assistance (Nimbus). Codex (GPT-6.2 Astra) prepared the revised argument, Lean and replay programs, with fresh-context internal review. Unrefereed.
