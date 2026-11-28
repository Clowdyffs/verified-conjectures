# Distance-pattern distinguishing sets at every regular degree

For every integer $k\ge3$ there exists a finite connected $k$-regular simple graph in which each vertex is identified by its set of distances to a fixed nonempty set of markers. The observer knows neither the identity of the marker at a distance nor the number of markers there. For $k\ge4$ we give an explicit cyclic Sidon construction. Six markers suffice for our 22-vertex cubic example. The proof resolves the existence question, Problem 2. Problem 1 asks for a classification and remains outside this result. [Proof](PROOF.md)

> Given a positive integer k ≥ 3, does there exist a k-regular graph which admits a DPD-set?

Definition 1 on the same sheet supplies connectedness, a nonempty marker set, and the injective distance-set map on every vertex. [Arumugam’s original problem](https://tomasz-radzik.github.io/IWOCA/problems/Arumugam1.pdf)

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **True** (proof) |
| **Source** | S. Arumugam, Distance pattern distinguishing sets in graphs, IWOCA problem sheet, updated 27 January 2011 |
| **Posed** | 2009 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`Landmark.problem_two`](../../lean/Conjectures/ArumugamLandmarks/Proof.lean#L492) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/ArumugamLandmarks/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/arumugam-landmarks/verify.sh` |
| **Solved** | 2026-11-28 (UTC), development commit `568fa3e33f02` |
| **Lean source hash** | `7f72c239036543838320d0c6fd4bdf622f212bac`, the git tree of `lean/Conjectures/ArumugamLandmarks` at the solve commit |
| **Literature check** | 2026-11-28, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Verification

Run `results/arumugam-landmarks/verify.sh` from a checkout with the pinned Lean toolchain and mathlib dependencies. The graph construction and shortest-path statement for all degrees are checked by `Landmark.problem_two`. Its axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`. Independent Python breadth-first search reproduces all 22 exact masks and checks finite examples at degrees four, five and six. The extra finite examples use a smaller, independently generated Sidon ruler. A clean private checkout passed the full verifier and module replay in 20.6 seconds with a prepopulated, revision-checked dependency cache.

## Priority and credits

The IWOCA catalogue credits the question to the 2009 workshop and dates the updated sheet to January 2011. [IWOCA catalogue](https://tomasz-radzik.github.io/IWOCA/problems_list.html) R. Ananthakumar’s thesis repeats it as Problem 4.8.3. Ananthakumar’s 2020 article establishes DPD results for grids, split graphs and trees. Its realization theorems prescribe tree parameters. We found no earlier resolution (search dated 2026-11-28). **Solved 2026-11-28 UTC**, private proof and priority snapshot `568fa3e33f02abc0f55dbb4db5a6650abdae41df`. Unrefereed, internal review only. [Priority checks](AUDIT.md)

S. Arumugam posed the question. Nimbus supplied the earlier private probabilistic approach and cubic witness. Codex (GPT-6.2 Astra) developed the deterministic Sidon construction, Lean formalization, independent replay, and manuscript.
