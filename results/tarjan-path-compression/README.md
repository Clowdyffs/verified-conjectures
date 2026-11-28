# A direct Ackermann induction for top-down path compression

The path-compression time bound is classical. Robert Tarjan asked in 2025 for a simple proof from the Seidel–Sharir top-down recurrence that uses the classical Ackermann function. Splitting at the previous entry in an Ackermann row gives such an induction. The kernel checks the recurrence implication, including the choice of inverse level. The reduction from link-by-rank operations to the recurrence uses Seidel and Sharir’s published forest lemmas. Solved 2026-11-28 UTC. A fresh checkout of private proof snapshot 9cb39dbf983cfa3b05e49cfacd1dec14a4ee247f passed the exact numerical replay, the pinned Lean build, five axiom audits and module replay.

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **True** (proof) |
| **Source** | Robert Endre Tarjan, Adaptive and Scalable Data Structures, Dagstuhl Reports 15(5), section 5.3 |
| **Posed** | 2025 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`DirectCompression.resolution`](../../lean/Conjectures/TarjanCompression/Proof.lean#L133) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/TarjanCompression/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/tarjan-path-compression/verify.sh` |
| **Solved** | 2026-11-28 (UTC), development commit `9cb39dbf983c` |
| **Lean source hash** | `ef05baa989585988627683013673030c9cabf12a`, the git tree of `lean/Conjectures/TarjanCompression` at the solve commit |
| **Literature check** | 2026-11-28, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Original question

> Give a simple, direct proof of the inverse-Ackermann function bound using their top-down recurrence and the classical definition of Ackermann’s function.

Here “their” refers to Seidel and Sharir. [Tarjan, §5.3](https://doi.org/10.4230/DagRep.15.5.1) · [Seidel and Sharir](https://doi.org/10.1137/S0097539703439088)

## Theorem and verification

For m charged paths, mass n and maximum rank h at most A(k,j), the number of nontrivial parent changes is at most km+4nj. Choose j=max(1,⌊m/n⌋) and the least k≥1 with A(k,j)>⌈log₂ n⌉. This yields cost ≤ mα(m,n)+4(n+m), hence the classical running time after the published reduction. The proof reuses neither the J-functions nor an asymptotic comparison between hierarchies. [Proof](PROOF.md)

Run `./results/tarjan-path-compression/verify.sh` from the checkout. The toolchain is Lean 4.35.0 and the pinned mathlib revision is 56a005855ea17e0b0958f73ec801ae140b0a1679. The declarations use propext, Classical.choice and Quot.sound. Numerical checks compare two ways of computing the first Ackermann rows. [Audit](AUDIT.md)

Tarjan posed the proof-method question and developed the classical time analysis. Seidel and Sharir supplied the recurrence and forest estimates. Nimbus prepared the original private argument. OpenAI Codex (GPT-6.2 Astra) audited the derivation, formalized the recurrence and prepared the replay. Unrefereed, internal review only.
