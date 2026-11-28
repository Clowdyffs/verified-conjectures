# Two different qubit rotations outlast every repeated rotation

Take the qubit noise with Bloch action $(x,y,z)\mapsto(26x+2,19y,17z+9)/33$. An entangled pair survives three uses when the two intervening qubit rotations have projective quaternions $(19,0,1,0)$ and $(15,0,1,0)$ in chronological order. Every fixed qubit rotation used at both positions breaks entanglement by the third use. A single fixed rotation can survive two uses. Thus the maximum fixed-unitary index is exactly 3 and the varying-unitary index is at least 4. This separates the second equality in the published conjecture. The equality between arbitrary deterministic and varying unitary filters remains open.

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **False** (disproof) |
| **Source** | Lami and Giovannetti, Entanglement–Breaking Indices, [arXiv:1411.2517v4](https://arxiv.org/abs/1411.2517v4), §V B, p. 11; J. Math. Phys. 56, 092201 (2015) |
| **Posed** | 2014 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`LamiGiovannetti.conjecture_false`](../../lean/Conjectures/LamiGiovannetti/Proof.lean#L24) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/LamiGiovannetti/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/lami-giovannetti-indices/verify.sh` |
| **Solved** | 2026-11-25 (UTC), development commit `ddcec37a27af` |
| **Lean source hash** | `dbd6dc2a452e6ad62f3171639d87a52ec45e9d5a`, the git tree of `lean/Conjectures/LamiGiovannetti` at the solve commit |
| **Literature check** | 2026-11-28, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Original statement

> Let φ ∈ CPt₂ be a qubit channel. Then N(φ) = Nᵤ(φ) = max { n(Uφ) : U ∈ U₂ }.

The filters act only on the noisy qubit and may change at each of the gaps. The three indices count the first length at which every allowed protocol is entanglement breaking, and can be infinite. The fixed protocol uses one unitary in every gap. Its last output unitary can be removed since local unitaries preserve separability. [Lami and Giovannetti, Eq. (73)](https://arxiv.org/pdf/1411.2517v4#page=11) · [Journal article](https://doi.org/10.1063/1.4931482)

## Proof and verification

The determinant of four times the normalized, partially transposed Choi matrix for the surviving protocol is

```
-1960004025837403447747745901389/97291320336557114527438066558977147
```

The vector $(-23,113,-59,12)^T$ gives $-159865/66819951$ on the normalized partial transpose. The universal bound is a polynomial sign certificate on all four real quaternion coordinates. The [proof](PROOF.md) gives the normalization, physicality test and certificate construction. The [statement](../../lean/Conjectures/LamiGiovannetti/Statement.lean) represents indices by their upper cuts. The [audit](AUDIT.md) records the literature and the statement correspondence. **Solved 2026-11-25 UTC, private commit `ddcec37a27afeb30b2e137616bb80777c2a7c079`.** Unrefereed, internal review only.

From the repository root, run `./results/lami-giovannetti-indices/verify.sh` using Python 3, Node.js and the pinned Lean toolchain. An offline checkout may set `PROOFS_LEAN_PACKAGES` to an existing pinned Lake dependency cache. The script verifies all dependency revisions. The cold local proof build and complete replay took 574 seconds with a sampled peak aggregate RSS of 5,056 MiB. Both replays print `v^T J^PT v = -159865/66819951` and `max_U n(U phi) = 3; N_U(phi) >= 4`. The final theorem has exactly the axioms `propext`, `Classical.choice`, and `Quot.sound`. The source audit identifies the published Bloch, Choi, and separability equivalences used to express the original problem in real coordinates.

## Credits

Ludovico Lami and Vittorio Giovannetti posed the question and established its unital unitary and infinite-index benchmarks. The determinant criterion for two-qubit entanglement is due to Remigiusz Augusiak, Maciej Demianowicz and Paweł Horodecki. OpenAI Codex, using GPT-6.2 Astra, assisted with the construction, exact search, computation, formalization and writing. Unrefereed, internal review only.
