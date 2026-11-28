# Six evaluations reverse the Reed–Solomon repair bandwidth comparison

**11 bits on the subfield list and 10 bits on the ISA-L list** are the exact worst-erasure costs for six nodes and message dimension two. Each symbol is a byte, and helpers send binary-linear functions of their stored symbols. Table IV gives a feasible 12-bit repair on each list for these same parameters. At length sixteen and dimension two, the respective worst-erasure costs are 10 and 9 bits.

Solved 2026-11-25 (UTC), local solve commit `c398b8ae5928e259ba52c70a9c63bea6447670ad`. The clean proof snapshot is `3b5c0faf03cd68616965bd1e5954739def968eaf`. Unrefereed, internal review only.

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **False** (disproof) |
| **Source** | Dinh, Nguyen, Mohan, Boztas, Luong and Dau, Practical Considerations in Repairing Reed-Solomon Codes, ISIT 2022, [arXiv:2205.11015v1](https://arxiv.org/abs/2205.11015v1), p. 3 |
| **Posed** | 2022 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`DinhRepair.conjecture_false`](../../lean/Conjectures/DinhRepair/Proof.lean#L24) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/DinhRepair/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/dinh-nguyen-mohan-boztas-luong-dau-repair/verify.sh` |
| **Solved** | 2026-11-25 (UTC), development commit `c398b8ae5928` |
| **Lean source hash** | `dfe19ee9062d4ba6a4f7961f03b078153bfc841b`, the git tree of `lean/Conjectures/DinhRepair` at the solve commit |
| **Literature check** | 2026-11-28, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Original question

Dinh, Nguyen, Mohan, Boztas, Luong and Dau observed that their best subfield schemes tied or improved their best ISA-L schemes in every tabulated row. They ask “Showing that this is true in general for Reed-Solomon codes over F₂₅₆ (or finding a counterexample) is an interesting open problem.” The question appears in §IV-B of the v1 preprint dated 23 May 2022 and corresponding to ISIT 2022, pp. 2607–2612. [Original source, PDF p. 3](https://arxiv.org/pdf/2205.11015v1#page=3) · [Proceedings record](https://doi.org/10.1109/ISIT50566.2022.9834830)

For an evaluation list A, let B(A,k) be the maximum, over erased nodes in A, of the minimum number of bits summed over helpers required to recover that node on every codeword. Each erasure has its own scheme. The comparison asks whether the subfield list has B at most that of the ISA-L list for every 1 ≤ k < n ≤ 16. At (6,2) the subfield profile is (10,10,10,11,10,11), while all six ISA-L erasures cost 10 bits. This also violates dominance at corresponding positions. [Definition 2 and Table IV](https://arxiv.org/pdf/2205.11015v1#page=4) · [Proof and certificates](PROOF.md)

## Verification

From a checkout with Lean and Lake, Python 3, Node.js, and a C++20 compiler, run the following from the repository root.

```sh
./results/dinh-nguyen-mohan-boztas-luong-dau-repair/verify.sh
```

A fresh private clone rebuilt every entry module against pinned dependency caches, then replayed all eleven modules containing declarations with `leanchecker`. The complete verifier took 176.04 seconds with peak child RSS of 11.69 GiB on the research machine.

The result uses Lean 4.35.0 with mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The kernel accepts `DinhRepair.conjecture_false : ¬ DinhRepair.Conjecture`. The declarations `DinhRepair.six_optima` and `DinhRepair.sixteen_optima` prove all four displayed worst-erasure optima. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. Two numerical implementations construct and replay the dimension-two repairs. The proof derives the general dimension-two formula separately. Supplemental two-parity programs reproduce the (5,3) optima. Separate exact rank checks for Table II use reconstructed coefficients. Lean also verifies all 50 column-span sizes and both 18-bit maxima. The authors' coefficient download service returned HTTP 402. [Audit](AUDIT.md)

## Prior work and credits

We found no earlier resolution (search dated 2026-11-28). The trace-dual characterization is due to Guruswami and Wootters. Interference alignment for Reed–Solomon repair was developed by Shanmugam, Papailiopoulos, Dimakis and Caire. Dinh et al. posed the comparison and supplied the tabulated bounds and lifting framework. The proof uses the dimension of the affine span of reciprocal evaluation gaps to distinguish the two specified lists. Codex using GPT-6.2-astra assisted with the proof, formalization, code, source search and internal review. [Guruswami and Wootters](https://arxiv.org/abs/1509.04764) · [Shanmugam et al.](https://arxiv.org/abs/1312.2135)
