# Broadcasting on the two-dimensional regular grid

For every fixed crossover probability δ strictly between 0 and 1/2, every common two-input Boolean gate and every fixed choice of a unary Boolean map at each end, the total variation distance between the two root-conditioned laws of the entire depth-k layer tends to zero. Hence the optimal decoder’s error tends to 1/2. The left and right maps may differ. This proves the two-dimensional conjecture under both the general boundary convention in §I-C and the identity convention used for the numbered NAND conjecture. The decisive step certifies that the published potentials of Bresler, Guo and Polyanskiy for NAND and implication work throughout the noise interval. [Proof](PROOF.md) · [Prior potentials, §8](https://arxiv.org/pdf/2204.06357v3)

Solve date 2026-11-29 UTC. Kind `proof`, verification level `lean-complete`. The original identity-boundary proof is preserved at `ba0aa83ee5a52bfbcc5918595e0d2a41b383c924`. The extension was verified on the same UTC date. A clean local clone of its solve commit `656abcd90502e6a1d8ebaefae5f26d7d1ff8a629` passed the complete replay.

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **True** (proof) |
| **Source** | Makur, Mossel and Polyanskiy, IEEE Transactions on Information Theory 68(10), 6297–6334 (2022), [arXiv:2010.01390v2](https://arxiv.org/abs/2010.01390v2) §§I-A, I-C, II-B |
| **Posed** | 2018 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`GridBroadcasting.conjecture_any_boundary`](../../lean/Conjectures/GridBroadcasting.lean#L54) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/GridBroadcasting/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/makur-mossel-polyanskiy-broadcasting/verify.sh` |
| **Solved** | 2026-11-29 (UTC), development commit `656abcd90502` |
| **Lean source hash** | `72c4f320e6a84da31fe0f68736b8046312deb220`, the git tree of `lean/Conjectures/GridBroadcasting` at the solve commit |
| **Literature check** | 2026-11-29, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Original statement

> We conjecture that it is impossible to propagate information in a 2D regular grid regardless of the noise level and the choice of processing function.

The abstract states the two-dimensional question. The general prediction in §I-A also mentions higher dimensions. The two-dimensional question can be traced to the authors' 2018 preprint, §I-A. Section I-C of the 2022 paper fixes independent edge noise, a fair root and observation of all k+1 sites at depth k. It allows a general unary rule at the two indegree-1 boundary vertices. Section II-A, the setting for every theorem and numbered conjecture in the paper, fixes that rule to the identity. The theorem covers both readings and permits the two ends to choose their maps separately. There are 16 interior gates and 16 ordered pairs of unary maps. The numbered NAND conjecture specializes the interior gate. [Source and conventions](SOURCES.md) · [2018 preprint](https://arxiv.org/pdf/1803.07527v1) · [Journal article](https://doi.org/10.1109/TIT.2022.3177667)

## Verification

From the repository root run `bash results/makur-mossel-polyanskiy-broadcasting/verify.sh`. The verifier checks pinned dependencies, independently reconstructs the finite certificate in Python and JavaScript, builds the Lean proof, checks the axiom reports and replays its declarations with Lean’s kernel checker. The small exact layer laws are also reproduced. [Verification audit](AUDIT.md) · [Small-grid reproduction](REPRODUCTION.md)

Lean checks `GridBroadcasting.conjecture_any_boundary : GridBroadcasting.ConjectureAnyBoundary`, the original `GridBroadcasting.conjecture_true`, and the numbered NAND theorem `GridBroadcasting.nand_conjecture`. The identity specialization has exactly the original conditional laws and TV function, as proved in `Ends.law_identity` and `Ends.tv_identity`. The three limit declarations use only `propext`, `Classical.choice` and `Quot.sound`. The toolchain is Lean 4.35.0 with mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. [Formal targets](../../lean/Conjectures/GridBroadcasting/Statement.lean) · [Identity specialization](../../lean/Conjectures/GridBroadcasting/Laws.lean) · [Final theorems](../../lean/Conjectures/GridBroadcasting.lean)

## Prior work and credits

MMP proved the AND and XOR cases, including their equivalents. BGP proved NAND and implication for all sufficiently small noise levels and cited high-noise bounds. Their Remark 4 explicitly identifies the intermediate-noise gap. In 2018 a talk abstract claimed the symmetric case. The later journal paper leaves NAND open and the talk makes no claim for implication. The ISIT 2021 conference version calls its NAND result partial and reduces the 16 common gates to AND, XOR, NAND and implication. For the full all-gates statement, we found no earlier resolution (search dated 2026-11-29). [Search record](SOURCES.md) · [Talk abstract](https://simons.berkeley.edu/talks/broadcasting-directed-acyclic-graphs)

Manuscript byline Alex Ashworth. Collection credit Clowdyffs. Anuran Makur, Elchanan Mossel and Yury Polyanskiy posed the question and developed the growing-grid reduction. Guy Bresler, Chenghao Guo and Yury Polyanskiy constructed both potentials. The formal target's finite-sum presentation follows tox5tox5's catalogue formulation. OpenAI Codex, GPT-6.2-Astra, performed the certificate search, formalization, drafting and fresh-context internal review. Claude Code, Claude Opus 5.5, performed a further internal review and clean replay. Unrefereed, internal review only.
