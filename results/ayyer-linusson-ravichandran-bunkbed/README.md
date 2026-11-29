# The bunkbed conjecture for the arboreal gas is false

**At the uniform activity $\lambda=1/64$, a finite simple bunkbed graph has strictly greater cross-sheet than same-sheet connection probability.** Every edge, including every rung, is optional. The graph comes from a path on 21 vertices, ten centres, internally disjoint length-two paths and pendant leaves. The proof uses a finite family of ordinary graphs and forces centre rungs by varying the numbers of leaves. [Proof and exact counts](PROOF.md)

Solve date 2026-11-29 UTC, commit `25e3c76b5fb7ba116b5ebfb602b235708b3c0996`. Kind `disproof`, verification level `lean-complete`.

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **False** (disproof) |
| **Source** | Ayyer, Linusson and Ravichandran, The bunkbed problem and the random cluster model, [arXiv:2509.18788v1](https://arxiv.org/abs/2509.18788v1) (2025) |
| **Posed** | 2025 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`ArborealBunkbed.ordinary_false`](../../lean/Conjectures/AyyerLinussonRavichandran/Disproof.lean#L73) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/AyyerLinussonRavichandran/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/ayyer-linusson-ravichandran-bunkbed/verify.sh` |
| **Solved** | 2026-11-29 (UTC), development commit `25e3c76b5fb7` |
| **Lean source hash** | `d7fc7a2bdb9b7db7cf62adad620cd7e093d94ff6`, the git tree of `lean/Conjectures/AyyerLinussonRavichandran` at the solve commit |
| **Literature check** | 2026-11-29, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Original statement

> Let $G$ be a graph and $u,v$ be vertices of $G$. Then
> $\mu^{\mathrm F}_{\widetilde G,\lambda}(u_1\leftrightarrow v_1)\geq\mu^{\mathrm F}_{\widetilde G,\lambda}(u_1\leftrightarrow v_2).$

The measure gives an unrooted spanning forest $F$ weight proportional to $\lambda^{|F|}$. The same positive normalizer appears on both sides. The result refutes Conjecture 1.7 of Ayyer, Linusson and Ravichandran. Their separate alternate-colouring conjecture has its own graph, theorem and entry. [ALR, Conjecture 1.7](https://arxiv.org/pdf/2509.18788v1#page=3) · [Conjecture 2.7 entry](../ayyer-linusson-ravichandran-alternate/README.md)

## Verification

Run `./verify.sh` from this directory in a checkout of the collection. The Python and JavaScript implementations compare all three decisive integers, including the signed difference, and print their complete decimal expansions. The verifier builds the two certificate branches in sequence and checks the axioms of both the fixed-activity theorem and the negation of the original conjecture. The Lean source uses the shared component-label and path-word definitions shipped with the alternate entry. The kernel checks the physical graph realization, the effect of arbitrarily many optional leaves, the subdivision operators, both raw recurrences and the strict reversal. [Verifier](verify.sh) · [Statement](../../lean/Conjectures/AyyerLinussonRavichandran/Statement.lean) · [Final theorems](../../lean/Conjectures/AyyerLinussonRavichandran/Disproof.lean)

The kernel theorem proves existence of finite leaf counts. It gives no numerical lower bound on the reversal probability across the family. The integers printed by the verifier are scaled forest counts after forcing the centres. [Trust base, source and literature audit](AUDIT.md)

We found no earlier resolution (search dated 2026-11-29). Arvind Ayyer, Svante Linusson and Mohan Ravichandran posed the conjecture and established special cases. Alex Ashworth is the manuscript author. Clowdyffs is the collection credit. OpenAI Codex, GPT-6.2 Astra, assisted with the research, code and formalization. Unrefereed, internal review only.
