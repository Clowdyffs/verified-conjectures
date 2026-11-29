# The alternate bunkbed conjecture for the arboreal gas is false

A simple graph on 31 vertices with ten posts has **1,454 more cross-colour connections than same-colour connections** among 1,040,863,067,876 admissible edge colourings. The connection probability from red to red is 92,660,781,210 divided by this total. From red to blue the numerator is 92,660,782,664. The endpoints are distinct and neither is a post. [Graph and proof](PROOF.md)

Solve date 2026-11-29 UTC, commit `e895bd9ffabd27b60eaac3fe59a99ad824931ae1`. Kind `disproof`, verification level `lean-complete`.

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **False** (disproof) |
| **Source** | Ayyer, Linusson and Ravichandran, The bunkbed problem and the random cluster model, [arXiv:2509.18788v1](https://arxiv.org/abs/2509.18788v1) (2025), §2.3 |
| **Posed** | 2025 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`ArborealBunkbed.alternate_false`](../../lean/Conjectures/AyyerLinussonRavichandranAlternate/AlternateDisproof.lean#L8) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/AyyerLinussonRavichandranAlternate/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/ayyer-linusson-ravichandran-alternate/verify.sh` |
| **Solved** | 2026-11-29 (UTC), development commit `e895bd9ffabd` |
| **Lean source hash** | `5fee6f1f6e9f99a5ed36ee8cf72bafaf217525ee`, the git tree of `lean/Conjectures/AyyerLinussonRavichandranAlternate` at the solve commit |
| **Literature check** | 2026-11-29, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Original statement

> Let $G$ be a graph, $T\subset V$ a set of posts and $u,v$ vertices. Then
> $\nu^{\mathrm F}_{G,T}(u\leftrightarrow_{RR}v)\geq\nu^{\mathrm F}_{G,T}(u\leftrightarrow_{RB}v).$

Every base edge receives one colour. A path can switch colours at a post. The measure is uniform on colourings whose lift, with those switches, is a forest. [Original source, §2.3, Conjecture 2.7](https://arxiv.org/pdf/2509.18788v1#page=8)

## Verification

Run `./verify.sh` from this directory with the repository's pinned Lean package, Python 3 and Node.js. Python counts forests after identifying terminal pairs. JavaScript keeps the three terminals and counts connections directly. The kernel proves `ArborealBunkbed.alternate_false : ¬ ArborealBunkbed.AltStatement.Conjecture`. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. The certificate generator is outside the trust base. [Statement](../../lean/Conjectures/AyyerLinussonRavichandranAlternate/Statement.lean) · [Theorem](../../lean/Conjectures/AyyerLinussonRavichandranAlternate/AlternateDisproof.lean) · [Replay](verify.sh)

We found no earlier resolution (search dated 2026-11-29). The paper also asks a separate question about ordinary forests with optional rungs in Conjecture 1.7. The theorem in this entry addresses Conjecture 2.7. [Source audit and internal review](AUDIT.md)

Arvind Ayyer, Svante Linusson and Mohan Ravichandran posed the conjecture and proved special cases. Alex Ashworth is the manuscript author. Clowdyffs is the collection credit. The research, code and formalization used OpenAI Codex, GPT-6.2 Astra. Unrefereed, internal review only.
