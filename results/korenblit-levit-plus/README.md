# Read-once expressions minimize the number of plus operators

**Solved 2026-11-28 UTC.** The proof sources are pinned to development commit `ea51becf7a882123a46548ac8450332c0d34825c`.

A series–parallel graph has one expression obtained from its construction tree. Rewriting that expression, even with repeated edge labels, cannot reduce the number of plus signs. The same minimum holds for OR gates in a read-once positive Boolean formula. Both statements follow by setting one leaf to its parent's neutral value and counting which gates survive. [Proof](PROOF.md)

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **True** (proof) |
| **Source** | Mark Korenblit and Vadim E. Levit, On the Minimum Number of Plus Operators in Expressions of Series-Parallel Graphs and in Read-Once Functions, IWOCA problem sheet |
| **Posed** | 2014 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`KorenblitLevit.Expr.graph_minimum`](../../lean/Conjectures/KorenblitLevit/Proof.lean#L197) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/KorenblitLevit/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/korenblit-levit-plus/verify.sh` |
| **Solved** | 2026-11-28 (UTC), development commit `ea51becf7a88` |
| **Lean source hash** | `2abdfaf49e36bf4c175b9cfdd3964c6b95b9b4e4`, the git tree of `lean/Conjectures/KorenblitLevit` at the solve commit |
| **Literature check** | 2026-11-28, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## The questions

Korenblit and Levit conjecture that “the LRSP has a minimum number of plus operators”. Here LRSP is the recursive expression of a two-terminal series–parallel directed graph with distinct edge labels. A plus is disjoint union and multiplication concatenates edge-label words. They also ask for the corresponding OR-count minimum for read-once functions. The positive, binary AND/OR basis is essential. For example, allowing unrestricted internal negation gives a zero-OR representation of a binary disjunction by De Morgan's law. The graph theorem additionally allows competing expressions that derive a path more than once, as long as their path sets agree. [Problem sheet, pp. 1–2](https://tomasz-radzik.github.io/IWOCA/problems/Korenblit2014.pdf)

## Verification

Run `./results/korenblit-levit-plus/verify.sh` from the repository root. Lean 4.35.0 checks both universal statements with the standard library. With an existing pinned dependency cache, set `PROOFS_LEAN_PACKAGES` to its packages directory. If Git globally rewrites HTTPS remotes to SSH, run the cached replay with `GIT_CONFIG_GLOBAL=/dev/null`. Both final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The clean proof-snapshot replay took 3.35 seconds with peak child RSS 1,157,476 KiB. The exact Python replay checks every read-once function through four variables against a truth-table minimization over all finite positive formulas. Both implementations check the six paths and three plus operators of the authors' example. [Statement](../../lean/Conjectures/KorenblitLevit/Statement.lean) · [Audit](AUDIT.md)

Korenblit and Levit posed the questions. Wegener used the OR-elimination step in a threshold-function lower bound. The original private research pass was AI-assisted. OpenAI Codex (GPT-6.2 Astra) assisted with the gate-elimination argument, Lean formalization, exact replay and internal review. Unrefereed, internal review only. [Wegener, §6.3, proof of Theorem 3.1(ii)](https://eccc.weizmann.ac.il/resources/pdf/cobf.pdf)
