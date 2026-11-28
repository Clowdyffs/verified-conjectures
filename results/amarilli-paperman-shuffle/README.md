# Shuffling into allowed pairs

Given any number of binary strings, one pass decides whether their letters can be interleaved, in order within each string, so that every consecutive block of two is **aa**, **bb** or **ab**. After each prefix, all three counters are bounded by its length. A second algorithm decides the same problem on two tapes in at most 6m+6 transitions for an encoding of length m, including one separator per chain.

<!-- glance:start -->
## At a glance

| | |
| :--- | :--- |
| **Answer** | **True** (proof) |
| **Source** | Amarilli and Paperman, Topological Sorting under Regular Constraints, companion page compiled 2026-07-23 |
| **Posed** | 2026 |
| **Verification** | `lean-complete`: the Lean kernel checks the exact statement |
| **Lean theorem** | [`PairShuffle.tractability`](../../lean/Conjectures/AmarilliPapermanShuffle/Tape.lean#L142) |
| **Formal statement** | [`Statement.lean`](../../lean/Conjectures/AmarilliPapermanShuffle/Statement.lean) |
| **Toolchain** | Lean v4.35.0, mathlib [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| **Replay** | [`verify.sh`](verify.sh), run as `results/amarilli-paperman-shuffle/verify.sh` |
| **Solved** | 2026-11-28 (UTC), development commit `37255f0cc5df` |
| **Lean source hash** | `4cfaaff5f70154b878a5af9673c7888fea466701`, the git tree of `lean/Conjectures/AmarilliPapermanShuffle` at the solve commit |
| **Literature check** | 2026-11-28, see [AUDIT.md](AUDIT.md) |
| **Status** | `ready`, unrefereed, internal review only |
<!-- glance:end -->

## Original conjecture

> Conjecture: The CSh-problem for $(aa+bb+ab)^*$ is in PTIME.

The claim concerns disjoint chains of arbitrary lengths. The authors’ companion page poses it explicitly and suggests distinguishing a chain longer than all others combined. Its displayed compile date is July 23, 2026. The underlying ICALP paper appeared in 2018. [Companion page](https://paperman.name/prob/dag_page/#ad-hoc-cases) · [ICALP paper](https://doi.org/10.4230/LIPIcs.ICALP.2018.115)

## Verification

The kernel checks both algorithms on arbitrary lists of binary strings. The counter algorithm processes one token at a time. The two-tape machine counts individual head moves, including rewinds, and proves the conjectured polynomial time on the explicit tuple encoding. [Statement](../../lean/Conjectures/AmarilliPapermanShuffle/Statement.lean) · [Tape transitions](../../lean/Conjectures/AmarilliPapermanShuffle/TapeMachine.lean) · [Time proof](../../lean/Conjectures/AmarilliPapermanShuffle/Tape.lean) · [Audit](AUDIT.md)

From the repository root run `./results/amarilli-paperman-shuffle/verify.sh`. This requires Python 3.10+, Node.js, and the collection’s pinned Lean 4.35 toolchain including Lake and leanchecker. The verifier rebuilds this standard-library-only module offline, audits the kernel axioms and checks two exact implementations across 7,839 input families.

**Solved 2026-11-28 UTC**, private solve commit `37255f0cc5df7174abcbb882c924216982d4210f`. A fresh checkout passed the complete result replay, an owning-package Lake build and kernel replay.

Amarilli and Paperman posed the question and suggested the chain-length split. OpenAI Codex (GPT-6.2 Astra) assisted with the solution, checking, formalization and writing. Unrefereed, internal review only.
