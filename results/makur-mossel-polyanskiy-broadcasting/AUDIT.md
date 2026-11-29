# Source and verification audit

## Formal target

| Source requirement | Declaration in Statement.lean |
|---|---|
| k+1 ordered binary sites | Row, line 20 |
| Common deterministic two-input Boolean function | Gate, line 21 |
| One independent binary symmetric channel per edge; independent pair for each interior gate | wire and interior, lines 24–28 |
| Noisy identity boundaries in §II-A | site, lines 31–34 |
| Independent conditional update across all children | transition, lines 37–38; Ends.transition, lines 73–74 |
| Root-conditioned law and whole-layer TV under identity boundaries | law and tv, lines 41–47 |
| Identity-boundary all-gates limit and numbered NAND case | Conjecture and NandConjecture, lines 49–53 |
| Unary map after receiving the noisy bit in §I-C (2); permits separate fixed maps at the two ends | Ends, unaryWire and Ends.site, lines 55–71 |
| General root-conditioned law, whole-layer TV and limit at every fixed 0<p<1/2 | Ends.law, Ends.tv and ConjectureAnyBoundary, lines 76–86 |

The conditional distributions determine the optimal error for the fair prior through MMP (3). See the [source conventions and dated queries](SOURCES.md) and the [finite replay](REPRODUCTION.md). The principal target is the *whole* 2D assertion. “Conjecture 1” alone names only NAND.

## Internal review, 2026-11-29 UTC

A fresh-context Codex agent received only the sources, proof entry and its verifiers. It checked the model against both primary papers, searched for earlier resolution, re-derived the ternary probabilities, and independently reconstructed all 200 coefficient graphs using BigInt and Floyd–Warshall.

| Finding | Resolution |
|---|---|
| A 2018 Simons Institute talk abstract claims all symmetric gates, although the authors' 2022 paper poses the NAND case explicitly. | Documented the conflict and narrowed the dated novelty conclusion to the all-gates theorem. The talk does not claim implication. |
| Generic Python optimization removed an assertion that originally contained the test call itself. | Changed the replay to execute the calculation unconditionally, raise an explicit failure and run a standalone JavaScript replay. Fresh reviewer reran both successfully with PYTHONOPTIMIZE=1. |
| The proof needs probability of at least one uncertainty to tend to zero. Bounded mean alone does not imply extinction or vanishing mean. | Bounded mean plus a uniform one-step extinction chance on small nonempty rows proves the required survival limit. Conditioning on the finite first boundary-strip coupling time is valid. |
| The 2D problem predates the 2020 paper. Numbered Conjecture 1 captures only NAND. | The entry dates the general 2D question to March 2018 and states both scopes separately. |
| No further flaw in the written proof or either replay. | This review covered the written route. The formal proof uses the strengthened drift described below. |

## Certificate and trust

The real row parameter is distinct from depth. For Python and JavaScript, ten closed noise intervals are checked per gate. At each interval, eight coefficient graphs test drift and two test domination. Every graph has 27 triple states and 81 directed quadruple edges. All arithmetic affecting a verdict is exact. The Lean verification uses two rational parameter intervals, carrying explicit integer vertex functions whose differences certify all edge inequalities. Both external replays also reconstruct the strict drift in the two Lean intervals. Python reconstructs the stored vertex polynomials byte for byte. JavaScript checks every coefficient graph independently with Floyd–Warshall.

The public catalogue record had no solution and no reduction steps. Its source file instantiates the one-input processing rule with identity. The catalogue's `sorry` was not imported. We wrote the source-faithful proposition locally and checked the layer-laws' normalization, positivity, nonvacuity and depth-zero TV. On the unsplit interval the implication drift coefficient test failed. Subdivision recovers the certificate. For each fixed admissible probability the bonus gives a positive loss per uncertain site. A single symbolic certificate without a split is unnecessary.


## Kernel statement and trust base

[Statement.lean](../../lean/Conjectures/GridBroadcasting/Statement.lean) defines both targets. The working tree build accepted the full theorem and the numbered NAND theorem. The final proof handles the distinct unary boundary and incoming edge laws, all k+1 positions, and all 16 truth tables. Each axiom report contains exactly `propext`, `Classical.choice` and `Quot.sound`. The local integer certificate and gate classification use ordinary kernel reduction. The external calculations provide independent replays and contribute no axioms.

## Second fresh-context internal review, 2026-11-29 UTC

A new reviewer received the original source and the result entry with its Lean files. It compared the formal statement with the primary source, checked the stochastic coupling, strip transfer, dyadic parity and classification of all 16 gates, and imported the compiled theorem to inspect its statement and axioms. It found no mismatch or proof gap. It checked BGP’s printed coefficients, the 2018 symmetric-gate claim and the scope of the diagonal bond-game theorem. Its fresh catalogue scan found no earlier all-gates resolution.

The reviewer flagged that the original written proof and replays used non-strict drift while the formal proof uses strict drift. The proof now presents both transfer arguments. Python reconstructs Lean’s strict vertex data, and the separate JavaScript program checks the two strict bands as well as the ten non-strict ones. Both corrected replays passed. No finding remains open.

## Clean replay and announcement clearance, 2026-11-29 UTC

A clean, detached local clone of solve commit `ba0aa83ee5a52bfbcc5918595e0d2a41b383c924` started with no result build artifacts. The dependency cache was shared. Every pinned package revision matched the manifest. The complete verifier passed in 86.4 seconds with a maximum child-process RSS of 4,275,860 KiB. The build accepted the final declaration, both named axiom audits passed, and Lean’s checker replayed all 20 result modules. Python reconstructed the exact vertex tables and JavaScript independently checked every coefficient graph and all twelve sample NAND distances. The solve commit pins Lean directory `c0733031f7a0224960ff38455c90f59ca5dfd1cb` and root blob `47c646e0c4fcc3548aa774261bbd330c984898c3`.

The four announcement posts fit the 280-character weighted limit. The manuscript section compiled with its bibliography. Both internal reviews are closed. The collection ledger records the prior Johnson–Hillar withdrawal and shows no outstanding correction. The 2026-11-29 novelty check supports posting through 2026-12-06 UTC.

## Third internal review and clean replay, 2026-11-29 UTC

Claude Code (Claude Opus 5.5) reviewed the entry in a fresh context. It read `Statement.lean` against the source model and checked the cyclic drift, the boundary-strip transfer and the 16-gate classification in the written proof. It scanned the Lean sources for `sorry`, `native_decide`, `implemented_by`, `extern`, `unsafe` and kernel-skipping options. A later recheck of `Certificate.lean` records both resource settings, `maxRecDepth 65536` and `maxHeartbeats 0`. Neither bypasses kernel checking. It ran `verify.sh` from a fresh shallow clone of `13b1f201610389c2739356812f64f2d1f21da204`. The run passed in 83 seconds. Both axiom reports listed exactly `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker` replayed all 20 modules. `publish/prepare_one.py` built a 35-path release patch, and the release structural check passed.

| Finding | Resolution |
|---|---|
| The README said §I-C fixes identity boundaries. §I-C allows a general unary rule f1. Only §II-A fixes the identity. | Corrected the README. It now names the identity-boundary reading of §II-A, which is the setting of all the paper's theorems and of Conjecture 1. `Statement.lean`, `SOURCES.md` and `paper.tex` already stated this convention. |
| SOURCES.md did not describe the ISIT 2021 conference version. | Read its text. It calls the NAND result partial, conditional on supermartingales with numerical evidence. Its conclusion enumerates the 16 common two-input gates and reduces them to AND, XOR, NAND and IMP. This matches the formal scope. Added to SOURCES.md and the README. |
| The AI disclosure named only Codex. | Added this review to the README, paper.tex and reply 3. |

No mathematical or formal finding is open. At this review the non-identity unary rules (NOT and the two constants) remained open in the entry. The subsequent extension is audited below.

## Fixed arbitrary boundary maps, 2026-11-29 UTC

The final generalized proposition uses two functions of type `Bool → Bool`, fixed across layers. Taking both equal gives the common function in §I-C equation (2). The directed noise enters before the function. Each child uses its own edge randomness. The law of the entire row is marginalized over the preceding row for each root and normalized in the TV definition by a factor of two. Taking both maps to be identity reproduces the original conditional laws at every depth (`Ends.law_identity`), the same TV functions (`Ends.tv_identity`), and the same limit proposition (`identityBoundary_iff`). The original `Conjecture` and `conjecture_true` declarations and the original identity proof snapshot are preserved.

| Candidate step or review finding | Resolution |
|---|---|
| A backward AND test stays a positive conjunction. | A copied NOT at a boundary takes a coordinate to its negation. The invariant now permits an arbitrary joint predicate on the two endpoints. If no interior literal is selected, resetting the endpoint inputs makes the whole test constant. |
| XOR always has the ordinary dyadic Pascal mask. | Take one constant boundary and the other identity. At depth two the root changes a boundary bit and an interior bit. The mask is the sum of two shifted Pascal rows with coefficients equal to the two unary slopes. Its support at depth 2ᵐ+1 lies in the first and last two sites. |
| A constant boundary may assign probability zero to one output, so a ratio of site probabilities may be undefined. | The finite kernel proof compares the incoming-wire masses before marginalizing and proves a multiplicative inequality without division by site probabilities. |
| Reflection or complementation with unmodified endpoints could change the law. | The formal identities swap the ordered maps under reflection and conjugate each by Boolean complementation under duality. |
| Some comments still described identity endpoints or used p for the generalized per-step kill probability q. | Updated the Statement, Forgetting and CommonNoise comments. The source map above distinguishes the two-dimensional conventions. |

A fresh-context internal reviewer compared the entry with the source, inspected the full Lean proof and imported the compiled declarations. The reviewer separately checked the XOR mask and its sparse support for all 16 ordered pairs through depths 1–65 (1,040 depth/pair comparisons), and checked the AND cases, strip transfer and symmetry transformations. The catalogue and literature recheck is recorded in [SOURCES.md](SOURCES.md). The reviewer also clarified the cyclic scope of the loss-per-site statement in Reply 2. All findings are closed.

The Python and JavaScript replays compare all 4,608 small conditional laws byte for byte and check the original two all-noise potential certificates. Lean checks the generalized limit for all depths, rather than extrapolating from this computation. The axiom reports for `conjecture_any_boundary`, `conjecture_true` and `nand_conjecture` each contain exactly `propext`, `Classical.choice` and `Quot.sound`.

## Extension replay and clearance, 2026-11-29 UTC

A fresh detached local clone of `656abcd90502e6a1d8ebaefae5f26d7d1ff8a629` contained no project build artifacts and used the pinned dependency cache. The final verifier ran in 92.2 seconds with maximum child-process RSS 4,275,436 KiB. It compared all 4,608 conditional laws byte for byte, independently replayed the strict and non-strict potential checks, built the general theorem, type-checked its specialization to a common boundary map and checked four axiom reports. The three limit theorems and the identity equivalence all used exactly `propext`, `Classical.choice` and `Quot.sound`. The kernel checker successfully replayed all 22 modules. The proof tree is `72c4f320e6a84da31fe0f68736b8046312deb220` and the module root blob is `3b8bb95e126be313ba800dfdcd8281de7f40574c`.

The original proposition and theorem declaration, including the original theorem’s proof text, matched the preceding reviewed commit byte for byte. The revised manuscript compiled with its bibliography. Each announcement post fits the 280-character weighted limit. The review found no outstanding correction. The literature check covers posting through 2026-12-06 UTC.
