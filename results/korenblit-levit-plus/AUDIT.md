# Internal audit

| Source condition | Formal counterpart |
|---|---|
| Each edge has a unique label. The LRSP follows the graph's recursive construction. | `Expr.gate` encodes series or parallel composition, `vars.Nodup` imposes global distinctness. Two terminals identify the ends of each operand during composition. |
| Plus takes the union of paths, and product concatenates labels. | Inductive `Path`, including the order of the concatenated words. `GraphConjecture` requires equality of path sets. |
| Count every syntactic occurrence of a binary plus. | `Expr.plus` adds the two subtree counts and one for an OR/parallel node. |
| Every competing formula computing the read-once function is compared. | `Eqv` quantifies every Boolean valuation. Competing leaves may repeat or use extra variables. `BooleanConjecture` specifies the positive binary basis exemplified by the source. |
| Source example on six labels | `exampleGraph` checks distinctness, the three plus signs and exact list of six paths. The Python truth-table replay compares the displayed expansion on all 64 assignments. |

Negations are absent in the source examples, and the sheet does not explicitly define the Boolean basis. Free negations at internal gates can exchange OR for AND by De Morgan; the positive convention is thus stated in each claim. A formula is a tree, without paid or free shared intermediate nodes. Extra numeric constants or cancellations are outside the stated graph syntax. The graph question has an explicit operator list.

## Priority

Search dated 2026-11-28 UTC. Queries included “Korenblit Levit minimum plus operators”, “read once series parallel expressions minimum disjunctions”, and “read-once monotone functions number of conjunctions and disjunctions minimum gate elimination”. The workshop list links the problem sheet dated 15 October 2014. The classical characterization by unique intersections of minterms and maxterms concerns read-once recognition. Wegener already gives the precise path-to-first-OR elimination step for the threshold function in §6.3, Theorem 3.1(ii); the proof here applies it inductively to all read-once formulas. The technique predates the question. Neither that threshold lower bound nor minimization of the total number of gates alone implies the separate OR minimum. [Workshop list](https://tomasz-radzik.github.io/IWOCA/problems_list.html) · [Wegener](https://eccc.weizmann.ac.il/resources/pdf/cobf.pdf) · [Read-once characterization](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KLNSW93/paper.pdf)

## Review record

Fresh-context review and clean-checkout replay are logged separately from the original private draft. The earlier draft's affine-dimension argument is unnecessary for these two positive-formula claims. The final source uses gate elimination.

On 2026-11-28 a fresh-context internal reviewer independently derived the gate-elimination proof, checked the source scope, ran the exact replay, and rebuilt the Lean modules using Lean 4.35.0 and leanchecker. The reviewer identified the threshold-function precedent in Wegener and requested explicit credit and an explicit Boolean gate basis. Both changes are present in the entry. The source's irreducible expressions refute a factor-only transformation strategy. The restrictions used here do not need that strategy. The posers' 2022 paper measures label occurrences in its optimality claim. We found no earlier resolution (search dated 2026-11-28). [Korenblit and Levit, Discrete Applied Mathematics, 2022](https://doi.org/10.1016/j.dam.2022.04.015)

The complete verifier passed in a fresh local clone at `ea51becf7a882123a46548ac8450332c0d34825c` on 2026-11-28 UTC, including independent exact replay, Lake build, both axiom checks and leanchecker. An initial cache-based invocation inherited the workstation’s Git URL rewriting and Lake attempted to update read-only remote configuration. Ignoring the global rewrite for the cached invocation fixed setup. No proof or dependency change was needed.

A second clean private checkout of the verified entry at `144b2d1` passed the full verifier. Internal review closed the statement, proof and priority findings. The post and replies fit the weighted character limit (225, 236, 188 before any future edits). Cleared 2026-11-28 UTC.
