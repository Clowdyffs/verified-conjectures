# Audit of Conjecture 2.7

## Statement and conventions

The source is Ayyer, Linusson and Ravichandran, arXiv:2509.18788v1, submitted 2025-09-23. This is the only version listed in the submission history. The verbatim statement and equation (8) appear in the entry. [Submission record](https://arxiv.org/abs/2509.18788) · [§2.3](https://arxiv.org/pdf/2509.18788v1#page=8)

| Source hypothesis | Lean location and interpretation |
|---|---|
| Finite undirected base graph and vertices $u,v$ | `Statement.lean`, `Conjecture` quantifies over a finite type, a simple graph and both endpoints |
| Each base edge once, either red or blue | `Conjecture` requires a duplicate-free enumeration of the unordered edge set. `layers` and `choices` produce one binary choice per edge |
| Precisely the posts $T$ | `posts` inserts both-sheet switches at the listed vertices and `Conjecture` requires no repeats |
| Uniform forest colouring measure | `connected` counts each colouring once using mathlib’s `IsAcyclic` on the actual lifted graph |
| RR versus RB | `connected` uses `Reachable` from the lower copy to the specified target copy |
| Probabilities well defined | Both use one normalizing constant. In the witness the same-wired count alone proves it positive by `wired_add_connected`. Both independent replays give its value |
| Graph, endpoint and post membership | `AlternateWitness.es, ts, core, src, dst, core_keys, false_of_wired` |

The original notation allows switches at posts. If one insists on simple base paths and on the literal first and last edge colours, the degree argument in the proof establishes the same counts on this witness. Theorem 2.8 gives a conditional outerplanar characterization. This entry makes no assertion of an outerplanar witness. The Left to Solve Lean statement represents the ordinary Conjecture 1.7. We wrote a separate statement for Conjecture 2.7. [Statement](../../lean/Conjectures/AyyerLinussonRavichandranAlternate/Statement.lean) · [Graph](../../lean/Conjectures/AyyerLinussonRavichandranAlternate/AlternateWitness.lean) · [Problem record](https://lefttosolve.com/p/arxiv-2509.18788)

## Novelty search, 2026-11-29 UTC

Searched the original title, arXiv identifier, authors' later work, “arboreal bunkbed”, “alternate arboreal gas”, “forest bunkbed”, “outerplanar counterexample”, and combinations with Hollom, Gladkov, Pak, Zimin, GitHub, X and solved-conjectures. OpenAlex and Semantic Scholar listed no citing works in the queried records. The complete solved-conjectures path inventory had no title match. The Left to Solve problem had no solution and an empty steps tree. Two snapshots of its solved feed had 15,529 and 16,285 records respectively, with no relevant match. We found no earlier resolution (search dated 2026-11-29). [OpenAlex](https://openalex.org/W4416258468) · [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) · [Problem API](https://lefttosolve.com/api/problems/arxiv-2509.18788) · [Solved feed](https://lefttosolve.com/api/solved)

Earlier percolation counterexamples count configurations containing cycles. ALR's two-post theorems and Liu's reported three-post outerplanar result have different scopes. A MathDB catalogue attributes an outerplanar counterexample to ALR, but their paper states the conditional Theorem 2.8 and gives no such witness. Çiçeksiz–Ravichandran's edge-correlation bounds, Rayleigh inequalities and Pei's effective-conductance upper bound for the ordinary forest measure do not specialize to an ordering of the two alternate colouring marginals. [Percolation disproof](https://doi.org/10.1073/pnas.2420725122) · [Liu catalogue abstract](https://mathdb.com/abs/2611.00200) · [Correlation paper](https://arxiv.org/abs/2610.00549) · [Pei manuscript](https://peabrane.github.io/files/pei-2026-dancing-with-frustration.pdf)

## Internal review, 2026-11-29 UTC

A fresh-context internal reviewer read the source, identified the endpoint and simple-path interpretation issues addressed in the proof, and independently implemented direct component tracking in JavaScript. Its admissible, connected and wired counts agreed on both sides. The review also checked the later literature and the public reduction tree.

The MathDB catalogue identifier 2611.00200 for the reported Liu result is local to that catalogue, or erroneous as an arXiv identifier. The actual arXiv record with those digits is Banerjee and Brzeminski, *Tests of an EP-Preserving Wake Force*. We did not verify Liu’s reported theorem from a manuscript. Pei’s alphaXiv entry is an exclusive upload and lists Zenodo DOI 10.5281/zenodo.24047742. None of these records is a proof dependency. [arXiv record](https://arxiv.org/abs/2611.00200) · [Pei manuscript](https://doi.org/10.5281/zenodo.24047742)

A second fresh-context internal reviewer audited the release entry, the linked kernel modules and the public source. Linusson's original Model E₃ explicitly allows visiting the same base vertex on different sheets, and its endpoint convention permits immediate switching at a post. These conventions confirm the global lifted statement used here. The witness also refutes a literal first- and last-horizontal-edge interpretation. The reviewer independently reproduced the four-cycle example in ALR Figure 4 and suggested adding it as a formal source anchor. The Lean sanity theorem checks all 14 admissible colourings and the displayed connection counts. [Original alternate model, p. 5](https://arxiv.org/pdf/0811.0949#page=5) · [Endpoint convention, p. 12](https://arxiv.org/pdf/0811.0949#page=12) · [Figure 4 sanity lemma](../../lean/Conjectures/AyyerLinussonRavichandranAlternate/FigureFour.lean)

A fresh local clone of solve commit `e895bd9ffabd27b60eaac3fe59a99ad824931ae1` passed the Python and JavaScript replays, the source sanity lemma and the kernel theorem with its three standard axioms. The four certificate source files were regenerated byte for byte. Pinned mathlib dependencies were reused; the result modules were rebuilt.

The same clean checkout passed the verifier at `7007fe19d681fddf10a456bc312e11c5c29b4e37`, which adds serial replay with Lean 4.35's `leanchecker`. The proof sources and root import matched the solve commit byte for byte. All 16 result modules passed, including the four exact count certificates. The full verifier with the previously rebuilt objects took 111.70 seconds and reached 2,045,700 KiB peak RSS.
