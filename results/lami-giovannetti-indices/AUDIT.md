# Statement and novelty audit

The exact formulation is in §V B, Conjecture 1, Eq. (73) of arXiv:1411.2517v4, p. 11. Definition 1, Eqs. (9)–(11), p. 3, specifies the minima and infinity. The 2015 journal citation is J. Math. Phys. 56, 092201. [Source](https://arxiv.org/pdf/1411.2517v4) · [Journal](https://doi.org/10.1063/1.4931482)

| Source hypothesis or convention | Lean definition in Statement.lean | Reason |
|---|---|---|
| Any deterministic qubit channel | `Map`, `Channel` | Real affine Bloch representation, strictly positive homogeneous denominator, Choi positivity via its four real elementary symmetric eigenvalue polynomials |
| Any unitary qubit conjugation | `rot`, `Unitary` | Every SU(2) conjugation comes from a nonzero quaternion. Overall scale and the sign of the quaternion do not change the physical operation |
| First positive chain length, no ancillary control memory or postselection | `chain`, `cutoff` | k gap filters give k+1 uses. The empty list means one use. The universal quantifier ranges over every ordered list of that length |
| Entanglement breaking | `EB` | Published two-qubit partial-transpose determinant criterion applied to the physical Choi state |
| N = N_U | first equivalence in `Conjecture` | Equality of all upper cuts. EB is closed under pre- and postcomposition by channels |
| N_U = max n(Uφ) | second equivalence, `fixedCutoff` | Same single unitary in every gap. The outer U in the power preserves EB, as in the authors' proof of Theorem 4 |
| Infinity | `Conjecture` quantifies over all natural k | An infinite index has empty upper cut; bounded integer sets attain their maximum |

The negative witness addresses the second equality. All three uses are of identical fixed noise. The inner rotation has quaternion scalar component 19 and the outer has scalar component 15. Reversing these rotations changes the sign, which makes ordering a material check.

## Literature checked 2026-11-25 UTC

We found no earlier resolution (search dated 2026-11-25). Searches used the author names, “entanglement-breaking indices”, “unitary filters”, “repeated unitary”, “optimal filters”, “qubit”, “conjecture”, “repeater chains”, “entanglement-annihilating”, and public collection terms for GitHub, trureturing and X. The original authors' Theorem 3 proves the unitary formula for unital noise, Theorem 4 handles infinity, Theorem 8 covers unital index two, Example 3 covers depolarizing noise, and Example 5 requires dimension at least three. Our channel has a nonzero translation and the disputed index comparison is at finite length.

Cuevas et al. demonstrate that a unitary can amend a line. They do not bound all repeated unitaries versus two independently chosen controls. Masajada, Fellous-Asiani and Streltsov optimize placements of the source and initial states. Masajada, Philip and Streltsov study asymptotic entanglement under repeater protocols. Filippov, Frizen and Kolobova treat the initial state under two local noise channels and use invertible filters in their normal forms. These results do not imply either the published equality or this strict gap at three uses. [Experiment](https://doi.org/10.1103/PhysRevA.96.022322) · [Source placement](https://arxiv.org/abs/2506.06089) · [Repeaters](https://arxiv.org/abs/2605.23443) · [Two local noises](https://arxiv.org/abs/1708.08208)

## Working status

The final theorem builds; both exact implementations passed. The initial monolithic normalization was stopped for memory use and replaced by graded coefficient checks.


## Fresh-context internal review, 2026-11-25 UTC

A reviewer received only the source and this private entry. The exact wording is unchanged across v1 (2014-11-10), v2 (2014-11-21), v3 (2015-05-04), and v4 (2015-10-26). It is Eq. (69) in v1/v2 and Eq. (73) in v3/v4. The reviewer screened 27 citing works indexed by OpenAlex for W2123941581. The 2016 cut-and-paste construction reduces to ordinary amplitude damping, which already permits indefinite transmission with a fixed correcting unitary. The 2026 pulsed protocol changes bath polarization and compares selected static schedules. Neither gives this three-use comparison. [v1](https://arxiv.org/pdf/1411.2517v1#page=11) · [Cut and paste](https://arxiv.org/pdf/1604.08350) · [Pulsed control](https://arxiv.org/abs/2610.13135)

| Finding | Resolution |
|---|---|
| “Every repeated control” could include a fixed nonunitary channel. | Changed the title and drafts to “every repeated rotation”. The first equality remains open. |
| At infinity, individual finite indices need not in general attain an unbounded supremum. | The source uses infinity for an unbounded maximum. In addition, its Theorem 4 constructs an attaining fixed unitary in this case. The witness attains its finite maximum using identity. |
| Check both the signs and the order against matrix units. | The reviewer reproduced all four leading principal minors and both orderings. Reversal changes the determinant to +15031391899748558189184480568931/97291320336557114527438066558977147. |
| Check positivity over the full unitary continuum. | The reviewer parsed and tested all 324 binary forms and 165 positive residuals, expanded them and matched their polynomial to a direct composition on all 969 interpolation nodes. |
| The quantum criteria are expressed as scalar polynomials. | The reviewer tested the Choi characteristic coefficients and determinant signs at all 2,380 nodes of a degree-four interpolation simplex in the 13 coordinates. The determinant criterion and the Choi theorem are standard published equivalences used in the statement audit. |

Statement source line references are `Map` 37, `Channel` 56, `EB` 62, `rot` 66, `Unitary` 72, `chain` 75, `cutoff` 80, `fixedCutoff` 84, and `Conjecture` 90.

## Clean replay and solve conditions, 2026-11-25 UTC

A fresh detached clone of private proof checkpoint `2a22da69b398e8bcc9cd9365c49c6e5527898b27` started with no local build products. It shared the private Git object store and the pinned Lake dependency cache. The complete verifier rebuilt 31 project modules, checked the three allowed axioms and replayed all 30 declaration-bearing modules with Lean's `leanchecker`. Python and JavaScript both printed the exact witness value and the index comparison. The replay took 574 seconds and sampled peak aggregate process RSS was 5,056 MiB. The theorem is `LamiGiovannetti.conjecture_false : ¬ LamiGiovannetti.Conjecture`. The statement audit, full disproof, Lean kernel check, independent exact replay, fresh-context internal review and literature check are complete. The solve date is 2026-11-25 UTC.

## Release rehearsal, 2026-11-25 UTC

A separate fresh checkout of `07f57cbc0ccb1af87e0d88606842d39c8a376c79` generated a local release-format copy in a private temporary directory. Its Git repository had no remote. The release structural check reported five entries and zero problems. The result's Lean sources and verifier matched the private source. Using the pinned dependency cache and the exact project build products from the cold clone, the release copy passed its complete verifier, axiom audit and all 30 module replays in 144 seconds with sampled peak aggregate RSS of 5,056 MiB. The weighted lengths of the four draft posts were 141, 240, 236 and 255. The paper section and bibliography compiled together. All internal review findings are closed. The previous withdrawn entry has its correction recorded. The novelty check covers posting through 2026-12-02 UTC. The user decides when to publish.

## Priority and release check, 2026-11-28 UTC

We found no earlier resolution (search dated 2026-11-28). Search terms included “single unitary filter”, “entanglement-breaking indices”, “qubit”, “unitary filters”, “counterexample”, the authors' names, and variants restricted to GitHub, X and trureturing. Lami's 2014 master's thesis, chapter 4, distinguishes the single-unitary question (Conjecture 4.5) from the sufficiency of unitary filters (4.4). Example 4.5 disproves 4.4 in dimensions at least three. Theorems 4.6 and 4.7 address unital qubits and an infinite index respectively. The nonzero translation in this entry excludes the first hypothesis and its repeated-unitary cutoff of three excludes the second. The journal paper combines the two questions in Eq. (73). [Thesis](https://core.ac.uk/download/79615413.pdf) · [Journal formulation](https://arxiv.org/pdf/1411.2517v4#page=11)

The 2017 optical experiment inserts one unitary between two channels. A comparison of two independently chosen gaps with every fixed unitary requires at least three uses. The 2026 pulsed construction changes the bath polarization, the repeater paper optimizes asymptotic chains with intermediate LOCC, and the recent coherence-breaking result concerns diagonality of the output in a selected basis. None supplies the fixed-versus-varying qubit entanglement-breaking comparison. [Optical experiment](https://doi.org/10.1103/PhysRevA.96.022322) · [Pulsed control](https://arxiv.org/abs/2610.13135) · [Repeater limits](https://arxiv.org/abs/2605.23443) · [Coherence amendment](https://www.trureturing.org/research/yang-chen-li-fei-wang-2018-coherence-breaking-amendment/)

The release rehearsal above remains applicable: the full Lean module directory, umbrella, verifier and both exact replays match the rehearsed snapshot. A public release must make the result link live before posting the thread. With this search the seven-day window extends through 2026-12-05 UTC.
