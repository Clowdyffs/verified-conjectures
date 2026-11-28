import Conjectures.WulfTreePacking.Proof

namespace Wulf
/-- The three spanning trees in Wulf's three-vertex example are the
stars centered at its three vertices. -/
private def star (c : Fin 3) : SimpleGraph (Fin 3) where
  Adj a b := a ≠ b ∧ (a = c ∨ b = c)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (c : Fin 3) : DecidableRel (star c).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a = c ∨ b = c)))

private theorem tree_star (c : Fin 3) : TreeGraph (star c) := by
  apply (tree_iff_mathlib _).mpr
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have reach (a : Fin 3) : (star c).Reachable c a := by
      by_cases h : c = a
      · subst a; rfl
      · exact SimpleGraph.Adj.reachable (G := star c) ⟨h, Or.inl rfl⟩
    exact ⟨fun a b => (reach a).symm.trans (reach b)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    fin_cases c <;> decide

theorem triangle_packing : Pack (⊤ : SimpleGraph (Fin 3)) (fun _ => 2) 3 := by
  classical
  refine ⟨star, fun i => ⟨le_top, tree_star i⟩, ?_⟩
  intro e _
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet]
    have eq : (Finset.univ.filter (fun i : Fin 3 => (star i).Adj a b)) ⊆ {a, b} := by
      intro i hi
      obtain ⟨_, h⟩ := Finset.mem_filter.mp hi
      rcases h.2 with rfl | rfl <;> simp
    exact (Finset.card_le_card eq).trans (by simpa using Finset.card_insert_le a ({b} : Finset (Fin 3)))

theorem triangle_schedule : Linear (⊤ : SimpleGraph (Fin 3)) (fun _ => 2) 2 :=
  sharp_upper 3 (by decide) _ ((connected_iff_cuts _).mp SimpleGraph.connected_top) _ 3 triangle_packing

end Wulf
#print axioms Wulf.triangle_schedule
