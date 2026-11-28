import Conjectures.WulfTreePacking.Bridge
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.Matroid.IndepAxioms

namespace Wulf
open SimpleGraph
variable {V : Type*} [Fintype V] [Nonempty V]

theorem connected_iff_cuts (G : SimpleGraph V) : G.Connected ↔ CutConnected G := by
  constructor
  · intro h S ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨p⟩ := h.preconnected u v
    obtain ⟨d, _, ha, hb⟩ := p.exists_boundary_dart S hu hv
    exact ⟨d.fst, ha, d.snd, hb, d.adj⟩
  · intro cuts
    refine ⟨fun u v => ?_⟩
    by_contra hn
    obtain ⟨a, ha, b, hb, hab⟩ := cuts {x | G.Reachable u x}
      ⟨u, Reachable.refl _⟩ ⟨v, hn⟩
    exact hb (ha.trans hab.reachable)

theorem tree_iff_mathlib (G : SimpleGraph V) : TreeGraph G ↔ G.IsTree := by
  rw [isTree_iff_connected_and_card, connected_iff_cuts]
  rfl

private def Bases (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  ∃ B : SimpleGraph V, B ≤ G ∧ B.IsTree ∧ B.edgeSet = S

/-- Extend the forest obtained by deleting the departing edge inside its union
with the second tree. The extension adds exactly one edge by cardinality. -/
private theorem exchange (G : SimpleGraph V) : Matroid.ExchangeProperty (Bases G) := by
  classical
  rintro _ _ ⟨A, hAG, hA, rfl⟩ ⟨B, hBG, hB, rfl⟩ e ⟨hea, heb⟩
  let F := A.deleteEdges {e}
  have hf : F.edgeSet = A.edgeSet \ {e} := by simp [F]
  have fa : F ≤ A := by simp [F]
  have hc : (F ⊔ B).Connected := hB.connected.mono le_sup_right
  obtain ⟨D, hFD, hDU, hD⟩ := hc.exists_isTree_le_of_le_of_isAcyclic
    le_sup_left (hA.isAcyclic.anti fa)
  have sizeA := (isTree_iff_connected_and_card.mp hA).2
  have sizeD := (isTree_iff_connected_and_card.mp hD).2
  have hd := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hFD)
  have hfcount := Set.ncard_sdiff_singleton_add_one hea
  have h1 : (D.edgeSet \ F.edgeSet).ncard = 1 := by
    rw [hf] at hd ⊢
    change A.edgeSet.ncard + 1 = _ at sizeA
    change D.edgeSet.ncard + 1 = _ at sizeD
    omega
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp h1
  have mem : b ∈ D.edgeSet \ F.edgeSet := by rw [hb]; exact Set.mem_singleton _
  have bB : b ∈ B.edgeSet := ((edgeSet_sup F B) ▸ edgeSet_mono hDU mem.1).resolve_left mem.2
  have bA : b ∉ A.edgeSet := by
    intro h
    exact mem.2 (hf ▸ ⟨h, fun he => heb ((Set.mem_singleton_iff.mp he) ▸ bB)⟩)
  refine ⟨b, ⟨bB, bA⟩, D, hDU.trans (sup_le (fa.trans hAG) hBG), hD, ?_⟩
  rw [← hf]
  have inc := edgeSet_mono hFD
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ F.edgeSet
    · exact Set.mem_insert_of_mem _ h
    · have hx' : x ∈ D.edgeSet \ F.edgeSet := ⟨hx, h⟩
      rw [hb] at hx'
      exact Set.mem_insert_iff.mpr (Or.inl hx')
  · rintro (rfl | hx)
    · exact mem.1
    · exact inc hx

/-- The representation premise in the tree-packing reduction is unconditional
for nonempty finite connected simple graphs. -/
theorem graphic_model (G : SimpleGraph V) (hc : CutConnected G) :
    ∃ M : Matroid (Sym2 V), Represents M G := by
  classical
  obtain ⟨B, hBG, hB⟩ := ((connected_iff_cuts G).mpr hc).exists_isTree_le
  let M := Matroid.ofIsBaseOfFinite (Set.toFinite G.edgeSet) (Bases G)
    ⟨B.edgeSet, B, hBG, hB, rfl⟩ (exchange G)
    (fun _ ⟨A, hA, _, he⟩ => he ▸ edgeSet_mono hA)
  refine ⟨M, rfl, fun S => ?_⟩
  change Bases G _ ↔ _
  simp only [Bases, tree_iff_mathlib]

end Wulf
#print axioms Wulf.graphic_model
