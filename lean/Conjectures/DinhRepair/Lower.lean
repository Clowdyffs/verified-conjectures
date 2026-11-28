import Conjectures.DinhRepair.FieldFacts
import Conjectures.DinhRepair.RowSums

namespace DinhRepair

set_option maxRecDepth 8192 in
private theorem two_layers {rs : List Pair} (len : rs.length ≤ 9)
    (full : ∀ c : Byte, (c, 0) ∈ sums rs) :
    ∃ t : Byte, ∀ r ∈ rs, r.2 = 0 ∨ r.2 = t := by
  classical
  by_cases hn : ∃ s ∈ rs, s.2 ≠ 0
  · obtain ⟨s, hs, hsn⟩ := hn
    refine ⟨s.2, fun r hr => ?_⟩
    by_contra! h
    let layers : Finset Byte := {r.2, s.2, 0}
    have hcard : layers.card = 3 := by
      change (insert r.2 (insert s.2 ({0} : Finset Byte))).card = 3
      rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro h.2 h.1),
          Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hsn)]
      rfl
    have hsub : allBytes ×ˢ layers ⊆ sums rs := by
      rintro ⟨c,b⟩ hcb
      have hb : b ∈ layers := ((Finset.mem_product (s := allBytes) (t := layers) (p := (c,b))).mp hcb).2
      simp only [layers, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact layer full hr c
      · exact layer full hs c
      · exact full c
    have lo := Finset.card_le_card hsub
    rw [Finset.card_product, byte_card, hcard] at lo
    have hi := (sums_card rs).trans (Nat.pow_le_pow_right (by decide : 0 < 2) len)
    omega
  · exact ⟨0, fun r hr => Or.inl (by by_contra h; exact hn ⟨r, hr, h⟩)⟩

private theorem invariant {P : Byte → Prop} (z : P 0)
    (closed : ∀ a b : Byte, P a → P b → P (a ^^^ b))
    {rs : List Pair} (rows : ∀ r ∈ rs, P r.1) {v : Pair} (hv : v ∈ sums rs) : P v.1 := by
  induction rs generalizing v with
  | nil => simpa [sums] using (Finset.mem_singleton.mp hv ▸ z : P v.1)
  | cons r rs ih =>
    have tail : ∀ u ∈ rs, P u.1 := fun u h => rows _ (List.mem_cons_of_mem _ h)
    rcases sums_mem_cons.mp hv with hv | ⟨s, hs, rfl⟩
    · exact ih tail hv
    · exact closed _ _ (rows r (by simp)) (ih tail hs)

/-- At the zero erasure in the full subfield list, any binary-linear scheme costs
at least ten bits. No condition is imposed on how helper weights are chosen. -/
theorem subfield_lower (p : List (Byte × Byte)) (h : Valid (subfield 16) 2 0 p) :
    10 ≤ p.length := by
  by_contra! hn
  let rs := p.map fun xu => (xu.2, mul xu.1 xu.2)
  have full (c : Byte) : (c,0) ∈ sums rs := by
    have hh := project_mem (h.2 c)
    change (c, mul 0 c) ∈ sums _ at hh
    rw [mul_zero_left, List.map_map] at hh
    exact hh
  have len : rs.length ≤ 9 := by simpa [rs] using (show p.length ≤ 9 by omega)
  obtain ⟨t, ht⟩ := two_layers len full
  obtain ⟨P, hz, hclosed, ⟨w, hw⟩, hallowed⟩ := fieldObstruction t
  apply hw
  apply invariant hz hclosed _ (full w)
  intro r hr
  obtain ⟨xu, hxu, heq⟩ := List.mem_map.mp hr
  obtain ⟨hx, hx0⟩ := h.1 xu hxu
  have hcoord := ht r hr
  subst r
  exact hallowed _ _ hx hx0 hcoord

end DinhRepair
