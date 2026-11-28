import Conjectures.DinhRepair.RowSums

namespace DinhRepair

/-- The fixed left multiplier acts additively on bytes. -/
private theorem aux_add (n : Nat) (x a b : Byte) :
    mulAux n x (a ^^^ b) = mulAux n x a ^^^ mulAux n x b := by
  induction n generalizing x a b with
  | zero => simp [mulAux]
  | succ n ih =>
    simp only [mulAux, BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib, ih]
    cases h₁ : a.getLsbD 0 <;> cases h₂ : b.getLsbD 0 <;>
      simp only [Bool.xor_false, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] <;> try ac_rfl
    all_goals grind [BitVec.xor_self, BitVec.xor_zero, BitVec.xor_assoc, BitVec.xor_comm]

private theorem field_add (x a b : Byte) : mul x (a ^^^ b) = mul x a ^^^ mul x b :=
  aux_add 8 x a b

/-- Subtract the target from the second coordinate and choose inverse offset
69 as the affine origin in the first. This change fixes the horizontal axis. -/
private def shear (v : Row 2) : Pair :=
  let w := v 1 ^^^ mul 78 (v 0)
  (v 0 ^^^ mul 69 w, w)

private theorem shear_add (v w : Row 2) :
    shear (rowAdd v w) = pairAdd (shear v) (shear w) := by
  apply Prod.ext <;> simp only [shear, rowAdd, pairAdd, field_add] <;> ac_rfl

private theorem shear_mem {rs : List (Row 2)} {v : Row 2}
    (h : Span (fun _ => 0) rowAdd rs v) : shear v ∈ sums (rs.map shear) := by
  induction h with
  | nil => decide +kernel
  | skip _ ih => exact sums_mem_cons.mpr (.inl ih)
  | take _ ih => exact sums_mem_cons.mpr (.inr ⟨_, ih, (shear_add ..).symm⟩)

private theorem shear_target (c : Byte) : shear (row 2 78 c) = (c,0) := by
  change (c ^^^ mul 69 (mul 78 c ^^^ mul 78 c), mul 78 c ^^^ mul 78 c) = _
  rw [BitVec.xor_self]
  change (c ^^^ 0#8, 0#8) = (c,0)
  rw [BitVec.xor_zero]
  rfl

private def combination (a b c : Byte) : Byte := mul 214 a ^^^ mul 146 b ^^^ mul 215 c

/-- Inverses of the five nonzero offsets are 69,147,215,146,214.
After subtracting 69, the differences are 0,214,146,215 and 214 xor 146 xor 215. -/
private theorem helper_table : ∀ x ∈ subfield 6, x ≠ 78 → ∀ u : Byte,
    let r := shear (row 2 x u)
    r.1 = combination 0 0 0 ∨ r.1 = combination r.2 0 0 ∨
    r.1 = combination 0 r.2 0 ∨ r.1 = combination 0 0 r.2 ∨
    r.1 = combination r.2 r.2 r.2 := by
  decide +kernel

private theorem add_associative (r s t : Pair) :
    pairAdd (pairAdd r s) t = pairAdd r (pairAdd s t) := by
  ext <;> simp only [pairAdd] <;> ac_rfl

private theorem sums_add_aux {xs rs : List Pair} {r v : Pair}
    (subset : ∀ x ∈ xs, x ∈ rs) (hr : r ∈ sums xs) (hv : v ∈ sums rs) :
    pairAdd r v ∈ sums rs := by
  induction xs generalizing r with
  | nil =>
    have h : r = (0,0) := Finset.mem_singleton.mp hr
    simpa [h, pairAdd] using hv
  | cons x xs ih =>
    have sub : ∀ y ∈ xs, y ∈ rs := fun y hy => subset y (List.mem_cons_of_mem _ hy)
    rcases sums_mem_cons.mp hr with ht | ⟨s, hs, rfl⟩
    · exact ih sub ht
    · rw [add_associative]
      exact toggle (subset x (by simp)) (ih sub hs)

private theorem sums_add {rs : List Pair} {r v : Pair} (hr : r ∈ sums rs)
    (hv : v ∈ sums rs) : pairAdd r v ∈ sums rs :=
  sums_add_aux (fun _ h => h) hr hv

private def secondCoords (rs : List Pair) : Finset Byte := (sums rs).image Prod.snd

private theorem second_add {rs : List Pair} {a b : Byte}
    (ha : a ∈ secondCoords rs) (hb : b ∈ secondCoords rs) :
    a ^^^ b ∈ secondCoords rs := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_image.mpr ⟨pairAdd r t, sums_add hr ht, rfl⟩

private theorem card_second {rs : List Pair} (len : rs.length ≤ 10)
    (full : ∀ c : Byte, (c,0) ∈ sums rs) : (secondCoords rs).card ≤ 4 := by
  have layers : allBytes ×ˢ secondCoords rs ⊆ sums rs := by
    rintro ⟨c,b⟩ h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp h).2
    have hv := sums_add hs (full (s.1 ^^^ c))
    simpa [pairAdd, ← BitVec.xor_assoc] using hv
  have lo := Finset.card_le_card layers
  rw [Finset.card_product, byte_card] at lo
  have hi := (sums_card rs).trans (Nat.pow_le_pow_right (by decide : 0 < 2) len)
  omega

private theorem comb_add (a b c d e f : Byte) :
    combination a b c ^^^ combination d e f =
    combination (a ^^^ d) (b ^^^ e) (c ^^^ f) := by
  simp only [combination, field_add]
  ac_rfl

private def fits (W : Finset Byte) (v : Byte) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, combination a b c = v

private theorem propagated {rs xs : List Pair} {v : Pair}
    (hz : (0 : Byte) ∈ secondCoords rs)
    (hx : ∀ x ∈ xs, fits (secondCoords rs) x.1)
    (hv : v ∈ sums xs) : fits (secondCoords rs) v.1 := by
  induction xs generalizing v with
  | nil =>
    have h : v = (0,0) := Finset.mem_singleton.mp hv
    exact ⟨0,hz,0,hz,0,hz,by rw [h]; rfl⟩
  | cons x xs ih =>
    have sub : ∀ y ∈ xs, fits (secondCoords rs) y.1 := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    rcases sums_mem_cons.mp hv with ht | ⟨s,hs,rfl⟩
    · exact ih sub ht
    · obtain ⟨a,ha,b,hb,c,hc,eq1⟩ := hx x (by simp)
      obtain ⟨d,hd,e,he,f,hf,eq2⟩ := ih sub hs
      exact ⟨_,second_add ha hd,_,second_add hb he,_,second_add hc hf,
        by rw [← comb_add, eq1, eq2]; rfl⟩

/-- No plan of ten or fewer binary queries can repair the fourth subfield node
of the [6,2] code. -/
theorem six_subfield_lower (p : List (Byte × Byte)) (hp : Valid (subfield 6) 2 78 p) :
    11 ≤ p.length := by
  by_contra! hn
  let rs := p.map (fun xu => shear (row 2 xu.1 xu.2))
  have full (c : Byte) : (c,0) ∈ sums rs := by
    have hh := shear_mem (hp.2 c)
    rw [shear_target, List.map_map] at hh
    exact hh
  have len : rs.length ≤ 10 := by simpa [rs] using (show p.length ≤ 10 by omega)
  let W := secondCoords rs
  have hW : W.card ≤ 4 := card_second len full
  have hz : (0 : Byte) ∈ W := Finset.mem_image.mpr ⟨(0,0),full 0,rfl⟩
  have rows (r : Pair) (hr : r ∈ rs) : fits W r.1 := by
    have hsum := toggle hr (full 0)
    have mem : r.2 ∈ W := Finset.mem_image.mpr ⟨pairAdd r (0,0),hsum, by simp [pairAdd]⟩
    obtain ⟨⟨x,u⟩,hm,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hx,hn⟩ := hp.1 _ hm
    rcases helper_table x hx hn u with h | h | h | h | h
    · exact ⟨0,hz,0,hz,0,hz,h.symm⟩
    · exact ⟨_,mem,0,hz,0,hz,h.symm⟩
    · exact ⟨0,hz,_,mem,0,hz,h.symm⟩
    · exact ⟨0,hz,0,hz,_,mem,h.symm⟩
    · exact ⟨_,mem,_,mem,_,mem,h.symm⟩
  let grid := W ×ˢ (W ×ˢ W)
  let values := grid.image (fun t => combination t.1 t.2.1 t.2.2)
  have cover : allBytes ⊆ values := by
    intro c _
    obtain ⟨a,ha,b,hb,d,hd,eq⟩ := propagated hz rows (full c)
    exact Finset.mem_image.mpr ⟨(a,b,d),Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨hb,hd⟩⟩,eq⟩
  have lo := Finset.card_le_card cover
  rw [byte_card] at lo
  have hi : values.card ≤ grid.card := Finset.card_image_le
  have gridBound : grid.card ≤ 4 * (4 * 4) := by
    simpa [grid] using Nat.mul_le_mul hW (Nat.mul_le_mul hW hW)
  omega

end DinhRepair
