import Conjectures.DinhRepair.Statement
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

namespace DinhRepair


abbrev Pair := Byte × Byte

def pairAdd (r s : Pair) : Pair := (r.1 ^^^ s.1, r.2 ^^^ s.2)

theorem pair_cancel (r s : Pair) : pairAdd r (pairAdd r s) = s := by
  ext <;> simp [pairAdd, ← BitVec.xor_assoc]

theorem pair_swap (r s v : Pair) :
    pairAdd r (pairAdd s v) = pairAdd s (pairAdd r v) := by
  ext <;> simp only [pairAdd] <;> ac_rfl

def sums : List Pair → Finset Pair
  | [] => {(0, 0)}
  | r :: rs => sums rs ∪ (sums rs).image (pairAdd r)

theorem sums_mem_cons {r v : Pair} {rs : List Pair} :
    v ∈ sums (r :: rs) ↔ v ∈ sums rs ∨ ∃ w ∈ sums rs, pairAdd r w = v := by
  simp [sums]

theorem sums_card (rs : List Pair) : (sums rs).card ≤ 2 ^ rs.length := by
  induction rs with
  | nil => simp [sums]
  | cons r rs ih =>
    calc
      (sums (r :: rs)).card ≤ (sums rs).card + ((sums rs).image (pairAdd r)).card :=
        Finset.card_union_le _ _
      _ ≤ 2 ^ rs.length + 2 ^ rs.length :=
        Nat.add_le_add ih (Finset.card_image_le.trans ih)
      _ = 2 ^ (r :: rs).length := by simp [pow_succ, Nat.mul_two]

/-- Toggling any one downloaded bit toggles its coefficient row in a subset sum. -/
theorem toggle {r v : Pair} {rs : List Pair} (hr : r ∈ rs)
    (hv : v ∈ sums rs) : pairAdd r v ∈ sums rs := by
  induction rs generalizing v with
  | nil => simp at hr
  | cons s rs ih =>
    rcases List.mem_cons.mp hr with h | h
    · subst s
      rcases sums_mem_cons.mp hv with hv | ⟨w, hw, rfl⟩
      · exact sums_mem_cons.mpr (.inr ⟨v, hv, rfl⟩)
      · rw [pair_cancel]
        exact sums_mem_cons.mpr (.inl hw)
    · rcases sums_mem_cons.mp hv with hv | ⟨w, hw, rfl⟩
      · exact sums_mem_cons.mpr (.inl (ih h hv))
      · rw [pair_swap]
        exact sums_mem_cons.mpr (.inr ⟨_, ih h hw, rfl⟩)

def allBytes : Finset Byte :=
  (Finset.univ : Finset (Fin 256)).map ⟨BitVec.ofFin, fun _ _ h => congrArg BitVec.toFin h⟩

theorem byte_card : allBytes.card = 256 := by
  simp [allBytes]

/-- Every second coordinate occupied by a row gives a whole layer of 256 vectors. -/
theorem layer {rs : List Pair} (full : ∀ c : Byte, (c, 0) ∈ sums rs)
    {r : Pair} (hr : r ∈ rs) (c : Byte) : (c, r.2) ∈ sums rs := by
  have h := toggle hr (full (r.1 ^^^ c))
  simpa [pairAdd, ← BitVec.xor_assoc] using h

def project (r : Row 2) : Pair := (r 0, r 1)

theorem project_mem {rs : List (Row 2)} {v : Row 2}
    (h : Span (fun _ => 0) rowAdd rs v) : project v ∈ sums (rs.map project) := by
  induction h with
  | nil => exact Finset.mem_singleton_self _
  | skip h ih => exact sums_mem_cons.mpr (.inl ih)
  | take h ih => exact sums_mem_cons.mpr (.inr ⟨_, ih, rfl⟩)

end DinhRepair
