import Conjectures.DinhRepair.Statement

namespace DinhRepair

theorem cost_le {A : List Byte} {k : Nat} {a : Byte} {p : List (Byte × Byte)}
    (h : Valid A k a p) : cost A k a ≤ p.length := by
  classical
  have ex : ∃ b, ∃ q, Valid A k a q ∧ q.length = b := ⟨_, p, h, rfl⟩
  simp only [cost, dif_pos ex]
  exact Nat.find_min' ex ⟨p, h, rfl⟩

theorem lower_cost {A : List Byte} {k m : Nat} {a : Byte}
    (fallback : m ≤ 8 * A.length) (h : ∀ p, Valid A k a p → m ≤ p.length) :
    m ≤ cost A k a := by
  classical
  unfold cost
  split
  next ex =>
    obtain ⟨p, hp, eqn⟩ := Nat.find_spec ex
    exact eqn ▸ h p hp
  next => exact fallback

theorem B_upper {A : List Byte} {k b : Nat}
    (h : ∀ a ∈ A, ∃ p, Valid A k a p ∧ p.length ≤ b) : B A k ≤ b := by
  apply Finset.sup_le
  intro a ha
  obtain ⟨p, hp, hb⟩ := h a (List.mem_toFinset.mp ha)
  exact (cost_le hp).trans hb

theorem B_lower {A : List Byte} {k b : Nat} {a : Byte} (ha : a ∈ A)
    (hf : b ≤ 8 * A.length) (h : ∀ p, Valid A k a p → b ≤ p.length) : b ≤ B A k :=
  (lower_cost hf h).trans (Finset.le_sup (f := cost A k) (List.mem_toFinset.mpr ha))

end DinhRepair
