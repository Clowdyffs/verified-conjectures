import Conjectures.WulfTreePacking.Fan

namespace Wulf.Fan
open Finset
def short (n : ℕ) : Edge n := .inl 0
def weight {n : ℕ} (e : Edge n) : ℕ := if e = short n then n else n+1

/-- Drop the broom bearing the shortened spoke. -/
theorem even_packing (n : ℕ) :
    ∃ jobs : Finset (Edge n), jobs.card = 2*n ∧ (∀ j ∈ jobs, Tree (packed j)) ∧
      ∀ e, (jobs.filter fun j => e ∈ packed j).card ≤ weight e := by
  classical
  refine ⟨univ.erase (short n), ?_, fun j _ => packed_tree j, ?_⟩
  · rw [card_erase_of_mem (mem_univ _), card_univ, fan_size]; omega
  intro e
  by_cases he : e = short n
  · subst e
    have hmem : short n ∈ univ.filter (fun j : Edge n => short n ∈ packed j) := by
      exact mem_filter.mpr ⟨mem_univ _, (broom_left 0 0).mpr rfl⟩
    rw [Finset.filter_erase, card_erase_of_mem hmem, packed_count]
    simp [weight]
  · calc
      _ ≤ (univ.filter fun j : Edge n => e ∈ packed j).card :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      _ = n+1 := packed_count e
      _ = _ := by simp [weight, he]

theorem even_preemptive_upper {n T : ℕ} (B : Fin T → Finset (Edge n))
    (trees : ∀ i, Tree (B i))
    (cap : ∀ e, (univ.filter fun i : Fin T => e ∈ B i).card ≤ weight e) : T ≤ 2*n := by
  classical
  have h : T * (n+1) < (2*n+1) * (n+1) := calc
    T * (n+1) = ∑ i : Fin T, (B i).card := by simp [fun i => (trees i).1]
    _ = ∑ e : Edge n, (univ.filter fun i : Fin T => e ∈ B i).card := by
      simp only [card_filter]; rw [sum_comm]; simp
    _ ≤ ∑ e : Edge n, weight e := sum_le_sum fun e _ => cap e
    _ < ∑ _e : Edge n, (n+1) := by
      apply sum_lt_sum (fun e _ => by simp [weight]; split <;> omega)
      exact ⟨short n, mem_univ _, by simp [weight]⟩
    _ = _ := by simp; ring
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)

theorem even_duration_upper {n : ℕ} (start : Edge n → ℕ) (slots : Finset ℕ)
    (active : ∀ t ∈ slots, ∃ B : Finset (Edge n), Tree B ∧
      ∀ e ∈ B, start e ≤ t ∧ t < start e + weight e) : slots.card ≤ n+1 := by
  apply duration_upper start slots
  intro t ht
  obtain ⟨B, hB, uses⟩ := active t ht
  refine ⟨B, hB, fun e he => ⟨(uses e he).1, ?_⟩⟩
  have hw : weight e ≤ n+1 := by unfold weight; split <;> omega
  exact lt_of_lt_of_le (uses e he).2 (Nat.add_le_add_left hw _)

theorem even_duration_attained (n : ℕ) (hn : 0 < n) :
    ∃ start : Edge n → ℕ, ∀ t < n+1, ∃ B : Finset (Edge n), Tree B ∧
      ∀ e ∈ B, start e ≤ t ∧ t < start e + weight e := by
  let j := Fin.last n
  refine ⟨fun _ => 0, fun t ht => ⟨broom j, tree_broom j, fun e he => ⟨by simp, ?_⟩⟩⟩
  have h : e ≠ short n := by
    rintro rfl
    have hj : (0 : Fin (n+1)) = Fin.last n := (broom_left 0 j).mp he
    have hv := congrArg Fin.val hj
    simp at hv
    omega
  simpa [weight, h] using ht
end Wulf.Fan
#print axioms Wulf.Fan.even_packing
#print axioms Wulf.Fan.even_preemptive_upper
#print axioms Wulf.Fan.even_duration_upper
#print axioms Wulf.Fan.even_duration_attained
