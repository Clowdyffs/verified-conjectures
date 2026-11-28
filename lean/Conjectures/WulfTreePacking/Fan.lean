import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum

namespace Wulf.Fan
open Finset

/-- The rim is a path on n+1 vertices. Each vertex has one spoke to the hub.
An inr k joins rim vertices k and k+1. -/
abbrev Edge (n : ℕ) := Sum (Fin (n+1)) (Fin n)

def spokes (n : ℕ) : Finset (Edge n) := univ.map Function.Embedding.inl
def rim (n : ℕ) : Finset (Edge n) := univ.map Function.Embedding.inr
def broom {n : ℕ} (j : Fin (n+1)) := insert (.inl j : Edge n) (rim n)

/-- A simple path from the hub begins on exactly one spoke and then follows
the unique rim segment to its destination. A connected set of n+1 edges
on these n+2 vertices is a spanning tree. -/
def Tree {n : ℕ} (B : Finset (Edge n)) : Prop :=
  B.card = n+1 ∧ ∀ i : Fin (n+1), ∃ j : Fin (n+1), .inl j ∈ B ∧
    ∀ k : Fin n, min i.val j.val ≤ k.val → k.val < max i.val j.val → .inr k ∈ B

@[simp] theorem spokes_left {n : ℕ} (i : Fin (n+1)) : (.inl i : Edge n) ∈ spokes n := by
  simp [spokes]
@[simp] theorem spokes_right {n : ℕ} (i : Fin n) : (.inr i : Edge n) ∉ spokes n := by
  simp [spokes]
@[simp] theorem broom_left {n : ℕ} (i j : Fin (n+1)) :
    (.inl i : Edge n) ∈ broom j ↔ i = j := by simp [broom, rim]
@[simp] theorem broom_right {n : ℕ} (i : Fin n) (j : Fin (n+1)) :
    (.inr i : Edge n) ∈ broom j := by simp [broom, rim]

theorem tree_spokes (n : ℕ) : Tree (spokes n) := by
  refine ⟨by simp [spokes], fun i => ⟨i, by simp, ?_⟩⟩
  simp

theorem tree_broom {n : ℕ} (j : Fin (n+1)) : Tree (broom j) := by
  refine ⟨?_, fun _ => ⟨j, by simp, fun k _ _ => broom_right k j⟩⟩
  simp [broom, rim]

/-- n+1 broom trees and n copies of the star. -/
def packed {n : ℕ} : Edge n → Finset (Edge n)
  | .inl i => broom i
  | .inr _ => spokes n

theorem packed_tree {n : ℕ} (a : Edge n) : Tree (packed a) := by
  cases a with
  | inl i => exact tree_broom i
  | inr _ => exact tree_spokes n

theorem packed_count {n : ℕ} (e : Edge n) :
    (univ.filter fun a : Edge n => e ∈ packed a).card = n+1 := by
  classical
  rw [card_filter, Fintype.sum_sum_type]
  cases e <;> simp [packed, Nat.add_comm]

theorem fan_size (n : ℕ) : Fintype.card (Edge n) = 2*n+1 := by
  simp [Edge]; omega

/-- As soon as two connected slots differ by at least the edge lifetime,
their trees are disjoint and have more edges than the entire fan. -/
theorem connected_slots_close {n s t : ℕ} (start : Edge n → ℕ)
    (S T : Finset (Edge n)) (hs : Tree S) (ht : Tree T)
    (uses : ∀ e ∈ S, start e ≤ s ∧ s < start e + (n+1))
    (uset : ∀ e ∈ T, start e ≤ t ∧ t < start e + (n+1)) :
    t < s + (n+1) := by
  by_contra! h
  have hd : Disjoint S T := Finset.disjoint_left.mpr (by
    intro e he hf
    obtain ⟨_, _⟩ := uses e he
    obtain ⟨_, _⟩ := uset e hf
    omega)
  have hcard := Finset.card_le_univ (S ∪ T)
  rw [card_union_of_disjoint hd, hs.1, ht.1, fan_size] at hcard
  omega

theorem duration_upper {n : ℕ} (start : Edge n → ℕ) (slots : Finset ℕ)
    (h : ∀ t ∈ slots, ∃ B : Finset (Edge n), Tree B ∧
      ∀ e ∈ B, start e ≤ t ∧ t < start e + (n+1)) : slots.card ≤ n+1 := by
  rcases slots.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨S, hS, hs⟩ := h _ (slots.min'_mem hne)
  have hsub : slots ⊆ Finset.Ico (slots.min' hne) (slots.min' hne + (n+1)) := by
    intro t ht
    obtain ⟨T, hT, hacts⟩ := h t ht
    exact Finset.mem_Ico.mpr ⟨slots.min'_le _ ht, connected_slots_close start S T hS hT hs hacts⟩
  simpa using Finset.card_le_card hsub

theorem duration_attained (n : ℕ) :
    ∃ start : Edge n → ℕ, ∀ t < n+1, ∃ B : Finset (Edge n), Tree B ∧
      ∀ e ∈ B, start e ≤ t ∧ t < start e + (n+1) := by
  exact ⟨fun _ => 0, fun _ ht => ⟨spokes n, tree_spokes n, fun _ _ => ⟨Nat.zero_le _, by simpa using ht⟩⟩⟩

theorem preemptive_upper {n T : ℕ} (B : Fin T → Finset (Edge n))
    (trees : ∀ i, Tree (B i))
    (capacity : ∀ e, (univ.filter fun i : Fin T => e ∈ B i).card ≤ n+1) :
    T ≤ 2*n+1 := by
  classical
  have h : T * (n+1) ≤ (2*n+1) * (n+1) := calc
    T * (n+1) = ∑ i : Fin T, (B i).card := by simp [fun i => (trees i).1]
    _ = ∑ e : Edge n, (univ.filter fun i : Fin T => e ∈ B i).card := by
      simp only [card_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ _e : Edge n, (n+1) := sum_le_sum fun e _ => capacity e
    _ = _ := by simp; ring
  exact Nat.le_of_mul_le_mul_right h (by omega)

end Wulf.Fan
#print axioms Wulf.Fan.packed_count
#print axioms Wulf.Fan.preemptive_upper
#print axioms Wulf.Fan.duration_upper
#print axioms Wulf.Fan.duration_attained
