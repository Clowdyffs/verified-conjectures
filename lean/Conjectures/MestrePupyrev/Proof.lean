import Conjectures.MestrePupyrev.Statement

namespace MestrePupyrev

def witness : List Nat :=
  [18,11,19,4,10,26,20,1,5,8,13,25,29,16,22,2,0,6,3,9,7,12,14,24,27,28,30,17,15,21,23]

theorem small_check : Layout 2 [1,0,2] ∧ cost [1,0,2] = bound 2 ∧ bound 2 = 2 := by
  unfold Layout
  decide

theorem witness_layout : Layout 5 witness := by
  unfold Layout
  decide

theorem witness_cost : cost witness = 45 := by decide
theorem five_bound : bound 5 = 46 := by decide

theorem conjecture_false : ¬ Conjecture := by
  intro h
  have lower := (h 5 (by decide)).2 witness witness_layout
  rw [witness_cost, five_bound] at lower
  exact (by decide : ¬ (46 ≤ 45)) lower

end MestrePupyrev
