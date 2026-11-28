import Conjectures.DinhRepair.Extrema
import Conjectures.DinhRepair.Lower
import Conjectures.DinhRepair.SixLower
import Conjectures.DinhRepair.CutSet
import Conjectures.DinhRepair.Upper

namespace DinhRepair

/-- The worst-erasure optima at the six-node, four-parity row of Table IV. -/
theorem six_optima : B (subfield 6) 2 = 11 ∧ B (isal 6) 2 = 10 := by
  constructor
  · exact Nat.le_antisymm (B_upper subfield_upper_six)
      (B_lower (a := 78) (by decide) (by decide) six_subfield_lower)
  · exact Nat.le_antisymm (B_upper isal_upper_six)
      (B_lower (a := 0) (by decide) (by decide) isal_six_lower)

/-- The two complete lists give a second strict reversal. -/
theorem sixteen_optima : B (subfield 16) 2 = 10 ∧ B (isal 16) 2 = 9 := by
  constructor
  · exact Nat.le_antisymm (B_upper subfield_upper)
      (B_lower (a := 0) (by decide) (by decide) subfield_lower)
  · exact Nat.le_antisymm (B_upper isal_upper)
      (B_lower (a := 0) (by decide) (by decide) isal_sixteen_lower)

theorem conjecture_false : ¬ Conjecture := by
  intro h
  have bound := h 6 2 (by decide) (by decide) (by decide)
  rw [six_optima.1, six_optima.2] at bound
  exact (by decide : ¬ 11 ≤ 10) bound

end DinhRepair
