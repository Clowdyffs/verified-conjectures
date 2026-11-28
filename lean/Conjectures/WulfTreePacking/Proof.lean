import Conjectures.WulfTreePacking.Graphic
import Conjectures.WulfTreePacking.Orbit

namespace Wulf

theorem sharp_upper : SharpUpper := by
  classical
  apply source_upper
  intro n hn G conn
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨M, rep⟩ := graphic_model G conn
  exact ⟨M, rep, spanning_of_dual_arcs M (independent_arcs_proved M✶)⟩

theorem bounded_gap : BoundedGap := by
  refine ⟨2, fun n hn G conn w T h => ⟨_, sharp_upper n hn G conn w T h, ?_⟩⟩
  split <;> omega

end Wulf
#print axioms Wulf.sharp_upper
#print axioms Wulf.bounded_gap
