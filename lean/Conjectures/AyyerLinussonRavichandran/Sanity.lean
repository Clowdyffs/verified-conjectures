import Conjectures.AyyerLinussonRavichandran.Network
import Mathlib.Tactic.Ring

namespace ArborealBunkbed.Sanity
open Network PartitionLaw Classical

def single : Base (Fin 2) Unit where
  ends _ := (0,1)
  distinct _ := by decide
  unique := fun _ _ _ ↦ Subsingleton.elim ..

def listed : Order (Fin 2) Unit where
  atoms := [.rung 0,.rung 1,.horizontal () false,.horizontal () true]
  distinct := by decide
  complete := by decide

/-- On the ordinary bunkbed of K₂ the four copies form C₄. The top-degree
coefficients coincide, as in ALR §6, and the difference is λ+λ². -/
theorem single_edge (w : ℝ) :
    connectedWeight single.graph w (0,false) (1,false) = w+3*w^2+4*w^3 ∧
    connectedWeight single.graph w (0,false) (1,true) = 2*w^2+4*w^3 := by
  constructor
  all_goals
    rw [← Network.weight single listed,run_reachable]
    norm_num [bedList,listed,single,Base.ports,scan,joinLabel,Function.comp_def]
    ring

end ArborealBunkbed.Sanity
