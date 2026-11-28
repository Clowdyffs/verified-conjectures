import Conjectures.PupyrevThreshold.Data

namespace PupyrevThreshold

/-- The source lists trees as (2,0)-total-threshold-colorable. Its smallest nontrivial case. -/
theorem singleEdge : Total ([(0,1)] : Edges 2) := by
  refine ⟨2, 0, by decide, ?_⟩
  intro m hm
  change m < 2 at hm
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact ⟨id, by decide⟩
  · exact ⟨fun _ => 0, by decide⟩

theorem total_graph : Total graph := by
  exact ⟨512, 32, by decide, fun m h => cover16384from0 m (Nat.zero_le m) h⟩

theorem conjecture_false : ¬ Conjecture := by
  intro conjecture
  have hs : Simple graph := by
    constructor
    · decide
    · intro e he
      simp only [graph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> decide
  exact (by decide : ¬ (graph.length ≤ 2*8-3)) (conjecture 8 (by decide) graph hs total_graph)

end PupyrevThreshold
