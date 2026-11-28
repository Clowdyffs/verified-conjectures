import Conjectures.WulfTreePacking.Bridge

namespace Wulf

/-- A graphic-only route needing no matroid theorem. If each weight is 0,
1 or at least the retained window, the input packing itself constructs
the schedule. Each edge too short to cover the whole window has one
possible tree index at most. -/
theorem graph_window_without_repeated_short_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℕ) (T : ℕ) (h : Pack G w T)
    (spectrum : ∀ e ∈ G.edgeSet, w e ≤ 1 ∨ window T ≤ w e) :
    Linear G w (window T) := by
  classical
  obtain ⟨B, trees, cap⟩ := h
  let uses (e : Sym2 V) := Finset.univ.filter (fun i : Fin T => e ∈ (B i).edgeSet)
  let act (e : Sym2 V) : ℕ :=
    if window T ≤ w e then 0 else if hn : (uses e).Nonempty then ((uses e).min' hn).val else 0
  refine ⟨act, Finset.range (window T), by simp, ?_⟩
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have hwin : window T ≤ T := by unfold window; split <;> omega
  let i : Fin T := ⟨t, by omega⟩
  refine ⟨B i, (trees i).1, (trees i).2, ?_⟩
  intro e he
  have heG := SimpleGraph.edgeSet_mono (trees i).1 he
  by_cases hl : window T ≤ w e
  · simpa [act, hl] using (lt_of_lt_of_le ht' hl)
  · have hw := (spectrum e heG).resolve_right hl
    have hi : i ∈ uses e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have hn : (uses e).Nonempty := ⟨i, hi⟩
    have hc : (uses e).card ≤ w e := cap e heG
    have hw_pos : 0 < w e := lt_of_lt_of_le (Finset.card_pos.mpr hn) hc
    have hu := Finset.card_le_one.mp (hc.trans hw) _ ((uses e).min'_mem hn) _ hi
    simp [act, hl, hn, hu, i, hw_pos]

/-- Unconditional initial range, for every finite graph and every choice
of nonnegative integral weights. -/
theorem graph_window_small {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℕ) (T : ℕ) (hT : T ≤ 3) (h : Pack G w T) : Linear G w (window T) :=
  graph_window_without_repeated_short_edges G w T h (fun e _ => by
    unfold window; split <;> omega)

end Wulf
#print axioms Wulf.graph_window_without_repeated_short_edges
#print axioms Wulf.graph_window_small
