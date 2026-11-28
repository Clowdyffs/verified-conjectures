import Conjectures.WulfTreePacking.Statement
import Conjectures.WulfTreePacking.Circular

namespace Wulf

/-- Precise interface for the cycle matroid of G, whose bases are the
edge sets of the spanning trees. The ambient type includes nonedges. -/
def Represents {V : Type*} [Fintype V] (M : Matroid (Sym2 V)) (G : SimpleGraph V) : Prop :=
  M.E = G.edgeSet ∧ ∀ S : Finset (Sym2 V),
    M.IsBase (S : Set (Sym2 V)) ↔ ∃ B : SimpleGraph V, B ≤ G ∧ TreeGraph B ∧ B.edgeSet = ↑S

theorem graph_window {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Matroid (Sym2 V))
    (rep : Represents M G) (cyclic : CircularPackingTheorem M)
    (w : Sym2 V → ℕ) {T : ℕ} (pack : Pack G w T) : Linear G w (window T) := by
  classical
  obtain ⟨B, trees, cap⟩ := pack
  let edges (i : Fin T) := (B i).edgeSet.toFinset
  have eqs (i : Fin T) : (edges i : Set (Sym2 V)) = (B i).edgeSet := by simp [edges]
  have capacity (e : Sym2 V) : (Finset.univ.filter fun i => e ∈ edges i).card ≤ w e := by
    by_cases he : e ∈ G.edgeSet
    · simpa [edges] using cap e he
    · have absent (i : Fin T) : e ∉ edges i := by
        intro h
        exact he (((SimpleGraph.edgeSet_mono (trees i).1)) (by simpa [edges] using h))
      simp [absent]
  obtain ⟨act, sched⟩ := half_of_packed_bases M cyclic T w edges
    (fun i => (rep.2 _).2 ⟨B i, (trees i).1, (trees i).2, (eqs i).symm⟩) capacity
  refine ⟨act, Finset.range (window T), by simp, ?_⟩
  intro t ht
  obtain ⟨S, hS, hsub⟩ := (M.spanning_iff_exists_isBase_subset
    (S := {e | e ∈ M.E ∧ act e ≤ t ∧ t < act e + w e}) (by intro e he; exact he.1)).1
    (sched t (Finset.mem_range.mp ht))
  obtain ⟨H, hHG, htree, heq⟩ := (rep.2 S.toFinset).1 (by simpa using hS)
  refine ⟨H, hHG, htree, fun e he => (hsub ?_).2⟩
  rw [heq] at he
  simpa using he

/-- Precisely the remaining two library interfaces, specialized to graphs. -/
theorem source_upper (model : ∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)), CutConnected G →
    ∃ M : Matroid (Sym2 (Fin n)), Represents M G ∧ CircularPackingTheorem M) :
    SharpUpper := by
  intro n hn G hG w T pack
  obtain ⟨M, hrep, hc⟩ := model hn G hG
  exact graph_window G M hrep hc w pack

end Wulf
#print axioms Wulf.graph_window
