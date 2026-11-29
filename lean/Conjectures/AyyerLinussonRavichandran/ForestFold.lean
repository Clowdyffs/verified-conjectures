import Conjectures.AyyerLinussonRavichandranAlternate.Base
import Conjectures.AyyerLinussonRavichandran.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Correctness of a component-label scan for weighted forest counts. -/
namespace ArborealBunkbed
open SimpleGraph
open Classical
variable {V K : Type} [DecidableEq K]

/-- Complete an already present graph by any subset of the offered edge labels. -/
noncomputable def completion (H : SimpleGraph V) (E : Finset (Sym2 V))
    (lam : ℝ) (u v : V) : ℝ := by
  classical
  exact ∑ F ∈ E.powerset,
    let G := H ⊔ fromEdgeSet (F : Set (Sym2 V))
    if G.IsAcyclic ∧ G.Reachable u v then lam ^ F.card else 0

theorem completion_of_cycle {H : SimpleGraph V} (h : ¬ H.IsAcyclic)
    (E : Finset (Sym2 V)) (lam : ℝ) (u v : V) : completion H E lam u v = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro F _
  exact ite_eq_right (fun hg ↦ h (hg.1.anti le_sup_left))

theorem completion_insert [DecidableEq V] (H : SimpleGraph V)
    (E : Finset (Sym2 V)) (a b : V) (he : s(a,b) ∉ E)
    (lam : ℝ) (u v : V) :
    completion H (insert s(a,b) E) lam u v =
      completion H E lam u v + lam * completion (H ⊔ edge a b) E lam u v := by
  classical
  unfold completion
  rw [Finset.sum_powerset_insert he, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro F hF
  have hn : s(a,b) ∉ F := fun hf ↦ he (Finset.mem_powerset.mp hF hf)
  have hG : H ⊔ fromEdgeSet (↑(insert s(a,b) F) : Set (Sym2 V)) =
      (H ⊔ edge a b) ⊔ fromEdgeSet (↑F : Set (Sym2 V)) := by
    rw [Finset.coe_insert, ← Set.singleton_union, fromEdgeSet_union, sup_assoc, edge]
  rw [hG, Finset.card_insert_of_notMem hn, pow_succ]
  dsimp only
  split <;> simp_all [mul_comm]

/-- The kept edge is legal exactly when the current labels differ. -/
noncomputable def scan (lam : ℝ) (u v : V) :
    List (V × V) → (V → K) → ℝ
  | [], l => if l u = l v then 1 else 0
  | (a,b) :: es, l =>
    scan lam u v es l +
      if l a = l b then 0 else lam * scan lam u v es (joinLabel (l a) (l b) ∘ l)

theorem scan_eq_completion [DecidableEq V] (es : List (V × V)) (H : SimpleGraph V)
    (l : V → K) (lam : ℝ) (u v : V)
    (hn : (es.map pairKey).Nodup) (hgood : ∀ e ∈ es, e.1 ≠ e.2 ∧ ¬ H.Adj e.1 e.2)
    (hacy : H.IsAcyclic) (hl : ∀ x y, H.Reachable x y ↔ l x = l y) :
    scan lam u v es l = completion H (es.map pairKey).toFinset lam u v := by
  classical
  induction es generalizing H l with
  | nil =>
    simp [scan, completion, hacy, hl]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    have hab := hgood (a,b) (List.mem_cons_self ..)
    have htail : ∀ e ∈ es, e.1 ≠ e.2 ∧ ¬ H.Adj e.1 e.2 :=
      fun e he ↦ hgood e (.tail _ he)
    simp only [List.map_cons, List.toFinset_cons, pairKey]
    rw [completion_insert _ _ _ _ (by simpa only [List.mem_toFinset, pairKey] using hn.1), scan,
        ih H l hn.2 htail hacy hl]
    congr 1
    by_cases h : l a = l b
    · rw [ite_eq_left h, completion_of_cycle, mul_zero]
      intro hc
      have hbad := (isAcyclic_sup_fromEdgeSet_iff.mp hc).2 ((hl a b).mpr h)
      exact hbad.elim hab.1 hab.2
    · rw [ite_eq_right h]
      congr 1
      apply ih _ _ hn.2
      · intro e he
        refine ⟨(htail e he).1, fun hadj ↦ ?_⟩
        rcases hadj with h₁ | h₂
        · exact (htail e he).2 h₁
        · have hkey := ((adj_edge ..).mp h₂).1
          exact hn.1 (List.mem_map.mpr ⟨e, he, hkey.symm⟩)
      · exact hacy.sup_edge_of_not_reachable (fun hr ↦ h ((hl a b).mp hr))
      · exact labels_after_join hl hab.1

/-- An operational count of the precise powerset in the source statement. -/
theorem scan_bunkbed {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (es : List ((A × Bool) × (A × Bool))) (hn : (es.map pairKey).Nodup)
    (hdiag : ∀ e ∈ es, e.1 ≠ e.2)
    (hall : (es.map pairKey).toFinset = (bunkbed G).edgeFinset)
    (lam : ℝ) (u v : A × Bool) :
    scan lam u v es id = connectedWeight G lam u v := by
  classical
  rw [scan_eq_completion es ⊥ id lam u v hn
    (fun e he ↦ ⟨hdiag e he, by simp⟩) (by simp) (fun _ _ ↦ reachable_bot), hall]
  simp [completion, connectedWeight]

end ArborealBunkbed
