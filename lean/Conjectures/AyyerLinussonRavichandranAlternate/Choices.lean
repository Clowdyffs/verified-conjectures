import Conjectures.AyyerLinussonRavichandranAlternate.Base

namespace ArborealBunkbed.Choices
open SimpleGraph

variable {V K J : Type} [DecidableEq K] [DecidableEq J]

/-- One fixed choice of a list of edges, allowing labelled parallel edges. -/
def merge : List (V × V) → (V → K) → Option (V → K)
  | [], l => some l
  | (a,b)::es, l =>
    if l a = l b then none else merge es (joinLabel (l a) (l b) ∘ l)

def overlay : List (V × V) → SimpleGraph V → SimpleGraph V
  | [], G => G
  | (a,b)::es, G => overlay es (G ⊔ edge a b)

theorem overlay_mono (es : List (V × V)) (G : SimpleGraph V) : G ≤ overlay es G := by
  induction es generalizing G with
  | nil => exact le_rfl
  | cons e es ih => exact le_trans le_sup_left (ih _)

theorem merge_correct (es : List (V × V)) (G : SimpleGraph V) (l : V → K)
    (hn : (es.map pairKey).Nodup)
    (he : ∀ e ∈ es, e.1 ≠ e.2 ∧ ¬ G.Adj e.1 e.2)
    (hg : G.IsAcyclic) (hl : ∀ x y, G.Reachable x y ↔ l x = l y) :
    match merge es l with
    | none => ¬ (overlay es G).IsAcyclic
    | some l' => (overlay es G).IsAcyclic ∧
      ∀ x y, (overlay es G).Reachable x y ↔ l' x = l' y := by
  induction es generalizing G l with
  | nil => exact ⟨hg,hl⟩
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    have hab := he (a,b) (List.mem_cons_self ..)
    simp only [merge, overlay]
    by_cases h : l a = l b
    · simp only [h, ite_true]
      intro hcy
      have hbad := (isAcyclic_sup_fromEdgeSet_iff.mp (hcy.anti (overlay_mono es _))).2 ((hl a b).mpr h)
      exact hbad.elim hab.1 hab.2
    · simp only [h, ite_false]
      apply ih _ _ hn.2
      · intro e hm
        have hh := he e (.tail _ hm)
        refine ⟨hh.1, fun hadj ↦ ?_⟩
        rcases hadj with old | added
        · exact hh.2 old
        · exact hn.1 (List.mem_map.mpr ⟨e, hm, ((adj_edge ..).mp added).1.symm⟩)
      · exact hg.sup_edge_of_not_reachable (fun hr ↦ h ((hl a b).mp hr))
      · exact labels_after_join hl hab.1

theorem merge_append (xs ys : List (V × V)) (l : V → K) :
    merge (xs ++ ys) l = (merge xs l).bind (merge ys) := by
  induction xs generalizing l with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨a,b⟩
    simp only [List.cons_append, merge]
    split <;> simp_all

/-- Renaming all labels by an injection preserves every subsequent merger. -/
theorem merge_rename (f : K ↪ J) (es : List (V × V)) (l : V → K) :
    merge es (f ∘ l) = (merge es l).map (f ∘ ·) := by
  induction es generalizing l with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [merge, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]
    split
    · rfl
    · rw [← ih]
      congr 1
      funext x
      simp [joinLabel, apply_ite f]

end ArborealBunkbed.Choices
