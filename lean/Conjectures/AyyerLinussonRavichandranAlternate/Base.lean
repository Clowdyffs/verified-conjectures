import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace ArborealBunkbed
open SimpleGraph Classical
variable {V K : Type} [DecidableEq K]

def joinLabel (a b : K) (z : K) : K := if z = b then a else z

omit [DecidableEq K] in
theorem constant_on_reachable {G : SimpleGraph V} {f : V → K}
    (h : ∀ {x y}, G.Adj x y → f x = f y) {x y} (p : G.Reachable x y) :
    f x = f y := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

theorem labels_after_join {G : SimpleGraph V} {l : V → K}
    (h : ∀ x y, G.Reachable x y ↔ l x = l y) {a b : V} (hne : a ≠ b) (x y : V) :
    (G ⊔ edge a b).Reachable x y ↔
      joinLabel (l a) (l b) (l x) = joinLabel (l a) (l b) (l y) := by
  let H := G ⊔ edge a b
  have hab : H.Reachable a b :=
    ((show (edge a b).Adj a b from (edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩).reachable).mono le_sup_right
  have old {i j : V} (e : l i = l j) : H.Reachable i j := ((h i j).mpr e).mono le_sup_left
  constructor
  · apply constant_on_reachable
    intro i j hij
    rcases hij with hij | hij
    · rw [(h i j).mp hij.reachable]
    · rcases (edge_adj ..).mp hij with ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩ <;> simp [joinLabel]
  · simp only [joinLabel]
    split_ifs with hx hy hy
    · intro _; exact old (hx.trans hy.symm)
    · intro e
      exact ((old hx).trans hab.symm).trans (old e)
    · intro e
      exact ((old e).trans hab).trans (old hy.symm)
    · exact old

def pairKey (e : V × V) : Sym2 V := s(e.1, e.2)

end ArborealBunkbed
