import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic

namespace Landmark

/-- A walk of exactly the indicated length. -/
inductive Walk {V : Type} (A : V → V → Prop) : V → V → Nat → Prop
  | nil (x) : Walk A x x 0
  | step {x y z n} : A x y → Walk A y z n → Walk A x z (n + 1)


/-- A distance is the least length of an edge walk between the two vertices. -/
def IsDistance {V : Type} (G : SimpleGraph V) (u v : V) (r : Nat) : Prop :=
  Walk G.Adj u v r ∧ ∀ s, Walk G.Adj u v s → r ≤ s

/-- Definition 1. The observer retains only the set of distances to the nonempty marker set. -/
def seen {V : Type} (G : SimpleGraph V) (M : Finset V) (v : V) : Set Nat :=
  {r | ∃ z ∈ M, IsDistance G v z r}

/-- S. Arumugam, IWOCA open problems, Problem 2 (27 January 2011).
“Given a positive integer k ≥ 3, does there exist a k-regular graph which admits a DPD-set?”
Definition 1 uses a connected graph and a nonempty marker set. -/
def ProblemTwo : Prop :=
  ∀ k : Nat, 3 ≤ k → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (M : Finset V),
    M.Nonempty ∧ (∀ u v : V, ∃ r, Walk G.Adj u v r) ∧
    (∀ u : V, ∃ B : Finset V, B.card = k ∧ ∀ v, v ∈ B ↔ G.Adj u v) ∧
    Function.Injective (seen G M)

end Landmark
