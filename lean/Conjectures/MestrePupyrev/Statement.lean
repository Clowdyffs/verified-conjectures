import Std

namespace MestrePupyrev

/-- A complete binary tree with k levels (root at level one). -/
def size (k : Nat) : Nat := 2 ^ k - 1

/-- The ith entry is the position of heap vertex i. -/
def Layout (k : Nat) (p : List Nat) : Prop := p.Perm (List.range (size k))

/-- Absolute distance, then one plus its base-two logarithm rounded down. -/
def edgeCost (a b : Nat) : Nat := 1 + ((a - b) + (b - a)).log2

/-- Every child i = j+1 has parent j/2. For a layout both lookups are in bounds. -/
def cost (p : List Nat) : Nat :=
  ((List.range (p.length - 1)).map fun j =>
    edgeCost (p.getD (j + 1) 0) (p.getD (j / 2) 0)).sum

/-- Lemma 6, ISAAC 2022: ceiling of 5n/3, minus k+1. -/
def bound (k : Nat) : Nat := (5 * size k + 2) / 3 - k - 1

/-- "We conjecture that the bound given by Lemma 6 is optimal for complete binary trees".
The proposed minimum is attained, and it is a lower bound on every layout's cost. -/
def Conjecture : Prop :=
  ∀ k, 0 < k →
    (∃ p, Layout k p ∧ cost p = bound k) ∧
    (∀ p, Layout k p → bound k ≤ cost p)

end MestrePupyrev
