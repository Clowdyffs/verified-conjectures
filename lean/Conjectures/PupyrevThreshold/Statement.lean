import Std

namespace PupyrevThreshold

/-- An edge is listed once, smaller vertex first. -/
abbrev Edges (n : Nat) := List (Fin n × Fin n)

def Simple {n} (edges : Edges n) : Prop :=
  edges.Nodup ∧ ∀ e ∈ edges, e.1 < e.2

/-- The bit of index j records whether edge j is near. The first edge has the lowest bit. -/
def pattern {n r} (t : Nat) (c : Fin n → Fin r) : Edges n → Nat
  | [] => 0
  | (u, v) :: rest =>
    let a := (c u).val
    let b := (c v).val
    (if a ≤ b + t ∧ b ≤ a + t then 1 else 0) + 2 * pattern t c rest

/-- A common finite palette and threshold, then every binary edge labeling. -/
def Total {n} (edges : Edges n) : Prop :=
  ∃ r t : Nat, 0 < r ∧ ∀ m < 2 ^ edges.length, ∃ c : Fin n → Fin r, pattern t c edges = m

/-- Pupyrev (Open Problems, Threshold Coloring, first bullet):
"We conjecture such a graph contains at most 2n-3 edges."
The nondegenerate domain n ≥ 2 avoids the vacuous order-one exception. -/
def Conjecture : Prop :=
  ∀ n ≥ 2, ∀ edges : Edges n, Simple edges → Total edges → edges.length ≤ 2*n-3

end PupyrevThreshold
