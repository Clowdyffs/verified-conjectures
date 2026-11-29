import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace ArborealBunkbed

open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- ALR, Definition 1.1, arXiv:2509.18788v1. The two sheets are indexed by Bool.
Each vertex has a vertical edge; each base edge has a horizontal copy on each sheet. -/
def bunkbed (G : SimpleGraph V) : SimpleGraph (V × Bool) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.2 = y.2 ∧ G.Adj x.1 y.1)

/-- Section 1 assigns each unrooted forest weight λ to the power of its number
of edges. The empty forest is included. The normalizer is common to both events. -/
noncomputable def connectedWeight (G : SimpleGraph V) (lam : ℝ) (x y : V × Bool) : ℝ := by
  classical
  exact ∑ F ∈ (bunkbed G).edgeFinset.powerset,
    let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Bool)))
    if H.IsAcyclic ∧ H.Reachable x y then lam ^ F.card else 0

/-- Conjecture 1.7, equation (3): “Let G be a graph and u, v be vertices of G.
Then” μᶠ(u₁ ↔ v₁) ≥ μᶠ(u₁ ↔ v₂), on G's bunkbed at the same activity. -/
def Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ),
    0 < lam → ∀ u v : V,
      connectedWeight G lam (u, false) (v, true) ≤
        connectedWeight G lam (u, false) (v, false)

/-- Specialization of equation (3) to a specified common activity. -/
def DominatesAt (lam : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u v : V),
    connectedWeight G lam (u,false) (v,true) ≤ connectedWeight G lam (u,false) (v,false)

end ArborealBunkbed
