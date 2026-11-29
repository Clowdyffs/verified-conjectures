import Conjectures.AyyerLinussonRavichandranAlternate.Choices

namespace ArborealBunkbed.AltStatement
open Choices SimpleGraph Classical

variable {V : Type}

/-- The two possible horizontal copies of a base edge in §2.3 of ALR v1. -/
def layers (e : V × V) : ((V × Bool) × (V × Bool)) × ((V × Bool) × (V × Bool)) :=
  ((((e.1,false),(e.2,false))), ((e.1,true),(e.2,true)))

def choices {E : Type} : List (E × E) → List (List E)
  | [] => [[]]
  | (lo,hi)::ps =>
    (choices ps).map (lo :: ·) ++ (choices ps).map (hi :: ·)

def posts (ts : List V) := ts.map fun v ↦ ((v,false),(v,true))

/-- Each complete colouring is counted once. Post edges are joined in advance.
ALR, §2.3, admit only colourings without a cycle using the allowed switches. -/
noncomputable def connected (es : List (V × V)) (ts : List V) (u v : V) (side : Bool) : Nat := by
  classical
  exact ((choices (es.map layers)).map fun selected ↦
    let H := overlay (posts ts ++ selected) ⊥
    if H.IsAcyclic ∧ H.Reachable (u,false) (v,side) then 1 else 0).sum

/-- ALR, Conjecture 2.7, equation (8): “Let G be a graph, T ⊂ V be a set of posts
and u, v be vertices. Then” νᶠ(u ↔RR v) ≥ νᶠ(u ↔RB v). Dividing the two counts
by their common positive normalizer gives the probability form. A zero
normalizer gives two zero counts. Endpoints in the witness have no posts. -/
def Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (es : List (V × V)) (ts : List V),
    (es.map pairKey).Nodup → (es.map pairKey).toFinset = G.edgeFinset →
    ts.Nodup → ∀ u v : V, connected es ts u v true ≤ connected es ts u v false

end ArborealBunkbed.AltStatement
