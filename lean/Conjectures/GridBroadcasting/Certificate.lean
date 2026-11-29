module
public import Conjectures.GridBroadcasting.VertexData
@[expose] public section
namespace GridBroadcasting.Local

def vertex (r : Rule) (b : Band) (dr : Bool) (s : ℕ) : P :=
  (vertexData r b dr)[s]?.getD []

/-- Extra strictly positive drift in the interior: z² in the low band, 1 in the high band. -/
def bonus (b : Band) (s : ℕ) : P :=
  if s/27 = 2 then (match b with | .low => [0,0,1] | .high => [1]) else []

def checkedDrift (r : Rule) (b : Band) (s : ℕ) : P := minus (drift r b s) (bonus b s)

def checkEdge (r : Rule) (b : Band) (s : ℕ) : Bool :=
  [true,false].all fun dr =>
    let edge := if dr then checkedDrift r b s else lower r b s
    nonneg (minus (plus edge (vertex r b dr (s/3))) (vertex r b dr (s%27)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkTables (r : Rule) (b : Band) :
    (List.range 81).all (checkEdge r b) = true := by
  cases r <;> cases b <;> decide +kernel

/-- At every nonnegative real parameter the local drift and domination
    polynomials dominate vertex differences on every de Bruijn edge. -/
theorem edge_bound (r : Rule) (b : Band) {s : ℕ} (hs : s < 81) (dr : Bool)
    {z : ℝ} (hz : 0 ≤ z) :
    val z (vertex r b dr (s%27)) - val z (vertex r b dr (s/3)) ≤
      val z (if dr then checkedDrift r b s else lower r b s) := by
  have h := List.all_eq_true.mp (checkTables r b) s (List.mem_range.mpr hs)
  change [true,false].all _ = true at h
  have hmem : dr ∈ [true,false] := by cases dr <;> simp
  have h' := List.all_eq_true.mp h dr hmem
  have hn := val_nonneg z hz _ h'
  simp only [val_minus,val_plus] at hn
  linarith

end GridBroadcasting.Local
