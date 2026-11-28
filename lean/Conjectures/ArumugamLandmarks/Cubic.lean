import Conjectures.ArumugamLandmarks.Statement

namespace Landmark

/-- Local certificate for the ordinary unweighted shortest-path distance. -/
theorem shortest {V : Type} {A : V → V → Prop} (d : V → V → Nat)
    (zero : ∀ x y, d x y = 0 ↔ x = y)
    (edge : ∀ x y z, A x y → d x z ≤ d y z + 1)
    (desc : ∀ x z, x ≠ z → ∃ y, A x y ∧ d x z = d y z + 1)
    (x z : V) : Walk A x z (d x z) ∧ ∀ n, Walk A x z n → d x z ≤ n := by
  constructor
  · generalize he : d x z = n
    induction n generalizing x with
    | zero => obtain rfl := (zero _ _).mp he; exact .nil _
    | succ n ih =>
      obtain ⟨y, a, h⟩ := desc x z (fun e => by subst x; simp [(zero z z).mpr rfl] at he)
      exact .step a (ih y (by omega))
  · intro n w
    induction w with
    | nil u => exact Nat.le_of_eq ((zero u u).mpr rfl)
    | step a _ ih => exact Nat.le_trans (edge _ _ _ a) (Nat.succ_le_succ ih)

abbrev Vertex := Fin 11 × Fin 2
instance (P : Vertex → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ a b, P (a,b)) ⟨fun h ⟨a,b⟩ => h a b, fun h a b => h (a,b)⟩
instance (P : Vertex → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  decidable_of_iff (∃ a b, P (a,b)) ⟨fun ⟨a,b,h⟩ => ⟨(a,b),h⟩, fun ⟨⟨a,b⟩,h⟩ => ⟨a,b,h⟩⟩
def distance (x y : Vertex) : Nat :=
  let delta := (x.1.val - y.1.val) + (y.1.val - x.1.val)
  min delta (11 - delta) + (if x.2 = y.2 then 0 else 1)
def adjacent (x y : Vertex) : Prop := distance x y = 1
instance (x y : Vertex) : Decidable (adjacent x y) := inferInstanceAs (Decidable (_ = 1))
def marks : List Vertex := [(0,1), (1,0), (6,0), (7,0), (7,1), (8,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem distance_is_shortest (x z : Vertex) :
    Walk adjacent x z (distance x z) ∧ ∀ n, Walk adjacent x z n → distance x z ≤ n :=
  shortest distance (by decide) (by decide) (by decide) x z

def vertices : List Vertex :=
  (List.finRange 11).flatMap (fun a => (List.finRange 2).map (a, ·))

theorem cubic_simple :
    (∀ x y, adjacent x y ↔ adjacent y x) ∧ (∀ x, ¬adjacent x x) ∧
    vertices.Nodup ∧ (∀ x : Vertex, x ∈ vertices) ∧
    ∀ x : Vertex, (vertices.filter (fun y => decide (adjacent x y))).length = 3 := by decide

/-- Equality of radius-presence bits, independently of landmark identity or multiplicity. -/
theorem identifies (x y : Vertex)
    (h : ∀ r : Nat, (r ∈ marks.map (distance x)) ↔ (r ∈ marks.map (distance y))) :
    x = y := by
  have e : ∀ a b : Vertex, (∀ r : Fin 7,
      (r.val ∈ marks.map (distance a)) ↔ (r.val ∈ marks.map (distance b))) → a = b := by decide
  exact e x y (fun r => h r.val)

#print axioms distance_is_shortest
#print axioms cubic_simple
#print axioms identifies
end Landmark
