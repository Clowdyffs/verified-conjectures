import Conjectures.GrozSkyline.Program
import Conjectures.GrozSkyline.Ranks

namespace SkylineAudit
open Program Ranks

/-- A weak componentwise comparison using only the raw strict oracle. -/
def AtMost (lt : Nat → Fin n → Fin n → Bool) (d : Nat) (x y : Fin n) : Prop :=
  ∀ a < d, lt a y x = false

def IsSkyline (lt : Nat → Fin n → Fin n → Bool) (d : Nat) (x : Fin n) : Prop :=
  ∀ y, AtMost lt d x y → AtMost lt d y x

def SameVector (lt : Nat → Fin n → Fin n → Bool) (d : Nat) (x y : Fin n) : Prop :=
  AtMost lt d x y ∧ AtMost lt d y x

/-- Any listing containing exactly one representative for each maximal vector.
This semantic witness is used only to specify h. The algorithm never receives it. -/
def RepresentsFrontier (lt : Nat → Fin n → Fin n → Bool) (d : Nat) (reps : List (Fin n)) : Prop :=
  reps.Pairwise (fun x y => ¬SameVector lt d x y) ∧
  ∀ x, IsSkyline lt d x ↔ ∃ y ∈ reps, SameVector lt d x y

/-- The public algorithm takes an arbitrary finite comparison oracle and a dimension. -/
def skyline (lt : Nat → Fin n → Fin n → Bool) (d : Nat) : Option (List Nat) × Nat :=
  if pos : 0 < n then solveOracle (Alphabet.raw pos lt) d (List.range n) else (some [],0)

/-- Every and only maximal input ID is returned. The explicit oracle bound holds
for the mathematical number of distinct maximal vectors independently of d.
All ordered columns are allowed, including ties and equal indexed vectors. -/
def NoiselessUpperBound : Prop :=
  ∀ (n d : Nat) (_pos : 0 < n) (lt : Nat → Fin n → Fin n → Bool),
    (∀ a, Alphabet.Ordered (lt a)) →
    ∃ out : List Nat, (skyline lt d).1 = some out ∧
      (∀ i, i ∈ out ↔ ∃ x : Fin n, x.val = i ∧ IsSkyline lt d x) ∧
      (∃ reps, RepresentsFrontier lt d reps) ∧
      ∀ reps, RepresentsFrontier lt d reps →
        (skyline lt d).2 ≤ 64*(n*d)*(1+reps.length.log2)

end SkylineAudit
