module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.Pi

/-! Makur, Mossel and Polyanskiy, arXiv:2010.01390v2, §I-C (1)–(5).
The abstract's 2D conjecture reads “We conjecture that it is impossible to
propagate information in a 2D regular grid regardless of the noise level and
the choice of processing function.” Its numbered Conjecture 1 specializes
the two-input gate to NAND. Section II-A fixes identity boundaries; §I-C (2)
allows a common unary map. The two statements below distinguish these readings.
The finite-sum presentation follows the one by tox5tox5 for Left to Solve. -/

@[expose] public section

namespace GridBroadcasting
open Filter Topology

abbrev Row (k : ℕ) := Fin (k+1) → Bool
abbrev Gate := Bool → Bool → Bool

/-- A BSC on an edge copies or flips its bit, §I-C (1) and (2). -/
noncomputable def wire (p : ℝ) (x y : Bool) : ℝ := if y = x then 1-p else p

/-- Two independent incoming wires, with their specified left/right ordering. -/
noncomputable def interior (p : ℝ) (g : Gate) (a b y : Bool) : ℝ :=
  ∑ u : Bool, ∑ v : Bool, wire p a u * wire p b v * (if g u v = y then 1 else 0)

/-- Boundary and interior update probabilities at a single site. -/
noncomputable def site (p : ℝ) (g : Gate) {k : ℕ} (x : Row k) (j : Fin (k+2)) (out : Bool) : ℝ :=
    if h0 : j.val = 0 then wire p (x 0) out
    else if hk : j.val = k+1 then wire p (x (Fin.last k)) out
    else interior p g (x ⟨j.val-1, by omega⟩) (x ⟨j.val, by omega⟩) out

/-- The product has one factor per child. Each directed wire is used once. -/
noncomputable def transition (p : ℝ) (g : Gate) {k : ℕ} (x : Row k) (y : Row (k+1)) : ℝ :=
  ∏ j : Fin (k+2), site p g x j (y j)

/-- Conditional law of the entire layer given the value of the fair source bit. -/
noncomputable def law (p : ℝ) (g : Gate) (b : Bool) : (k : ℕ) → Row k → ℝ
  | 0, x => if x 0 = b then 1 else 0
  | k+1, y => ∑ x : Row k, law p g b k x * transition p g x y

/-- Equal priors give error probability (1 − tv)/2, §I-C (3). -/
noncomputable def tv (p : ℝ) (g : Gate) (k : ℕ) : ℝ :=
  (∑ x : Row k, |law p g true k x - law p g false k x|) / 2

def Conjecture : Prop :=
  ∀ p : ℝ, 0 < p → p < 1/2 → ∀ g : Gate, Tendsto (tv p g) atTop (𝓝 0)

def NandConjecture : Prop :=
  ∀ p : ℝ, 0 < p → p < 1/2 → Tendsto (tv p (fun x y => !(x && y))) atTop (𝓝 0)

/-- The two fixed unary maps in the extension of §I-C (2). Taking them equal
    gives the paper's single boundary rule. -/
structure Ends where
  left : Bool → Bool
  right : Bool → Bool

def Ends.identity : Ends := ⟨id, id⟩

/-- Apply f to the received bit after its independent BSC. -/
noncomputable def unaryWire (p : ℝ) (f : Bool → Bool) (x y : Bool) : ℝ :=
  ∑ u : Bool, wire p x u * (if f u = y then 1 else 0)

noncomputable def Ends.site (B : Ends) (p : ℝ) (g : Gate) {k : ℕ} (x : Row k)
    (j : Fin (k+2)) (out : Bool) : ℝ :=
  if h₀ : j.val = 0 then unaryWire p B.left (x 0) out
  else if h₁ : j.val = k+1 then unaryWire p B.right (x (Fin.last k)) out
  else interior p g (x ⟨j.val-1, by omega⟩) (x ⟨j.val, by omega⟩) out

noncomputable def Ends.transition (B : Ends) (p : ℝ) (g : Gate) {k : ℕ}
    (x : Row k) (y : Row (k+1)) : ℝ := ∏ j, B.site p g x j (y j)

noncomputable def Ends.law (B : Ends) (p : ℝ) (g : Gate) (b : Bool) : (k : ℕ) → Row k → ℝ
  | 0, x => if x 0 = b then 1 else 0
  | k+1, y => ∑ x : Row k, B.law p g b k x * B.transition p g x y

noncomputable def Ends.tv (B : Ends) (p : ℝ) (g : Gate) (k : ℕ) : ℝ :=
  (∑ x : Row k, |B.law p g true k x - B.law p g false k x|) / 2

/-- Fixed, independently chosen left and right functions include all four
    common unary choices in MMP §I-C. -/
def ConjectureAnyBoundary : Prop :=
  ∀ B : Ends, ∀ p : ℝ, 0 < p → p < 1/2 → ∀ g : Gate, Tendsto (B.tv p g) atTop (𝓝 0)

end GridBroadcasting
