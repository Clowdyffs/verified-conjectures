module
public import Conjectures.GridBroadcasting.Cycles
public import Conjectures.GridBroadcasting.Laws
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

namespace GridBroadcasting
open Local
abbrev URow (k : ℕ) := Fin (k+1) → Letter
abbrev PairChoice := Letter × Letter

/-- The three actions of a shared BSC are reset to zero, reset to one and copy. -/
def actionMass (p : ℝ) (m : Letter) := if m.val = 2 then 1-2*p else p

def bitAfter (a : Bool) (m : Letter) : Bool := if m.val = 2 then a else m.val == 1
def setAfter (s m : Letter) : Letter := if m.val = 2 then s else m

def permits (s : Letter) (b : Bool) : Prop := s.val = 2 ∨ b = (s.val == 1)

theorem wire_permits (s m : Letter) (a : Bool) (h : permits s a) :
    permits (setAfter s m) (bitAfter a m) := by
  by_cases hm : m.val = 2 <;> simp [bitAfter,setAfter,permits,hm] at * <;> assumption

def gateOf : Rule → Gate
  | .nand => fun a b => !(a && b)
  | .imp => fun a b => !a || b

def setGate (r : Rule) (a b : Letter) : Letter :=
  let t : Letter := if r = .nand then 1 else 0
  if a = 1 ∧ b = t then 0
  else if (a ≠ 2 ∧ a ≠ 1) ∨ (b ≠ 2 ∧ b ≠ t) then 1 else 2

theorem gate_permits : ∀ (r : Rule) (a b : Letter) (x y : Bool),
    permits a x → permits b y → permits (setGate r a b) (gateOf r x y) := by
  intro r
  cases r <;> unfold permits <;> decide

/-- Image of the incoming set under a unary map. An overapproximation by ? on
    an unknown input suffices even for a constant map. -/
def unarySet (f : Bool → Bool) (s : Letter) : Letter :=
  if s.val = 2 then 2 else if f (s.val == 1) then 1 else 0

theorem unary_permits (f : Bool → Bool) (s : Letter) (b : Bool) (h : permits s b) :
    permits (unarySet f s) (f b) := by
  rcases h with h|rfl
  · simp [unarySet,h,permits]
  · by_cases hs : s.val = 2 <;> cases hf : f (s.val == 1) <;> simp [permits,unarySet,hs,hf]

theorem unary_known (f : Bool → Bool) (s : Letter) (h : s.val ≠ 2) :
    (unarySet f s).val ≠ 2 := by
  cases hf : f (s.val == 1) <;> simp [unarySet,h,hf]

def Ends.bitStep (B : Ends) (g : Gate) {k : ℕ} (x : Row k) (j : Fin (k+2)) (m : PairChoice) : Bool :=
  if h0 : j.val = 0 then B.left (bitAfter (x 0) m.2)
  else if hk : j.val = k+1 then B.right (bitAfter (x (Fin.last k)) m.1)
  else g (bitAfter (x ⟨j.val-1, by omega⟩) m.1) (bitAfter (x ⟨j.val, by omega⟩) m.2)

def Ends.setStep (B : Ends) (r : Rule) {k : ℕ} (x : URow k) (j : Fin (k+2)) (m : PairChoice) : Letter :=
  if h0 : j.val = 0 then unarySet B.left (setAfter (x 0) m.2)
  else if hk : j.val = k+1 then unarySet B.right (setAfter (x (Fin.last k)) m.1)
  else setGate r (setAfter (x ⟨j.val-1, by omega⟩) m.1) (setAfter (x ⟨j.val, by omega⟩) m.2)

theorem Ends.step_permits (B : Ends) (r : Rule) {k : ℕ} (s : URow k) (x : Row k) (h : ∀ i, permits (s i) (x i))
    (j : Fin (k+2)) (m : PairChoice) : permits (B.setStep r s j m) (B.bitStep (gateOf r) x j m) := by
  unfold setStep bitStep
  split <;> (try split) <;> first
    | apply unary_permits; apply wire_permits; apply h
    | apply gate_permits <;> apply wire_permits <;> apply h

abbrev bitStep := Ends.bitStep .identity

def pairMass (p : ℝ) (m : PairChoice) := actionMass p m.1 * actionMass p m.2

theorem sum_three (f : Letter → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ,add_assoc]

@[simp] theorem action_mass_one (p : ℝ) : ∑ i, actionMass p i = 1 := by
  rw [sum_three]; simp [actionMass]; ring

@[simp] theorem pair_mass_one (p : ℝ) : ∑ m, pairMass p m = 1 := by
  simp only [Fintype.sum_prod_type,pairMass,← Finset.mul_sum,action_mass_one,mul_one]

theorem pair_mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (m : PairChoice) : 0 ≤ pairMass p m := by
  have h (i : Letter) : 0 ≤ actionMass p i := by unfold actionMass; split <;> linarith
  exact mul_nonneg (h _) (h _)

def bitWireMass (p : ℝ) (a y : Bool) :=
  ∑ m : Letter, actionMass p m * (if bitAfter a m = y then 1 else 0)

theorem bit_wire_mass (p : ℝ) (a y : Bool) : bitWireMass p a y = wire p a y := by
  unfold bitWireMass; rw [sum_three]
  cases a <;> cases y <;> norm_num [bitAfter,actionMass,wire] <;> ring

/-- The local three-state kernel used by the certificate equals the
    two independent shared-wire updates, for every parent pair and child state. -/
theorem ternary_kernel (r : Rule) (p : ℝ) (a b y : Letter) :
    (∑ m : PairChoice, pairMass p m *
      (if setGate r (setAfter a m.1) (setAfter b m.2) = y then 1 else 0)) =
      Local.outputProb r p a.val b.val y.val := by
  cases r <;> fin_cases a <;> fin_cases b <;> fin_cases y <;>
    norm_num [Fintype.sum_prod_type,sum_three,pairMass,actionMass,setAfter,setGate,
      Local.outputProb,Local.bound] <;> ring

end GridBroadcasting
