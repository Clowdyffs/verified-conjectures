import Mathlib.Tactic

/-! A solution of the numerical recurrence in Tarjan's Dagstuhl 25191
question 5.3. The forest dissection is a hypothesis from Seidel–Sharir,
Lemmas 2 and 4. The rank-forest cost is integral and its mass is node count. -/
namespace DirectCompression

-- Row k is the classical level k+1; the argument is one-based.
def row : Nat → Nat → Nat
  | 0 => fun j => 2^j
  | k+1 => fun j => (row k)^[j] 2

structure Sample where
  height : Nat
  paths : Nat
  mass : Nat
  cost : Nat

structure Recurrence (valid : Sample → Prop) : Prop where
  trivialCost : ∀ x, valid x → x.cost ≤ 2*x.mass*(x.height-1)
  cut : ∀ x s, valid x → s < x.height → ∃ b t, valid b ∧ valid t ∧
    b.height ≤ s ∧ t.height ≤ x.height-s-1 ∧ b.mass ≤ x.mass ∧
    t.mass * 2^(s+1) ≤ x.mass ∧ b.paths+t.paths ≤ x.paths ∧
    x.cost ≤ b.cost+t.cost+2*x.mass+t.paths

def density (m n : Nat) := max 1 (m/n)

/-- Rank starts at one. The first row strictly exceeding the height estimate
at the chosen density is the inverse-Ackermann level used in this corollary. -/
noncomputable def alpha (m n : Nat) :=
  1 + sInf {k : Nat | Nat.clog 2 n < row k (density m n)}

/-- Tarjan, Dagstuhl Seminar 25191, §5.3: “Give a simple, direct proof of the
inverse-Ackermann function bound using their top-down recurrence and the
classical definition of Ackermann’s function.” Simplicity is expository.
The predicate below is the numerical implication. -/
def Resolution : Prop :=
  ∀ (valid : Sample → Prop), Recurrence valid → ∀ x, valid x →
    x.height ≤ Nat.clog 2 x.mass →
    x.cost ≤ alpha x.paths x.mass * x.paths + 4*(x.mass+x.paths)

end DirectCompression
