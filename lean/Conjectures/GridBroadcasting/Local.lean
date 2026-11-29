module
public import Conjectures.GridBroadcasting.Statement
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Basic
@[expose] public section

namespace GridBroadcasting.Local

/-- Coefficients in increasing order. Keeping trailing zeros makes the certificate evaluator small. -/
abbrev P := List ℤ

def val (z : ℝ) : P → ℝ
  | [] => 0
  | a::p => (a : ℝ) + z * val z p

def plus : P → P → P
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def neg (p : P) : P := p.map (fun a => -a)
def minus (p q : P) : P := plus p (neg q)
def times (c : ℤ) (p : P) : P := p.map (fun a => c*a)
def mul : P → P → P
  | [], _ => []
  | a::p, q => plus (times a q) (0 :: mul p q)

@[simp] theorem val_plus (z : ℝ) (p q : P) : val z (plus p q) = val z p + val z q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q => simp [plus,val,ih]; ring

@[simp] theorem val_neg (z : ℝ) (p : P) : val z (neg p) = -val z p := by
  induction p with
  | nil => simp [neg,val]
  | cons a p ih => change (-a : ℤ) + z * val z (neg p) = -((a : ℝ) + z * val z p)
                   rw [ih]; push_cast; ring

@[simp] theorem val_minus (z : ℝ) (p q : P) : val z (minus p q) = val z p - val z q := by
  simp [minus,sub_eq_add_neg]

@[simp] theorem val_times (z : ℝ) (c : ℤ) (p : P) : val z (times c p) = c * val z p := by
  induction p with
  | nil => simp [times,val]
  | cons a p ih => change ((c*a : ℤ) : ℝ) + z * val z (times c p) = c * ((a : ℝ) + z * val z p)
                   rw [ih]; push_cast; ring

@[simp] theorem val_mul (z : ℝ) (p q : P) : val z (mul p q) = val z p * val z q := by
  induction p with
  | nil => simp [mul,val]
  | cons a p ih => simp [mul,val,ih]; ring

def nonneg (p : P) : Bool := p.all (fun a => decide (0 ≤ a))

theorem val_nonneg (z : ℝ) (hz : 0 ≤ z) (p : P) (hp : nonneg p = true) : 0 ≤ val z p := by
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    have h : 0 ≤ a ∧ nonneg p = true := by simpa [nonneg] using hp
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hz (ih h.2))

inductive Rule | nand | imp deriving DecidableEq, Repr
inductive Band | low | high deriving DecidableEq, Repr

def noise : Band → P | .low => [0,1] | .high => [1,5]
def base : P := [10,10]
def scale : Rule → ℤ | .nand => 432 | .imp => 38

/-- Each triple is indexed in base three with digits 0, 1, and 2 (unknown).
    Integer constant and rational slope from BGP, arXiv:2204.06357v3 (28), (29). -/
def coeffs (r : Rule) : List (ℤ × ℤ) :=
  match r with
  | .nand => [(0, 0), (0, 0), (0, -432), (0, 0), (0, 0), (2, 1296), (0, 1728), (2, 864), (2, 864), (0, 0), (0, 0), (0, 432), (0, 0), (0, 0), (1, 432), (1, -432), (2, 0), (2, 648), (1, 892), (1, 1756), (1, 864), (2, -1728), (1, 73), (2, -432), (1, -1728), (2, -261), (2, -432)]
  | .imp => [(0, 0), (0, 0), (40, 6175), (0, 0), (0, 0), (80, 1222), (40, 0), (80, 0), (80, 400), (0, 0), (0, 0), (80, -3222), (0, 0), (0, 0), (40, -38), (80, 0), (80, 7521), (120, 11807), (40, 0), (80, 0), (80, 0), (-40, 1481), (-40, -2941), (-20, -1494), (-19, 0), (10, 4746), (40, 10276)]

def weight (r : Rule) (b : Band) (t : ℕ) : P :=
  let (a,c) := (coeffs r)[t]?.getD (0,0)
  plus (times (scale r * a) base) (times c (noise b))

/-- A NAND outputs zero just at 11, an implication just at 10.
    The lower/upper probabilities that a received set contains only/may contain the specified bit. -/
def wireBound (b : Band) (s target : ℕ) (upper : Bool) : P :=
  if (if s == 2 then upper else s == target) then minus base (noise b) else noise b

def child (r : Rule) (b : Band) (a c y : ℕ) : P :=
  let target := if r = .nand then 1 else 0
  let lo := mul (wireBound b a 1 false) (wireBound b c target false)
  let hi := mul (wireBound b a 1 true) (wireBound b c target true)
  if y = 0 then lo else if y = 1 then minus (mul base base) hi else minus hi lo

def triple (r : Rule) (b : Band) (s t : ℕ) : P :=
  mul (mul (child r b (s/27) (s/9%3) (t/9)) (child r b (s/9%3) (s/3%3) (t/3%3)))
    (child r b (s/3%3) (s%3) (t%3))

def old (r : Rule) (b : Band) (s : ℕ) : P :=
  let sq := mul base base
  mul (mul (mul sq sq) sq) (weight r b (s/3))

def expectation (r : Rule) (b : Band) (s : ℕ) : P :=
  ((List.range 27).map fun t => mul (triple r b s t) (weight r b t)).foldr plus []

def drift (r : Rule) (b : Band) (s : ℕ) : P := minus (old r b s) (expectation r b s)
def lower (r : Rule) (b : Band) (s : ℕ) : P :=
  minus (weight r b (s/3)) (if s/27 = 2 then times (scale r) base else [])

end GridBroadcasting.Local
