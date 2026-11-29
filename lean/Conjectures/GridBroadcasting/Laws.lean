module
public import Conjectures.GridBroadcasting.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace GridBroadcasting

@[simp] theorem wire_mass (p : ℝ) (x : Bool) : ∑ y : Bool, wire p x y = 1 := by
  cases x <;> simp [wire]

theorem wire_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (x y : Bool) : 0 ≤ wire p x y := by
  unfold wire
  split <;> linarith

@[simp] theorem interior_mass (p : ℝ) (g : Gate) (a b : Bool) :
    ∑ y : Bool, interior p g a b y = 1 := by
  have sum_indicator (x : Bool) : (∑ y : Bool, if x = y then (1 : ℝ) else 0) = 1 := by
    cases x <;> simp
  calc
    _ = ∑ u : Bool, ∑ y : Bool, ∑ v : Bool, wire p a u * wire p b v *
          (if g u v = y then 1 else 0) := Finset.sum_comm
    _ = ∑ u : Bool, ∑ v : Bool, ∑ y : Bool, wire p a u * wire p b v *
          (if g u v = y then 1 else 0) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = 1 := by simp only [← Finset.mul_sum,sum_indicator,mul_one,wire_mass]

@[simp] theorem site_mass (p : ℝ) (g : Gate) {k : ℕ} (x : Row k) (j : Fin (k+2)) :
    ∑ y : Bool, site p g x j y = 1 := by
  unfold site
  split <;> (try split) <;> first | apply wire_mass | apply interior_mass

@[simp] theorem transition_mass (p : ℝ) (g : Gate) {k : ℕ} (x : Row k) :
    ∑ y : Row (k+1), transition p g x y = 1 := by
  simp only [transition,← Fintype.prod_sum,site_mass,Finset.prod_const_one]

@[simp] theorem law_mass (p : ℝ) (g : Gate) (b : Bool) (k : ℕ) :
    ∑ y : Row k, law p g b k y = 1 := by
  induction k with
  | zero =>
    have e := (Equiv.funUnique (Fin 1) Bool).symm.sum_comp
      (fun y : Row 0 => if y 0 = b then (1 : ℝ) else 0)
    simpa [law,Fintype.sum_bool] using e.symm
  | succ k ih =>
    simp only [law]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,ih]

theorem law_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (g : Gate) (b : Bool)
    (k : ℕ) (y : Row k) : 0 ≤ law p g b k y := by
  have hw := wire_nonneg hp hq
  have hi (a b y : Bool) : 0 ≤ interior p g a b y := by
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (hw a u) (hw b v)) (by split <;> norm_num)
  induction k with
  | zero => simp only [law]; split <;> norm_num
  | succ k ih =>
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) <|
      Finset.prod_nonneg fun j _ => by
        unfold site
        split <;> (try split) <;> first | apply hw | apply hi

/-- MMP's prior is nondegenerate, and the two root-conditioned laws are disjoint at depth zero. -/
theorem tv_zero_depth (p : ℝ) (g : Gate) : tv p g 0 = 1 := by
  unfold tv
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  norm_num [Fintype.sum_bool,law,Equiv.funUnique,Equiv.piUnique]

theorem admissible_example : 0 < (1/4 : ℝ) ∧ (1/4 : ℝ) < 1/2 := by norm_num

@[simp] theorem unaryWire_id (p : ℝ) (a y : Bool) : unaryWire p id a y = wire p a y := by
  cases y <;> simp [unaryWire]

@[simp] theorem Ends.site_identity (p : ℝ) (g : Gate) {k : ℕ} (x : Row k) (j : Fin (k+2)) (y : Bool) :
    Ends.identity.site p g x j y = GridBroadcasting.site p g x j y := by
  unfold Ends.site GridBroadcasting.site
  split <;> (try split) <;> first | rfl | apply unaryWire_id

@[simp] theorem Ends.law_identity (p : ℝ) (g : Gate) (b : Bool) (k : ℕ) (y : Row k) :
    Ends.identity.law p g b k y = GridBroadcasting.law p g b k y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Ends.law,GridBroadcasting.law,Ends.transition,GridBroadcasting.transition,Ends.site_identity,ih]

@[simp] theorem Ends.tv_identity (p : ℝ) (g : Gate) : Ends.identity.tv p g = GridBroadcasting.tv p g := by
  funext k
  simp only [Ends.tv,GridBroadcasting.tv,Ends.law_identity]

theorem identityBoundary_iff : (∀ p : ℝ, 0 < p → p < 1/2 → ∀ g : Gate,
    Filter.Tendsto (Ends.identity.tv p g) Filter.atTop (nhds 0)) ↔ Conjecture := by
  simp only [Ends.tv_identity,Conjecture]

@[simp] theorem unaryWire_mass (p : ℝ) (f : Bool → Bool) (x : Bool) :
    ∑ y : Bool, unaryWire p f x y = 1 := by
  unfold unaryWire
  rw [Finset.sum_comm]
  cases x <;> simp [wire]

@[simp] theorem Ends.transition_mass (B : Ends) (p : ℝ) (g : Gate) {k : ℕ} (x : Row k) :
    ∑ y : Row (k+1), B.transition p g x y = 1 := by
  have one (j : Fin (k+2)) : ∑ y : Bool, B.site p g x j y = 1 := by
    unfold Ends.site
    split <;> (try split) <;> first | apply unaryWire_mass | apply interior_mass
  simp only [Ends.transition,← Fintype.prod_sum,one,Finset.prod_const_one]

theorem Ends.tv_zero_depth (B : Ends) (p : ℝ) (g : Gate) : B.tv p g 0 = 1 := GridBroadcasting.tv_zero_depth p g

end GridBroadcasting
