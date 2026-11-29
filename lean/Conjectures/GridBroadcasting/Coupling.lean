module
public import Conjectures.GridBroadcasting.Envelope
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
@[expose] public section
namespace GridBroadcasting
open Local

/-- Pushing a finite product distribution through independent coordinate functions. -/
theorem product_push {ι A B : Type*} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq B]
    (w : ι → A → ℝ) (f : ι → A → B) (y : ι → B) :
    (∑ m : ι → A, (∏ j, w j (m j)) * (if (fun j => f j (m j)) = y then 1 else 0)) =
    ∏ j, ∑ a, w j a * (if f j a = y j then 1 else 0) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Finset.prod_mul_distrib,Fintype.prod_boole,funext_iff]

def movesMass {n : ℕ} (p : ℝ) (m : Fin n → PairChoice) : ℝ := ∏ j, pairMass p (m j)

@[simp] theorem moves_mass_one (p : ℝ) (n : ℕ) : ∑ m : Fin n → PairChoice, movesMass p m = 1 := by
  simp only [movesMass,← Fintype.prod_sum,pair_mass_one,Finset.prod_const_one]

theorem moves_mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) {n : ℕ} (m : Fin n → PairChoice) :
    0 ≤ movesMass p m := Finset.prod_nonneg fun i _ => pair_mass_nonneg hp hq (m i)

private theorem bit_pair_mass (p : ℝ) (g : Gate) (a b y : Bool) :
    (∑ m : PairChoice, pairMass p m * (if g (bitAfter a m.1) (bitAfter b m.2) = y then 1 else 0)) =
      interior p g a b y := by
  have insert (m : PairChoice) :
      (if g (bitAfter a m.1) (bitAfter b m.2) = y then (1 : ℝ) else 0) =
      ∑ u : Bool, ∑ v : Bool, (if bitAfter a m.1 = u then 1 else 0) *
        (if bitAfter b m.2 = v then 1 else 0) * (if g u v = y then 1 else 0) := by
    cases h₁ : bitAfter a m.1 <;> cases h₂ : bitAfter b m.2 <;> simp [h₁,h₂]
  simp_rw [insert, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← bit_wire_mass, ← bit_wire_mass]
  unfold bitWireMass
  simp only [Fintype.sum_prod_type,pairMass,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem unary_action_mass (p : ℝ) (f : Bool → Bool) (x y : Bool) :
    (∑ m : Letter, actionMass p m * (if f (bitAfter x m) = y then 1 else 0)) =
      unaryWire p f x y := by
  cases x <;> cases y <;> cases h₀ : f false <;> cases h₁ : f true <;>
    norm_num [sum_three,unaryWire,Fintype.sum_bool,bitAfter,actionMass,wire,h₀,h₁] <;> ring

theorem Ends.bit_site_mass (B : Ends) (p : ℝ) (g : Gate) {k : ℕ} (x : Row k) (j : Fin (k+2)) (y : Bool) :
    (∑ m : PairChoice, pairMass p m * (if B.bitStep g x j m = y then 1 else 0)) = B.site p g x j y := by
  unfold bitStep site
  split
  · rw [Fintype.sum_prod_type]
    change (∑ l, ∑ h, (actionMass p l * actionMass p h) *
        (if B.left (bitAfter (x 0) h) = y then 1 else 0)) = _
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [← Finset.sum_mul,action_mass_one,one_mul]
    apply unary_action_mass
  · split
    · rw [Fintype.sum_prod_type]
      change (∑ l, ∑ h, (actionMass p l * actionMass p h) *
        (if B.right (bitAfter (x (Fin.last k)) l) = y then 1 else 0)) = _
      simp_rw [mul_right_comm (actionMass p _) (actionMass p _),
        ← Finset.mul_sum,action_mass_one,mul_one]
      apply unary_action_mass
    · apply bit_pair_mass

structure CoupledRow (k : ℕ) where
  zero : Row k
  one : Row k
  env : URow k
  zeroMem : ∀ i, permits (env i) (zero i)
  oneMem : ∀ i, permits (env i) (one i)

def initial : CoupledRow 0 :=
  ⟨fun _ => false, fun _ => true, fun _ => 2, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩

def Ends.advance (B : Ends) (r : Rule) {k : ℕ} (s : CoupledRow k) (m : Fin (k+2) → PairChoice) : CoupledRow (k+1) :=
  ⟨fun j => B.bitStep (gateOf r) s.zero j (m j), fun j => B.bitStep (gateOf r) s.one j (m j),
   fun j => B.setStep r s.env j (m j), fun j => B.step_permits r _ _ s.zeroMem j (m j),
   fun j => B.step_permits r _ _ s.oneMem j (m j)⟩

noncomputable def Ends.expectation (B : Ends) (p : ℝ) (r : Rule) : (k : ℕ) → (CoupledRow k → ℝ) → ℝ
  | 0, F => F initial
  | k+1, F => B.expectation p r k fun s => ∑ m, movesMass p m * F (B.advance r s m)

theorem Ends.expect_mono (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (r : Rule) {k : ℕ}
    {f g : CoupledRow k → ℝ} (h : ∀ s, f s ≤ g s) : B.expectation p r k f ≤ B.expectation p r k g := by
  induction k with
  | zero => exact h _
  | succ k ih =>
    apply ih
    intro s
    exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h _) (moves_mass_nonneg hp hq m)

@[simp] theorem Ends.expect_const (B : Ends) (p : ℝ) (r : Rule) (k : ℕ) (c : ℝ) :
    B.expectation p r k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [expectation,← Finset.sum_mul,moves_mass_one,one_mul] using ih

theorem Ends.expect_smul (B : Ends) (p : ℝ) (r : Rule) (k : ℕ) (c : ℝ) (f : CoupledRow k → ℝ) :
    B.expectation p r k (fun s => c * f s) = c * B.expectation p r k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [expectation,mul_left_comm _ c,← Finset.mul_sum,ih]

theorem Ends.expect_sum (B : Ends) {ι : Type*} [Fintype ι] (p : ℝ) (r : Rule) (k : ℕ) (f : ι → CoupledRow k → ℝ) :
    B.expectation p r k (fun s => ∑ i, f i s) = ∑ i, B.expectation p r k (f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [expectation,Finset.mul_sum]
    conv_lhs => arg 5; ext s; rw [Finset.sum_comm]
    apply ih

def sampleBit {k : ℕ} (s : CoupledRow k) (b : Bool) : Row k := if b then s.one else s.zero

theorem Ends.bit_marginal (B : Ends) (p : ℝ) (r : Rule) (k : ℕ) (b : Bool) (y : Row k) :
    B.expectation p r k (fun s => if sampleBit s b = y then 1 else 0) = B.law p (gateOf r) b k y := by
  induction k with
  | zero =>
    have h (x : Row 0) : (fun _ : Fin 1 => b) = x ↔ x 0 = b := by
      constructor
      · rintro rfl; rfl
      · intro e; funext i; have hi : i = 0 := Subsingleton.elim _ _; simpa [hi] using e.symm
    cases b <;> simp [expectation,law,sampleBit,initial,h]
  | succ k ih =>
    have hc (s : CoupledRow k) :
        (∑ m, movesMass p m * (if sampleBit (B.advance r s m) b = y then 1 else 0)) =
        B.transition p (gateOf r) (sampleBit s b) y := by
      cases b <;> simp only [sampleBit,advance,Bool.false_eq_true,↓reduceIte,movesMass,product_push,
        bit_site_mass,transition]
    simp only [expectation,hc,law]
    calc
      _ = B.expectation p r k (fun s => ∑ x : Row k, B.transition p (gateOf r) x y *
              (if sampleBit s b = x then 1 else 0)) := by
        congr 1; funext s; simp [mul_ite]
      _ = _ := by simp only [expect_sum,expect_smul,ih]; apply Finset.sum_congr rfl; intros; ring

end GridBroadcasting
