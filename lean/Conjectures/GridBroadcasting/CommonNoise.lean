module
public import Conjectures.GridBroadcasting.Symmetry
@[expose] public section
namespace GridBroadcasting
open Filter Topology Local

abbrev PairRow (k : ℕ) := Bool → Row k

def Ends.updateBits (B : Ends) (g : Gate) {k : ℕ} (m : Fin (k+2) → PairChoice) (x : Row k) : Row (k+1) :=
  fun i => B.bitStep g x i (m i)

noncomputable def Ends.shared (B : Ends) (p : ℝ) (g : Gate) : (k : ℕ) → (PairRow k → ℝ) → ℝ
  | 0, f => f (fun b _ => b)
  | k+1, f => B.shared p g k fun x => ∑ m, movesMass p m * f (fun b => B.updateBits g m (x b))

@[simp] theorem Ends.shared_const (B : Ends) (p : ℝ) (g : Gate) (k : ℕ) (c : ℝ) :
    B.shared p g k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [shared,← Finset.sum_mul,moves_mass_one,one_mul] using ih

theorem Ends.shared_mono (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (g : Gate) (k : ℕ) (f h : PairRow k → ℝ)
    (hle : ∀ x, f x ≤ h x) : B.shared p g k f ≤ B.shared p g k h := by
  induction k with
  | zero => exact hle _
  | succ k ih => exact ih _ _ fun x => Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (hle _) (moves_mass_nonneg hp hq m)

theorem Ends.shared_smul (B : Ends) (p : ℝ) (g : Gate) (k : ℕ) (c : ℝ) (f : PairRow k → ℝ) :
    B.shared p g k (fun x => c * f x) = c * B.shared p g k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shared,mul_left_comm _ c,← Finset.mul_sum,ih]

theorem Ends.shared_sum (B : Ends) {ι : Type*} [Fintype ι] (p : ℝ) (g : Gate) (k : ℕ) (f : ι → PairRow k → ℝ) :
    B.shared p g k (fun x => ∑ i, f i x) = ∑ i, B.shared p g k (f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [shared,Finset.mul_sum]
    conv_lhs => arg 5; ext x; rw [Finset.sum_comm]
    apply ih

theorem Ends.shared_sub (B : Ends) (p : ℝ) (g : Gate) (k : ℕ) (f h : PairRow k → ℝ) :
    B.shared p g k (fun x => f x - h x) = B.shared p g k f - B.shared p g k h := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shared,mul_sub,Finset.sum_sub_distrib,ih]

theorem Ends.shared_marginal (B : Ends) (p : ℝ) (g : Gate) (k : ℕ) (b : Bool) (y : Row k) :
    B.shared p g k (fun s => if s b = y then 1 else 0) = B.law p g b k y := by
  induction k with
  | zero =>
    have h : (fun _ : Fin 1 => b) = y ↔ y 0 = b := by
      constructor
      · rintro rfl; rfl
      · intro e; funext i; have hi : i = 0 := Subsingleton.elim _ _; simpa [hi] using e.symm
    simp [shared,law,h]
  | succ k ih =>
    have localLaw (x : Row k) :
        (∑ m, movesMass p m * (if B.updateBits g m x = y then 1 else 0)) = B.transition p g x y := by
      change (∑ m : Fin (k+2) → PairChoice, (∏ j, pairMass p (m j)) * (if (fun j => B.bitStep g x j (m j)) = y then 1 else 0)) = _
      simp only [product_push,bit_site_mass,transition]
    simp only [shared,localLaw,law]
    change B.shared p g k (fun x => B.transition p g (x b) y) = _
    calc
      _ = B.shared p g k (fun s => ∑ x : Row k, B.transition p g x y *
          (if s b = x then 1 else 0)) := by congr 1; funext s; simp [mul_ite]
      _ = _ := by simp only [shared_sum,shared_smul,ih]; apply Finset.sum_congr rfl; intros; ring

def differs {k : ℕ} (f : Row k → Bool) (s : PairRow k) : ℝ := if f (s false) = f (s true) then 0 else 1

private theorem dsum {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (∑ y : α, |(if b=y then (1:ℝ) else 0) - (if a=y then 1 else 0)|) =
      (if a=b then 0 else 2) := by
  by_cases h : a=b
  · subst b; simp
  · have e (y : α) : |(if b=y then (1:ℝ) else 0) - (if a=y then 1 else 0)| =
          (if b=y then 1 else 0) + (if a=y then 1 else 0) := by
      by_cases hy : b=y <;> by_cases hx : a=y <;> simp_all
    norm_num [e,Finset.sum_add_distrib,h]

theorem Ends.tv_le_disagreements (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (g : Gate) (k : ℕ) :
    B.tv p g k ≤ ∑ i, B.shared p g k (differs (fun x => x i)) := by
  let d := fun (y : Row k) (s : PairRow k) => (if s true=y then (1:ℝ) else 0) - (if s false=y then 1 else 0)
  have e (y : Row k) : B.law p g true k y - B.law p g false k y = B.shared p g k (d y) := by
    rw [← shared_marginal,← shared_marginal,← shared_sub]
  have point (s : PairRow k) : (∑ y, |d y s|) ≤ 2 * ∑ i, differs (fun x => x i) s := by
    simp only [d,dsum]
    by_cases h : s false = s true
    · simp [differs,h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => differs (fun x => x j) s) (fun j _ => by unfold differs; split <;> norm_num) (Finset.mem_univ i)
      simp only [differs,hi,↓reduceIte] at hs
      simp only [differs,h,↓reduceIte]; linarith
  have habs (f : PairRow k → ℝ) : |B.shared p g k f| ≤ B.shared p g k (fun s => |f s|) := by
    apply abs_le.mpr
    have h := B.shared_mono hp hq g k _ _ (fun s => neg_le_abs (f s))
    have he := B.shared_smul p g k (-1) f
    simp only [neg_one_mul] at he
    rw [he] at h
    exact ⟨by linarith,B.shared_mono hp hq g k _ _ (fun s => le_abs_self (f s))⟩
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun y _ => habs (d y)
  have h₂ := B.shared_mono hp hq g k _ _ point
  simp only [shared_smul,shared_sum] at h₂
  simpa only [tv,e,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm] using h₁.trans h₂

/-- A class of Boolean tests remains in that class after fixing the next layer's
    random wire actions. If a test becomes constant on a set of moves of mass
    ≥ q, precomposing through k layers leaves disagreement with probability ≤ (1−q)^k. -/
theorem Ends.backward_contraction (B : Ends) {q : ℝ} (hq₁ : q ≤ 1) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (g : Gate)
    (T : (k : ℕ) → (Row k → Bool) → Prop)
    (stable : ∀ k f, T (k+1) f → ∀ m, T k (f ∘ B.updateBits g m))
    (kill : ∀ k f, T (k+1) f → ∃ good : (Fin (k+2) → PairChoice) → Bool,
      (∑ m, movesMass p m * (if good m then 1 else 0)) ≥ q ∧
      ∀ m, good m = true → ∀ x y, f (B.updateBits g m x) = f (B.updateBits g m y))
    (k : ℕ) (f : Row k → Bool) (hf : T k f) :
    B.shared p g k (differs f) ≤ (1-q)^k := by
  induction k with
  | zero => unfold shared differs; split <;> norm_num
  | succ k ih =>
    obtain ⟨good,hprob,hconst⟩ := kill k f hf
    have per (m : Fin (k+2) → PairChoice) :
        B.shared p g k (differs (f ∘ B.updateBits g m)) ≤ (1-(if good m then 1 else 0))*(1-q)^k := by
      cases hh : good m
      · simpa [hh] using ih _ (stable k f hf m)
      · have h (s : PairRow k) : differs (f ∘ B.updateBits g m) s = 0 := by
          simp [differs,Function.comp_def,hconst m hh (s false) (s true)]
        rw [show differs (f ∘ B.updateBits g m) = fun _ => 0 from funext h,shared_const]
        simp
    change B.shared p g k (fun x => ∑ m, movesMass p m * differs (f ∘ B.updateBits g m) x) ≤ _
    rw [shared_sum]
    simp_rw [shared_smul]
    calc
      _ ≤ ∑ m, movesMass p m * ((1-(if good m then 1 else 0))*(1-q)^k) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (per m) (moves_mass_nonneg hp hq m)
      _ = (1-∑ m, movesMass p m * (if good m then 1 else 0)) * (1-q)^k := by
        simp_rw [← mul_assoc,← Finset.sum_mul,mul_sub,mul_one,Finset.sum_sub_distrib,moves_mass_one]
      _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)

abbrev updateBits := Ends.updateBits .identity
noncomputable abbrev shared := Ends.shared .identity

theorem tv_le_disagreements {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (g : Gate) (k : ℕ) :
    tv p g k ≤ ∑ i : Fin (k+1), shared p g k (differs (fun x => x i)) := by
  simpa only [Ends.tv_identity] using Ends.identity.tv_le_disagreements hp hq g k

theorem backward_contraction {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (g : Gate)
    (T : (k : ℕ) → (Row k → Bool) → Prop)
    (stable : ∀ k f, T (k+1) f → ∀ m, T k (f ∘ updateBits g m))
    (kill : ∀ k f, T (k+1) f → ∃ good : (Fin (k+2) → PairChoice) → Bool,
      (∑ m, movesMass p m * (if good m then 1 else 0)) ≥ p ∧
      ∀ m, good m = true → ∀ x y, f (updateBits g m x) = f (updateBits g m y))
    (k : ℕ) (f : Row k → Bool) (hf : T k f) : shared p g k (differs f) ≤ (1-p)^k :=
  Ends.identity.backward_contraction (by linarith) hp hq g T stable kill k f hf

end GridBroadcasting
