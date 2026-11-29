module
public import Conjectures.GridBroadcasting.Symmetry
public import Mathlib.Data.Nat.Multiplicity
@[expose] public section

namespace GridBroadcasting
open Filter Topology

def oddBit (n : ℕ) : Bool := n%2 == 1
def signal (k : ℕ) (j : Fin (k+1)) : Bool := oddBit (k.choose j.val)

def shift (k : ℕ) : Row k ≃ Row k where
  toFun x j := x j ^^ signal k j
  invFun x j := x j ^^ signal k j
  left_inv x := by funext j; change (x j ^^ signal k j ^^ signal k j) = x j; cases x j <;> cases signal k j <;> rfl
  right_inv x := by funext j; change (x j ^^ signal k j ^^ signal k j) = x j; cases x j <;> cases signal k j <;> rfl

theorem odd_add (a b : ℕ) : oddBit (a+b) = (oddBit a ^^ oddBit b) := by
  unfold oddBit
  rw [Nat.add_mod]
  have h (n : ℕ) : n%2=0 ∨ n%2=1 := by omega
  rcases h a with ha|ha <;> rcases h b with hb|hb <;> rw [ha,hb] <;> decide

@[simp] theorem signal_left (k : ℕ) : signal k 0 = true := by simp [signal,oddBit]
@[simp] theorem signal_right (k : ℕ) : signal k (Fin.last k) = true := by simp [signal,oddBit]

private theorem signal_rec {k : ℕ} (j : Fin (k+2)) (h₀ : j.val≠0) (hl : j.val≠k+1) :
    signal (k+1) j = (signal k ⟨j.val-1,by omega⟩ ^^ signal k ⟨j.val,by omega⟩) := by
  have hj := Nat.succ_pred_eq_of_pos (by omega : 0<j.val)
  unfold signal
  conv_lhs => rw [← hj,Nat.choose_succ_succ,odd_add]
  rw [hj]
  rfl

private theorem signal_dyadic {k m : ℕ} (hk : k=2^m) (j : Fin (k+1)) (h₀ : j.val≠0) (hl : j.val≠k) :
    signal k j = false := by
  subst k
  have h := Nat.prime_two.dvd_choose_pow (n := m) h₀ hl
  simp [signal,oddBit,Nat.mod_eq_zero_of_dvd h]

private theorem xor_interior (p : ℝ) (a b y : Bool) :
    interior p Bool.xor a b y =
      if (a ^^ b) = y then (1-p)^2+p^2 else 2*p*(1-p) := by
  cases a <;> cases b <;> cases y <;> norm_num [interior,wire,Fintype.sum_bool] <;> ring

theorem interior_covariant (p : ℝ) (a b l r y : Bool) :
    interior p Bool.xor (a ^^ l) (b ^^ r) (y ^^ (l ^^ r)) = interior p Bool.xor a b y := by
  simp only [xor_interior]
  cases a <;> cases b <;> cases l <;> cases r <;> cases y <;> rfl

theorem site_covariant {k : ℕ} (p : ℝ) (x : Row k) (j : Fin (k+2)) (y : Bool) :
    site p Bool.xor (shift k x) j (y ^^ signal (k+1) j) = site p Bool.xor x j y := by
  unfold site
  split
  · rename_i h
    have hj : j=0 := Fin.ext h
    subst j
    simp [shift,signal_left,wire_not]
  · split
    · rename_i h
      have hj : j=Fin.last (k+1) := Fin.ext h
      subst j
      simp [shift,wire_not]
    · rename_i hl
      rw [signal_rec j (by assumption) hl]
      apply interior_covariant

theorem trans_shift (p : ℝ) {k : ℕ} (x : Row k) (y : Row (k+1)) :
    transition p Bool.xor (shift k x) (shift _ y) = transition p Bool.xor x y := by
  exact Finset.prod_congr rfl fun j _ => site_covariant p x j (y j)

theorem law_shift (p : ℝ) (b : Bool) (k : ℕ) (x : Row k) :
    law p Bool.xor (!b) k (shift k x) = law p Bool.xor b k x := by
  induction k with
  | zero => simp [law,shift]
  | succ k ih =>
    simp only [law]
    rw [← Equiv.sum_comp (shift k)]
    apply Finset.sum_congr rfl; intro s _
    rw [ih,trans_shift]

noncomputable def delta (p : ℝ) (g : Gate) (k : ℕ) (x : Row k) : ℝ := law p g true k x - law p g false k x

theorem delta_shift (p : ℝ) (k : ℕ) (x : Row k) : delta p Bool.xor k (shift k x) = -delta p Bool.xor k x := by
  have h := law_shift p true k x
  have h' := law_shift p false k x
  simp only [Bool.not_true,Bool.not_false] at h h'
  simp only [delta,h,h']; ring

theorem delta_step (p : ℝ) (g : Gate) (k : ℕ) (y : Row (k+1)) :
    delta p g (k+1) y = ∑ x : Row k, delta p g k x * transition p g x y := by
  simp only [delta,law,sub_mul,Finset.sum_sub_distrib]

theorem site_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (g : Gate) {k : ℕ} (x : Row k)
    (j : Fin (k+2)) (y : Bool) : 0 ≤ site p g x j y := by
  have hw := wire_nonneg hp hq
  unfold site; split <;> (try split) <;> first
    | apply hw
    | apply Finset.sum_nonneg; intro u _; apply Finset.sum_nonneg; intro v _
      exact mul_nonneg (mul_nonneg (hw _ _) (hw _ _)) (by split <;> norm_num)

private theorem dyadic_domination {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) {k m : ℕ} (hk : k+1=2^m)
    (x : Row k) (y : Row (k+1)) :
    p^2 * transition p Bool.xor (shift k x) y ≤ transition p Bool.xor x y := by
  let c := fun j : Fin (k+2) => if j=0 then p else if j=Fin.last (k+1) then p else 1
  have prod_c : (∏ j, c j) = p^2 := by
    simp [c,Fin.prod_univ_succ,pow_two]
  have hb (a b d : Bool) : p*wire p b d ≤ wire p a d := by
    have hle : wire p b d ≤ 1 := by unfold wire; split <;> linarith
    have hge : p ≤ wire p a d := by unfold wire; split <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left hle hp]
  rw [← prod_c]
  unfold transition
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro j _; apply mul_nonneg _ (site_nonneg hp (by linarith) ..)
    dsimp [c]; split <;> (try split) <;> linarith
  · intro j _
    by_cases h₀ : j=0
    · subst j; simp [c,site]; apply hb
    by_cases hl : j=Fin.last (k+1)
    · subst j; simp [c,site]; apply hb
    have h₁ : j.val≠0 := fun e => h₀ (Fin.ext e)
    have h₂ : j.val≠k+1 := fun e => hl (Fin.ext e)
    simpa [c,h₀,hl,signal_dyadic hk j h₁ h₂] using (site_covariant p x j (y j)).le

/-- Any nonnegative subkernel transporting the signed law bounds its new variation
    by its row mass times the old variation. -/
theorem contract_l1 {X Y : Type*} [Fintype X] [Fintype Y]
    (s : X → ℝ) (t : Y → ℝ) (a : ℝ) (K : X → Y → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (mass : ∀ x, ∑ y, K x y = a)
    (transport : ∀ y, t y = ∑ x, s x * K x y) :
    (∑ y, |t y|)/2 ≤ a*((∑ x, |s x|)/2) := by
  have pt (y : Y) : |t y| ≤ ∑ x, |s x| * K x y := by
    rw [transport]
    simpa only [abs_mul,abs_of_nonneg (hK _ _)] using
      (Finset.abs_sum_le_sum_abs (fun x => s x * K x y) Finset.univ)
  have h' := Finset.sum_le_sum (s := Finset.univ) fun y _ => pt y
  rw [Finset.sum_comm (f := fun y x => |s x| * K x y)] at h'
  simp_rw [← Finset.mul_sum,mass,← Finset.sum_mul] at h'
  change (∑ y, |t y|)/2 ≤ a*((∑ x, |s x|)/2)
  linarith

theorem tv_antitone {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (g : Gate) : Antitone (tv p g) := by
  apply antitone_nat_of_succ_le
  intro k
  simpa only [one_mul,tv,delta] using contract_l1 (delta p g k) (delta p g (k+1)) 1 (transition p g)
    (fun x y => Finset.prod_nonneg fun j _ => site_nonneg hp hq g x j (y j))
    (transition_mass p g) (delta_step p g k)

/-- The part of a transition kernel symmetric under the source shift cancels
    on an antisymmetric signed input law. -/
theorem contract_shift_l1 {X Y : Type*} [Fintype X] [Fintype Y]
    (s : X → ℝ) (t : Y → ℝ) (K : X → Y → ℝ) (e : X ≃ X) {q : ℝ}
    (hq : q ≤ 1) (invol : ∀ x, e (e x) = x) (anti : ∀ x, s (e x) = -s x)
    (hn : ∀ x y, 0 ≤ K x y) (mass : ∀ x, ∑ y, K x y = 1)
    (dom : ∀ x y, q*K (e x) y ≤ K x y) (step : ∀ y, t y = ∑ x, s x*K x y) :
    (∑ y, |t y|)/2 ≤ (1-q)*((∑ x, |s x|)/2) := by
  let R := fun x y => K x y - (q/2)*(K x y + K (e x) y)
  apply contract_l1 s t (1-q) R
  · intro x y
    dsimp only [R]
    nlinarith [dom x y,mul_nonneg (sub_nonneg.mpr hq) (hn x y)]
  · intro x
    simp only [R,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,mass]
    ring
  · intro y
    have cancel : (∑ x, s x*K (e x) y) = -(∑ x, s x*K x y) := by
      rw [← Equiv.sum_comp e]
      simp only [invol,anti,neg_mul,Finset.sum_neg_distrib]
    rw [step]
    change (∑ x, s x*K x y) = ∑ x, s x*(K x y - (q/2)*(K x y+K (e x) y))
    have exchange (x : X) : s x*(K x y - (q/2)*(K x y+K (e x) y)) =
        s x*K x y - (q/2)*(s x*K x y + s x*K (e x) y) := by ring
    simp only [exchange,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,cancel,
      add_neg_cancel,mul_zero,sub_zero]

theorem dyadic_contraction {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) {k m : ℕ} (hk : k+1=2^m) :
    tv p Bool.xor (k+1) ≤ (1-p^2)*tv p Bool.xor k :=
  contract_shift_l1 (delta p Bool.xor k) (delta p Bool.xor (k+1)) (transition p Bool.xor)
    (shift k) (by nlinarith) (fun x => (shift k).left_inv x) (delta_shift p k)
    (fun x y => Finset.prod_nonneg fun j _ => site_nonneg hp (by linarith) _ x j (y j))
    (transition_mass p Bool.xor) (dyadic_domination hp hq hk) (delta_step p Bool.xor k)

theorem xor_forgets {p : ℝ} (hp : 0 < p) (hq : p < 1/2) : Tendsto (tv p Bool.xor) atTop (𝓝 0) := by
  let ρ := 1-p^2
  have hr : 0 ≤ ρ := by dsimp [ρ]; nlinarith
  have hlt : ρ < 1 := by dsimp [ρ]; nlinarith [mul_pos hp hp]
  have ha := tv_antitone hp.le (by linarith : p ≤ 1) Bool.xor
  have hd (n : ℕ) : tv p Bool.xor (2^n) ≤ ρ^n := by
    induction n with
    | zero => simpa [tv_zero_depth] using (ha (show 0 ≤ 2^0 by omega) : tv p Bool.xor (2^0) ≤ tv p Bool.xor 0)
    | succ n ih =>
      let k := 2^(n+1)-1
      have hk : k+1 = 2^(n+1) := by dsimp [k]; have := Nat.two_pow_pos (n+1); omega
      have hsub : 2^n ≤ k := by dsimp [k]; rw [pow_succ]; have := Nat.two_pow_pos n; omega
      rw [← hk,pow_succ' ρ]
      exact (dyadic_contraction hp.le hq.le hk).trans
        (mul_le_mul_of_nonneg_left ((ha hsub).trans ih) hr)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε he
  obtain ⟨N,hN⟩ := hlim ε he
  refine ⟨2^N,fun k hk => ?_⟩
  have nonneg (k : ℕ) : 0 ≤ tv p Bool.xor k := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  simpa [Real.dist_eq,abs_of_nonneg (nonneg k)] using
    ((ha hk).trans (hd N)).trans_lt (by simpa [Real.dist_eq,abs_of_nonneg (pow_nonneg hr N),abs_of_nonneg hr] using hN N (le_refl _))

end GridBroadcasting
