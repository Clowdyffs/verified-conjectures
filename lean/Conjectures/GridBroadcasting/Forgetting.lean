module
public import Conjectures.GridBroadcasting.GridDrift
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section
namespace GridBroadcasting
open Local Filter Topology

def bad {k : ℕ} (s : URow k) : ℝ := if Good s then 0 else 1

private theorem Ends.bad_step (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (r : Rule) {k : ℕ} (s : URow k) :
    (∑ m, movesMass p m * bad (fun j => B.setStep r s j (m j))) ≤ (1-(p*p)^8) * bad s := by
  by_cases h : Good s
  · simp [bad,h,B.good_persists r s h]
  have hprob : (p*p)^8 ≤ (p*p)^(strip (k+1)).card :=
    pow_le_pow_of_le_one (mul_nonneg hp hp) (by nlinarith) (strip_card _)
  have ind (m : Fin (k+2) → PairChoice) :
      bad (fun j => B.setStep r s j (m j)) ≤ 1 - (if resetEvent m then (1:ℝ) else 0) := by
    by_cases hm : resetEvent m
    · simp [bad,hm,B.reset_good r s m hm]
    · simp only [hm,↓reduceIte,sub_zero,bad]; split <;> norm_num
  calc
    _ ≤ ∑ m, movesMass p m * (1 - (if resetEvent m then (1:ℝ) else 0)) :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (ind m) (moves_mass_nonneg hp hq m)
    _ = 1 - (p*p)^(strip (k+1)).card := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,moves_mass_one,reset_probability]
    _ ≤ _ := by simp only [bad,h,↓reduceIte,mul_one]; linarith

private theorem Ends.bad_rate (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (r : Rule) (k : ℕ) :
    B.expectation p r k (fun s => bad s.env) ≤ (1-(p*p)^8)^k := by
  have hr : 0 ≤ 1-(p*p)^8 := by
    have h := pow_le_one₀ (mul_nonneg hp hp) (by nlinarith : p*p ≤ 1) (n := 8)
    linarith
  induction k with
  | zero => simp only [expectation,pow_zero,bad]; split <;> norm_num
  | succ k ih =>
    calc
      _ ≤ B.expectation p r k (fun s => (1-(p*p)^8) * bad s.env) :=
        B.expect_mono hp hq r fun s => B.bad_step hp hq r s.env
      _ ≤ _ := by rw [expect_smul,pow_succ' _ k]; exact mul_le_mul_of_nonneg_left ih hr

theorem Ends.expect_add (B : Ends) (p : ℝ) (r : Rule) (k : ℕ) (f g : CoupledRow k → ℝ) :
    B.expectation p r k (fun s => f s + g s) = B.expectation p r k f + B.expectation p r k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [expectation,mul_add,Finset.sum_add_distrib,ih]

private theorem mass_summable {U V : ℕ → ℝ} {ε A ρ : ℝ} (he : 0 < ε)
    (hA : 0 ≤ A) (hr : 0 ≤ ρ) (hr' : ρ < 1) (hU : ∀ k, 0 ≤ U k) (hV : ∀ k, 0 ≤ V k)
    (hstep : ∀ k, V (k+1) + ε*U k ≤ V k + A*((k:ℝ)+2)*ρ^k) : Summable U := by
  let E := fun k : ℕ => A*((k:ℝ)+2)*ρ^k
  have hnorm : ‖ρ‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr'
  have hg := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
  have hg' := summable_geometric_of_lt_one hr hr'
  have heSum : Summable E := by
    convert ((hg.add (hg'.mul_left 2)).mul_left A) using 1
    funext n
    simp [E]; ring
  have hePos (n : ℕ) : 0 ≤ E n := by dsimp [E]; positivity
  have partialS (k : ℕ) :
      V k + ε*(∑ j ∈ Finset.range k, U j) ≤ V 0 + ∑ j ∈ Finset.range k, E j := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ,mul_add]
      have h : V (k+1)+ε*U k ≤ V k + E k := hstep k
      linarith
  apply summable_of_sum_range_le hU (c := (V 0 + ∑' j, E j)/ε)
  intro k
  apply (le_div_iff₀ he).mpr
  have h := heSum.sum_le_tsum (Finset.range k) (fun i _ => hePos i)
  nlinarith [partialS k,hV k]

private theorem alive_le_cost {k : ℕ} (s : URow k) {ε : ℝ} (he : 0 < ε) :
    ε*alive s ≤ ∑ i, (if (s i).val=2 then ε else 0) := by
  by_cases h : ∃ j, (s j).val=2
  · obtain ⟨i,hi⟩ := h
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => if (s j).val=2 then ε else 0) (fun j _ => by split <;> linarith) (Finset.mem_univ i)
    simpa [alive,hi,show ∃ j, (s j).val=2 from ⟨i,hi⟩] using h
  · simp [alive,h,show ∀ i, (s i).val ≠ 2 from fun i e => h ⟨i,e⟩]

/-- The complete two remaining gate classes in the actual growing grid: conditional
    row laws in Statement.lean with arbitrary fixed unary maps after boundary noise. -/
theorem Ends.rule_forgets (B : Ends) (r : Rule) {p : ℝ} (hp : 0 < p) (hq : p < 1/2) :
    Tendsto (B.tv p (gateOf r)) atTop (𝓝 0) := by
  obtain ⟨W,C,ε,hC,he,hknown,hw⟩ := cyclic_potential r hp hq
  let A := ∑ t : Fin 27, |W t.val|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have budget {k : ℕ} (s : URow k) : 0 ≤ total W s := by
    exact (Finset.sum_nonneg (fun i _ => by split <;> linarith)).trans (hw s).1
  have upper {k : ℕ} (s : URow k) : total W s ≤ (k+1:ℝ)*A := by
    have h (i : Fin (k+1)) : W (window3 s i) ≤ A := by
      have ht : window3 s i < 27 := by unfold window3 tripleIndex; omega
      exact (le_abs_self _).trans (Finset.single_le_sum
        (f := fun t : Fin 27 => |W t.val|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨_,ht⟩))
    simpa only [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_one] using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  let K := A+ε
  have hK : 0 ≤ K := add_nonneg hA he.le
  have step {k : ℕ} (s : CoupledRow k) :
      (∑ m, movesMass p m * total W (B.advance r s m).env) + ε * alive s.env ≤
      total W s.env + (K*((k:ℝ)+2)) * bad s.env := by
    by_cases good : Good s.env
    · simp only [bad,good,↓reduceIte,mul_zero,add_zero]
      rw [show (∑ m, movesMass p m * total W (B.advance r s m).env) =
          ∑ i, predicted r p W (window4 s.env i) from B.good_expected_total r p W hknown _ good]
      exact (add_le_add_right (alive_le_cost s.env he) _).trans (hw s.env).2
    · have hupper (m : Fin (k+2) → PairChoice) : total W (B.advance r s m).env ≤ ((k:ℝ)+2)*A := by
        convert upper (B.advance r s m).env using 1 <;> push_cast <;> ring
      have hs := Finset.sum_le_sum (s := Finset.univ) fun m _ =>
        mul_le_mul_of_nonneg_left (hupper m) (moves_mass_nonneg hp.le hq.le m)
      rw [← Finset.sum_mul,moves_mass_one,one_mul] at hs
      have ha : alive s.env ≤ 1 := by unfold alive; split <;> norm_num
      have hcost := mul_le_mul_of_nonneg_left ha he.le
      simp only [bad,good,↓reduceIte,mul_one]
      dsimp [K]
      nlinarith [budget s.env, mul_nonneg he.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  let U := fun k => B.expectation p r k (fun s => alive s.env)
  let V := fun k => B.expectation p r k (fun s => total W s.env)
  let ρ := 1-(p*p)^8
  have hu (k : ℕ) : 0 ≤ U k := by
    rw [← B.expect_const p r k 0]; apply B.expect_mono hp.le hq.le
    intro s; unfold alive; split <;> norm_num
  have hv (k : ℕ) : 0 ≤ V k := by
    rw [← B.expect_const p r k 0]; exact B.expect_mono hp.le hq.le r (fun s => budget s.env)
  have hr : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ (mul_nonneg hp.le hp.le) (by nlinarith) (n := 8))
  have hr' : ρ < 1 := sub_lt_self _ (pow_pos (mul_pos hp hp) _)
  have hstep (k : ℕ) : V (k+1) + ε*U k ≤ V k + K*((k:ℝ)+2)*ρ^k := by
    have h := B.expect_mono hp.le hq.le r (@step k)
    simp only [expect_add,expect_smul] at h
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (B.bad_rate hp.le hq.le r k)
      (mul_nonneg hK (by positivity))) _)
  exact B.gate_limit_of_survival hp.le hq.le r
    (mass_summable he hK hr hr' hu hv hstep).tendsto_atTop_zero

theorem rule_forgets (r : Rule) {p : ℝ} (hp : 0 < p) (hq : p < 1/2) :
    Tendsto (tv p (gateOf r)) atTop (𝓝 0) := by
  simpa only [Ends.tv_identity] using Ends.identity.rule_forgets r hp hq

theorem nand_conjecture : NandConjecture := fun _ hp hq => rule_forgets .nand hp hq

end GridBroadcasting
