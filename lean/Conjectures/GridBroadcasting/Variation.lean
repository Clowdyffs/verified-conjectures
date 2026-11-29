module
public import Conjectures.GridBroadcasting.Coupling
public import Conjectures.GridBroadcasting.Extinction
@[expose] public section
namespace GridBroadcasting
open Filter Topology Local

def alive {k : ℕ} (s : URow k) : ℝ := if ∃ j, (s j).val = 2 then 1 else 0

theorem Ends.expect_sub (B : Ends) (p : ℝ) (r : Rule) (k : ℕ) (f g : CoupledRow k → ℝ) :
    B.expectation p r k (fun s => f s - g s) = B.expectation p r k f - B.expectation p r k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [expectation,mul_sub,Finset.sum_sub_distrib,ih]

theorem Ends.expect_abs (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (r : Rule) (k : ℕ)
    (f : CoupledRow k → ℝ) : |B.expectation p r k f| ≤ B.expectation p r k (fun s => |f s|) := by
  apply abs_le.mpr
  refine ⟨?_,B.expect_mono hp hq r (fun s => le_abs_self (f s))⟩
  have h := B.expect_mono hp hq r (fun s => neg_le_abs (f s))
  have he := B.expect_smul p r k (-1) f
  simp only [neg_one_mul] at he
  rw [he] at h
  linarith

private theorem delta_l1 {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (∑ y : α, |(if b=y then (1:ℝ) else 0) - (if a=y then 1 else 0)|) =
      (if a=b then 0 else 2) := by
  by_cases h : a=b
  · subst b; simp
  · have e (y : α) : |(if b=y then (1:ℝ) else 0) - (if a=y then 1 else 0)| =
          (if b=y then 1 else 0) + (if a=y then 1 else 0) := by
      by_cases hy : b=y <;> by_cases hx : a=y <;> simp_all
    norm_num [e,Finset.sum_add_distrib,h]

theorem Ends.tv_le_survival (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (r : Rule) (k : ℕ) :
    B.tv p (gateOf r) k ≤ B.expectation p r k (fun s => alive s.env) := by
  let d := fun (y : Row k) (s : CoupledRow k) =>
    (if sampleBit s true = y then (1:ℝ) else 0) - (if sampleBit s false = y then 1 else 0)
  have e (y : Row k) : B.law p (gateOf r) true k y - B.law p (gateOf r) false k y =
      B.expectation p r k (d y) := by
    rw [← bit_marginal,← bit_marginal,← expect_sub]
  have hsum : (∑ y, |B.expectation p r k (d y)|) ≤
      B.expectation p r k (fun s => ∑ y, |d y s|) := by
    rw [expect_sum]; exact Finset.sum_le_sum fun y _ => B.expect_abs hp hq r k (d y)
  have point (s : CoupledRow k) : (∑ y, |d y s|) ≤ 2 * alive s.env := by
    simp only [d,sampleBit,Bool.false_eq_true,↓reduceIte,delta_l1]
    by_cases hn : ∃ i, (s.env i).val = 2
    · simp only [alive,hn,↓reduceIte]; split <;> norm_num
    ·
      have heq : s.zero = s.one := by
        funext i
        have hr : (s.env i).val ≠ 2 := fun h => hn ⟨i,h⟩
        exact ((s.zeroMem i).resolve_left hr).trans ((s.oneMem i).resolve_left hr).symm
      simp [heq,alive,hn]
  have h := hsum.trans (B.expect_mono hp hq r point)
  rw [expect_smul] at h
  simpa only [tv,e,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm] using h

theorem Ends.gate_limit_of_survival (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (r : Rule)
    (h : Tendsto (fun k => B.expectation p r k (fun s => alive s.env)) atTop (𝓝 0)) :
    Tendsto (B.tv p (gateOf r)) atTop (𝓝 0) := by
  apply squeeze_zero (fun k => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)) (fun k => B.tv_le_survival hp hq r k) h

end GridBroadcasting
