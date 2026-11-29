module
public import Conjectures.GridBroadcasting.Variation
@[expose] public section

namespace GridBroadcasting
open Local

/-- An expectation of a product of independent, sitewise observables. -/
theorem product_moment {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (w f : ι → A → ℝ) :
    (∑ m : ι → A, (∏ j, w j (m j)) * (∏ j, f j (m j))) = ∏ j, ∑ a, w j a * f j a := by
  simp only [Fintype.prod_sum,Finset.prod_mul_distrib]

private theorem specialized_product {ι : Type*} [Fintype ι] [DecidableEq ι] (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (A B C : ℝ) :
    (∏ l, if l=i then A else if l=j then B else if l=k then C else 1) = A*B*C := by
  let S : Finset ι := {i,j,k}
  have hsubset : S ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsubset]
  · simp [S,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk,mul_assoc]
  · intro l _ h
    simp [S] at h
    simp [h.1,h.2.1,h.2.2]

/-- Direct three-coordinate marginal of a product distribution; the three
    site observables may be arbitrary functions of their respective local choices. -/
theorem three_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f g h : PairChoice → ℝ) :
    (∑ m : ι → PairChoice, (∏ l, pairMass p (m l)) * (f (m i) * g (m j) * h (m k))) =
    (∑ a, pairMass p a * f a) * (∑ a, pairMass p a * g a) * (∑ a, pairMass p a * h a) := by
  let F (l : ι) (a : PairChoice) := if l=i then f a else if l=j then g a else if l=k then h a else 1
  have pull (m : ι → PairChoice) : (∏ l, F l (m l)) = f (m i)*g (m j)*h (m k) := by
    convert specialized_product i j k hij hik hjk (f (m i)) (g (m j)) (h (m k)) using 2
    rename_i l hl
    by_cases hi : l=i <;> by_cases hj : l=j <;> by_cases hk : l=k <;> simp_all [F]
  simp_rw [← pull]
  rw [product_moment]
  convert specialized_product i j k hij hik hjk _ _ _ using 2
  rename_i l hl
  unfold F
  by_cases hi : l=i <;> by_cases hj : l=j <;> by_cases hk : l=k <;>
    simp_all only [↓reduceIte,mul_one,pair_mass_one]

def Ends.massAt (B : Ends) {k : ℕ} (p : ℝ) (r : Rule) (s : URow k) (j : Fin (k+2)) (y : Letter) :=
  ∑ m : PairChoice, pairMass p m * (if B.setStep r s j m = y then 1 else 0)

theorem Ends.massAt_interior (B : Ends) {k : ℕ} (p : ℝ) (r : Rule) (s : URow k) (j : Fin (k+2))
    (hj : 0 < j.val) (hk : j.val ≤ k) (y : Letter) :
    B.massAt p r s j y = outputProb r p (s ⟨j.val-1,by omega⟩).val (s ⟨j.val,by omega⟩).val y.val := by
  unfold massAt setStep
  simp only [show j.val ≠ 0 by omega,show j.val ≠ k+1 by omega,↓reduceDIte]
  apply ternary_kernel

/-- The three independently updated letters inside a window have the tensor-product
    law, even when adjacent sites consult a common old parent. -/
theorem Ends.window_moment (B : Ends) {k : ℕ} (p : ℝ) (r : Rule) (s : URow k) (i j l : Fin (k+2))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (W : ℕ → ℝ) :
    (∑ m, movesMass p m * W (tripleIndex (B.setStep r s i (m i)) (B.setStep r s j (m j)) (B.setStep r s l (m l)))) =
    ∑ a : Letter, ∑ b : Letter, ∑ c : Letter,
      B.massAt p r s i a * B.massAt p r s j b * B.massAt p r s l c * W (tripleIndex a b c) := by
  classical
  have ind (a b c : Letter) : W (tripleIndex a b c) =
      ∑ x : Letter, ∑ y : Letter, ∑ z : Letter,
        ((if a=x then (1:ℝ) else 0) * (if b=y then 1 else 0) * (if c=z then 1 else 0)) * W (tripleIndex x y z) := by
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  conv_lhs => arg 2; ext m; rw [ind]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [← mul_assoc (movesMass p _) _ (W _),← Finset.sum_mul]
  congr 1
  exact three_moment p i j l hij hil hjl (fun m => if B.setStep r s i m = a then 1 else 0)
    (fun m => if B.setStep r s j m = b then 1 else 0) (fun m => if B.setStep r s l m = c then 1 else 0)

end GridBroadcasting
