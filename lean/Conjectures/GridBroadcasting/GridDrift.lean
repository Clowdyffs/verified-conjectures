module
public import Conjectures.GridBroadcasting.Boundary
@[expose] public section
namespace GridBroadcasting
open Local

def total {k : ℕ} (W : ℕ → ℝ) (s : URow k) : ℝ := ∑ i, W (window3 s i)

def predicted (r : Rule) (p : ℝ) (W : ℕ → ℝ) (s : ℕ) : ℝ :=
  ((List.range 27).map fun t => kernel r p s t * W t).sum

private theorem unpack (f : ℕ → ℝ) : (∑ a : Letter, ∑ b : Letter, ∑ c : Letter, f (tripleIndex a b c)) =
    ((List.range 27).map f).sum := by
  simp only [sum_three,tripleIndex]
  norm_num [List.range_succ,List.sum_append]
  <;> ring

private theorem Ends.massAt_between (B : Ends) {k : ℕ} (p : ℝ) (r : Rule) (s : URow k)
    (i j : Fin (k+1)) (l : Fin (k+2)) (h₁ : i.val+1=l.val) (h₂ : j.val=l.val) (y : Letter) :
    B.massAt p r s l y = outputProb r p (s i).val (s j).val y.val := by
  rw [B.massAt_interior p r s l (by omega) (by omega)]
  have e₁ : (⟨l.val-1,by omega⟩ : Fin (k+1)) = i := Fin.ext (by dsimp; omega)
  have e₂ : (⟨l.val,by omega⟩ : Fin (k+1)) = j := Fin.ext h₂.symm
  rw [e₁,e₂]

private theorem predicted_quad (r : Rule) (p : ℝ) (W : ℕ → ℝ) (a b c d : Letter) :
    predicted r p W (quadIndex a b c d) =
      ∑ x : Letter, ∑ y : Letter, ∑ z : Letter,
        outputProb r p a.val b.val x.val * outputProb r p b.val c.val y.val *
        outputProb r p c.val d.val z.val * W (tripleIndex x y z) := by
  unfold predicted
  rw [← unpack]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  have digits : (quadIndex a b c d / 27 = a.val) ∧ (quadIndex a b c d / 9 % 3 = b.val) ∧
      (quadIndex a b c d / 3 % 3 = c.val) ∧ (quadIndex a b c d % 3 = d.val) ∧
      tripleIndex x y z / 9 = x.val ∧ tripleIndex x y z / 3 % 3 = y.val ∧ tripleIndex x y z % 3 = z.val := by
    unfold quadIndex tripleIndex; omega
  rcases digits with ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩
  simp only [kernel,e₁,e₂,e₃,e₄,e₅,e₆,e₇]

private theorem known_weight (W : ℕ → ℝ) (hw : ∀ t < 27, KnownTriple t → W t = 0)
    (a b c : Letter) (ha : a.val ≠ 2) (hb : b.val ≠ 2) (hc : c.val ≠ 2) : W (tripleIndex a b c) = 0 := by
  apply hw <;> unfold tripleIndex <;> (try unfold KnownTriple) <;> omega

private theorem known_prob (r : Rule) (p : ℝ) (a b y : Letter)
    (ha : a.val ≠ 2) (hb : b.val ≠ 2) (hy : y.val = 2) : outputProb r p a.val b.val y.val = 0 := by
  simp [outputProb,bound,ha,hb,hy]

private theorem known_prediction (r : Rule) (p : ℝ) (W : ℕ → ℝ) (hw : ∀ t < 27, KnownTriple t → W t = 0)
    (a b c d : Letter) (ha : a.val ≠ 2) (hb : b.val ≠ 2) (hc : c.val ≠ 2) (hd : d.val ≠ 2) :
    predicted r p W (quadIndex a b c d) = 0 := by
  rw [predicted_quad]
  apply Finset.sum_eq_zero; intro x _
  apply Finset.sum_eq_zero; intro y _
  apply Finset.sum_eq_zero; intro z _
  by_cases hx : x.val=2
  · rw [known_prob r p a b x ha hb hx]; ring
  by_cases hy : y.val=2
  · rw [known_prob r p b c y hb hc hy]; ring
  by_cases hz : z.val=2
  · rw [known_prob r p c d z hc hd hz]; ring
  rw [known_weight W hw x y z hx hy hz]; ring

private theorem Ends.bulk_moment (B : Ends) (r : Rule) (p : ℝ) (W : ℕ → ℝ) {k : ℕ} (s : URow k)
    (i : Fin (k+1)) (hi : i.val+3 < k+1) :
    (∑ m, movesMass p m * W (window3 (fun j => B.setStep r s j (m j)) i.succ)) =
      predicted r p W (window4 s i) := by
  have a : (i+1).val = i.val+1 := Fin.val_add_one_of_lt' (by omega)
  have b : ((i+1)+1).val = i.val+2 := by rw [Fin.val_add_one_of_lt' (by omega),a]
  have c : (((i+1)+1)+1).val = i.val+3 := by rw [Fin.val_add_one_of_lt' (by omega),b]
  have u : i.succ.val = i.val+1 := rfl
  have v : (i.succ+1).val = i.val+2 := by rw [Fin.val_add_one_of_lt' (by omega),u]
  have w : ((i.succ+1)+1).val = i.val+3 := by rw [Fin.val_add_one_of_lt' (by omega),v]
  unfold window3 window4
  have uv : i.succ ≠ i.succ+1 := fun he => by have eq := congrArg Fin.val he; rw [u,v] at eq; omega
  have uw : i.succ ≠ (i.succ+1)+1 := fun he => by have eq := congrArg Fin.val he; rw [u,w] at eq; omega
  have vw : i.succ+1 ≠ (i.succ+1)+1 := fun he => by have eq := congrArg Fin.val he; rw [v,w] at eq; omega
  rw [B.window_moment p r s i.succ (i.succ+1) ((i.succ+1)+1) uv uw vw,predicted_quad]
  simp_rw [B.massAt_between p r s i (i+1) i.succ rfl (a.trans u.symm),
    B.massAt_between p r s (i+1) ((i+1)+1) (i.succ+1) (by rw [a,v]) (b.trans v.symm),
    B.massAt_between p r s ((i+1)+1) (((i+1)+1)+1) ((i.succ+1)+1) (by rw [b,w]) (c.trans w.symm)]

private theorem Ends.end_moment (B : Ends) (r : Rule) (p : ℝ) (W : ℕ → ℝ) (hw : ∀ t < 27, KnownTriple t → W t = 0)
    {k : ℕ} (s : URow k) (good : Good s) (i : Fin (k+1)) (hi : k+1 ≤ i.val+3) :
    (∑ m, movesMass p m * W (window3 (fun j => B.setStep r s j (m j)) i.succ)) =
      predicted r p W (window4 s i) := by
  have rhs : predicted r p W (window4 s i) = 0 := by
    apply known_prediction r p W hw <;> apply good <;>
      simp only [fringe,Fin.val_add_one,Fin.ext_iff,Fin.val_last] <;> (try split_ifs) <;> omega
  rw [rhs]
  apply Finset.sum_eq_zero; intro m _
  have h : W (window3 (fun j => B.setStep r s j (m j)) i.succ) = 0 := by
    apply known_weight W hw <;> apply B.good_persists r s good m <;>
      simp only [fringe,Fin.val_add_one,Fin.ext_iff,Fin.val_last,Fin.val_succ] <;> (try split_ifs) <;> omega
  rw [h,mul_zero]

theorem Ends.good_expected_total (B : Ends) (r : Rule) (p : ℝ) (W : ℕ → ℝ) (hw : ∀ t < 27, KnownTriple t → W t = 0)
    {k : ℕ} (s : URow k) (good : Good s) :
    (∑ m, movesMass p m * total W (fun j => B.setStep r s j (m j))) =
      ∑ i, predicted r p W (window4 s i) := by
  unfold total
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Fin.sum_univ_succ]
  have first (m : Fin (k+2) → PairChoice) : W (window3 (fun j => B.setStep r s j (m j)) 0) = 0 := by
    apply known_weight W hw <;> apply B.good_persists r s good m <;>
      simp only [fringe,Fin.val_add_one,Fin.ext_iff,Fin.val_last,Fin.val_zero] <;> (try split_ifs) <;> omega
  simp only [first,mul_zero,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val+3 < k+1
  · exact B.bulk_moment r p W s i hi
  · exact B.end_moment r p W hw s good i (by omega)

end GridBroadcasting
