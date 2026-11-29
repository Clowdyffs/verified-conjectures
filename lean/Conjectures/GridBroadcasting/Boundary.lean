module
public import Conjectures.GridBroadcasting.Moments
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace GridBroadcasting
open Local

def fringe (k : ℕ) (j : Fin (k+1)) : Prop := j.val < 4 ∨ k+1 ≤ j.val+4
def Good {k : ℕ} (x : URow k) : Prop := ∀ j, fringe k j → (x j).val ≠ 2
instance {k : ℕ} (x : URow k) : Decidable (Good x) := by unfold Good fringe; infer_instance

theorem setAfter_known {s : Letter} (hs : s.val ≠ 2) (m : Letter) : (setAfter s m).val ≠ 2 := by
  unfold setAfter; split <;> assumption

theorem setGate_known : ∀ (r : Rule) (a b : Letter),
    a.val ≠ 2 → b.val ≠ 2 → (setGate r a b).val ≠ 2 := by
  intro r; cases r <;> decide

theorem Ends.good_persists (B : Ends) (r : Rule) {k : ℕ} (s : URow k) (hs : Good s) (m : Fin (k+2) → PairChoice) :
    Good (fun j => B.setStep r s j (m j)) := by
  intro j hj
  change (B.setStep r s j (m j)).val ≠ 2
  unfold fringe at hj
  unfold setStep
  split
  · apply unary_known; apply setAfter_known; exact hs 0 (Or.inl (by simp))
  · split
    · apply unary_known; apply setAfter_known; exact hs (Fin.last k) (Or.inr (by simp))
    · apply setGate_known _ _ _ <;> apply setAfter_known <;> apply hs <;>
        unfold fringe <;> dsimp only <;> omega

def strip (k : ℕ) : Finset (Fin (k+1)) :=
  (Finset.univ.image fun i : Fin 4 => (⟨i.val%(k+1),Nat.mod_lt _ (by omega)⟩ : Fin (k+1))) ∪
  (Finset.univ.image fun i : Fin 4 => (⟨k-i.val,by omega⟩ : Fin (k+1)))

theorem fringe_mem {k : ℕ} (j : Fin (k+1)) (hj : fringe k j) : j ∈ strip k := by
  rcases hj with hj|hj
  · apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨⟨j.val,hj⟩,Finset.mem_univ _,Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨⟨k-j.val,by omega⟩,Finset.mem_univ _,Fin.ext (by dsimp; omega)⟩

theorem strip_card (k : ℕ) : (strip k).card ≤ 8 := by
  unfold strip
  apply (Finset.card_union_le _ _).trans
  simpa using Nat.add_le_add (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin 4 =>
    (⟨i.val%(k+1),Nat.mod_lt _ (by omega)⟩ : Fin (k+1))))
    (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin 4 => (⟨k-i.val,by omega⟩ : Fin (k+1))))

def resetEvent {k : ℕ} (m : Fin (k+2) → PairChoice) : Prop :=
  ∀ j ∈ strip (k+1), m j = (0,0)
instance {k : ℕ} (m : Fin (k+2) → PairChoice) : Decidable (resetEvent m) := by
  unfold resetEvent; infer_instance

theorem Ends.reset_good (B : Ends) (r : Rule) {k : ℕ} (s : URow k) (m : Fin (k+2) → PairChoice)
    (h : resetEvent m) : Good (fun j => B.setStep r s j (m j)) := by
  intro j hj
  change (B.setStep r s j (m j)).val ≠ 2
  rw [h j (fringe_mem j hj)]
  unfold setStep
  split <;> (try split) <;> simp only [setAfter,Fin.val_zero,show (0:ℕ) ≠ 2 by decide,↓reduceIte] <;>
    first | exact unary_known _ 0 (by decide) | simp [setGate]

theorem reset_probability (p : ℝ) (k : ℕ) :
    (∑ m : Fin (k+2) → PairChoice, movesMass p m * (if resetEvent m then 1 else 0)) =
      (p*p)^(strip (k+1)).card := by
  classical
  let F := fun (j : Fin (k+2)) (a : PairChoice) => if j ∈ strip (k+1) then
    (if a = (0,0) then (1:ℝ) else 0) else 1
  have row (m : Fin (k+2) → PairChoice) : (if resetEvent m then (1:ℝ) else 0) = ∏ j, F j (m j) := by
    unfold F
    rw [Fintype.prod_ite_mem,Finset.prod_boole]
    by_cases h : resetEvent m <;> simp_all [resetEvent]
  simp_rw [row]
  unfold movesMass
  rw [product_moment]
  have factor (j : Fin (k+2)) : (∑ a, pairMass p a * F j a) = if j ∈ strip (k+1) then p*p else 1 := by
    by_cases h : j ∈ strip (k+1)
    · simp [F,h,mul_ite,pairMass,actionMass]
    · simpa only [F,h,↓reduceIte,mul_one] using pair_mass_one p
  simp_rw [factor]
  rw [Fintype.prod_ite_mem,Finset.prod_const]

end GridBroadcasting
