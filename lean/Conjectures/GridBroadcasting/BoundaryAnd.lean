module
public import Conjectures.GridBroadcasting.Canalizing
@[expose] public section
namespace GridBroadcasting
open Filter Topology Local

/-- Interior requirements are positive literals. The two boundary bits can
    enter through an arbitrary joint predicate (in particular as negations). -/
def BoundaryConjunction {k : ℕ} (f : Row k → Bool) : Prop :=
  ∃ (E : Bool → Bool → Prop) (S : Fin (k+1) → Prop), ∀ x,
    f x = true ↔ E (x 0) (x (Fin.last k)) ∧ ∀ j, S j → x j = true

private theorem of_conjunction {k : ℕ} {f : Row k → Bool} (h : IsConjunction f) :
    BoundaryConjunction f := by
  obtain ⟨P,S,H⟩ := h
  exact ⟨fun _ _ => P,S,H⟩

private theorem coordinate_test {k : ℕ} (i : Fin (k+1)) : BoundaryConjunction (fun x : Row k => x i) :=
  ⟨fun _ _ => True,(· = i),fun _ => by simp⟩

@[simp] theorem Ends.update_left (B : Ends) (g : Gate) {k : ℕ} (m : Fin (k+2) → PairChoice) (x : Row k) :
    B.updateBits g m x 0 = B.left (bitAfter (x 0) (m 0).2) := by simp [Ends.updateBits,Ends.bitStep]

@[simp] theorem Ends.update_right (B : Ends) (g : Gate) {k : ℕ} (m : Fin (k+2) → PairChoice) (x : Row k) :
    B.updateBits g m x (Fin.last (k+1)) = B.right (bitAfter (x (Fin.last k)) (m (Fin.last (k+1))).1) := by
  simp [Ends.updateBits,Ends.bitStep]

private theorem Ends.step_conjunction (B : Ends) {k : ℕ} (m : Fin (k+2) → PairChoice) (j : Fin (k+2)) :
    BoundaryConjunction (fun x => B.updateBits Bool.and m x j) := by
  by_cases hl : j = 0
  · subst j
    exact ⟨fun a _ => B.left (bitAfter a (m 0).2) = true,fun _ => False,by simp⟩
  by_cases hr : j = Fin.last (k+1)
  · subst j
    exact ⟨fun _ b => B.right (bitAfter b (m (Fin.last (k+1))).1) = true,fun _ => False,by simp⟩
  have h₀ : j.val ≠ 0 := fun h => hl (Fin.ext h)
  have h₁ : j.val ≠ k+1 := fun h => hr (Fin.ext h)
  have eq : (fun x => B.updateBits Bool.and m x j) = (fun x => GridBroadcasting.updateBits Bool.and m x j) := by
    funext x; simp [GridBroadcasting.updateBits,Ends.updateBits,Ends.bitStep,h₀,h₁]
  rw [eq]
  apply of_conjunction
  exact identity_conjunct_step m j

private theorem Ends.and_pre (B : Ends) {k : ℕ} (f : Row (k+1) → Bool) (hf : BoundaryConjunction f)
    (m : Fin (k+2) → PairChoice) : BoundaryConjunction (f ∘ B.updateBits Bool.and m) := by
  obtain ⟨E,S,h⟩ := hf
  choose Q T H using B.step_conjunction m
  refine ⟨fun a b => E (B.left (bitAfter a (m 0).2)) (B.right (bitAfter b (m (Fin.last (k+1))).1)) ∧
    ∀ j, S j → Q j a b, fun i => ∃ j, S j ∧ T j i, ?_⟩
  intro x
  simp only [Function.comp_apply,h,Ends.update_left,Ends.update_right,H]
  grind

private theorem Ends.and_interior_zero (B : Ends) {k : ℕ} (j : Fin (k+2))
    (hl : j ≠ 0) (hr : j ≠ Fin.last (k+1)) (m : Fin (k+2) → PairChoice)
    (hm : resetSelected j m = true) (x : Row k) : B.updateBits Bool.and m x j = false := by
  have h₀ : j.val ≠ 0 := fun h => hl (Fin.ext h)
  have h₁ : j.val ≠ k+1 := fun h => hr (Fin.ext h)
  simp [resetSelected,h₀] at hm
  simp [Ends.updateBits,Ends.bitStep,h₀,h₁,hm,bitAfter]

private theorem Ends.fringe_equal (B : Ends) {k : ℕ} (m : Fin (k+2) → PairChoice)
    (h : resetEvent m) (g : Gate) (x y : Row k) :
    B.updateBits g m x 0 = B.updateBits g m y 0 ∧
    B.updateBits g m x (Fin.last (k+1)) = B.updateBits g m y (Fin.last (k+1)) := by
  have hl := h 0 (fringe_mem 0 (Or.inl (by simp)))
  have hr := h (Fin.last (k+1)) (fringe_mem _ (Or.inr (by simp)))
  simp [hl,hr,bitAfter]

theorem Ends.and_forgets (B : Ends) {p : ℝ} (hp : 0 < p) (hq : p < 1/2) :
    Tendsto (B.tv p Bool.and) atTop (𝓝 0) := by
  let q := (p*p)^8
  have hp₁ : p ≤ 1 := by linarith
  have hpp : p*p ≤ 1 := by nlinarith
  have hqpos : 0 < q := pow_pos (mul_pos hp hp) _
  have hqp : q ≤ p := by
    exact (pow_le_pow_of_le_one (mul_nonneg hp.le hp.le) hpp (show 1 ≤ 8 by decide)).trans
      (by simpa using (mul_le_mul_of_nonneg_left hp₁ hp.le : p*p ≤ p*1))
  apply B.limit_of_disagreements hqpos (hqp.trans hp₁) hp hq
  intro k i
  apply B.backward_contraction (hqp.trans hp₁) hp.le hq.le _ (fun _ f => BoundaryConjunction f)
    (fun _ f hf m => B.and_pre f hf m) _ _ _ (coordinate_test i)
  intro n f hf
  obtain ⟨E,S,h⟩ := hf
  by_cases interior : ∃ j, S j ∧ j ≠ 0 ∧ j ≠ Fin.last (n+1)
  · obtain ⟨j,hj,hl,hr⟩ := interior
    refine ⟨resetSelected j, (selected_probability p j).ge.trans' hqp, ?_⟩
    intro m hm x y
    have kill (v : Row n) : f (B.updateBits Bool.and m v) = false := by
      cases eq : f (B.updateBits Bool.and m v) with
      | false => rfl
      | true =>
        have required := ((h _).mp eq).2 j hj
        rw [B.and_interior_zero j hl hr m hm v] at required
        contradiction
    rw [kill x,kill y]
  · refine ⟨fun m => decide (resetEvent m), ?_, ?_⟩
    · simp only [decide_eq_true_eq,reset_probability]
      exact pow_le_pow_of_le_one (mul_nonneg hp.le hp.le) hpp (strip_card _)
    · intro m hm x y
      have he := B.fringe_equal m (of_decide_eq_true hm) Bool.and x y
      have agree (j : Fin (n+2)) (hj : S j) : B.updateBits Bool.and m x j = B.updateBits Bool.and m y j := by
        by_cases hl : j=0
        · simpa only [hl] using he.1
        by_cases hr : j=Fin.last (n+1)
        · simpa only [hr] using he.2
        exact False.elim (interior ⟨j,hj,hl,hr⟩)
      apply Bool.eq_iff_iff.mpr
      simp only [h,he.1,he.2]
      exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by rw [agree j hj]

end GridBroadcasting
