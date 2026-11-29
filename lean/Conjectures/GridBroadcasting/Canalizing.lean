module
public import Conjectures.GridBroadcasting.CommonNoise
@[expose] public section
namespace GridBroadcasting
open Filter Topology Local

private theorem single_moment {n : ℕ} (p : ℝ) (i : Fin n) (f : PairChoice → ℝ) :
    (∑ m : Fin n → PairChoice, movesMass p m * f (m i)) = ∑ a, pairMass p a * f a := by
  classical
  let F := fun (j : Fin n) (a : PairChoice) => if j=i then f a else 1
  have h (m : Fin n → PairChoice) : (∏ j, F j (m j)) = f (m i) := by simp [F]
  simp_rw [← h]
  unfold movesMass
  rw [product_moment]
  have e (j : Fin n) : (∑ a, pairMass p a * F j a) = if j=i then ∑ a, pairMass p a * f a else 1 := by
    by_cases hj : j=i <;> simp [F,hj]
  simp_rw [e]
  simp

/-- Reset the left incoming wire of an interior/right endpoint, or the existing
    right incoming wire of a left endpoint. -/
def resetSelected {k : ℕ} (j : Fin (k+2)) (m : Fin (k+2) → PairChoice) : Bool :=
  (if j.val=0 then (m j).2 else (m j).1) == 0

theorem selected_probability (p : ℝ) {k : ℕ} (j : Fin (k+2)) :
    (∑ m, movesMass p m * (if resetSelected j m then 1 else 0)) = p := by
  unfold resetSelected
  rw [single_moment p j (fun a => if ((if j.val=0 then a.2 else a.1) == 0) then 1 else 0)]
  by_cases hj : j.val = 0 <;> simp [hj,Fintype.sum_prod_type,sum_three,pairMass,actionMass] <;> ring

def IsConjunction {k : ℕ} (f : Row k → Bool) : Prop :=
  ∃ (P : Prop) (S : Fin (k+1) → Prop), ∀ x, f x = true ↔ P ∧ ∀ i, S i → x i = true

private theorem conjunct_coord {k : ℕ} (j : Fin (k+1)) : IsConjunction (fun x : Row k => x j) := by
  exact ⟨True,(· = j),by simp⟩

private theorem conjunct_const {k : ℕ} (b : Bool) : IsConjunction (fun _ : Row k => b) := by
  exact ⟨b=true,fun _ => False,by simp⟩

private theorem conjunct_and {k : ℕ} {f g : Row k → Bool} (hf : IsConjunction f) (hg : IsConjunction g) :
    IsConjunction (fun x => f x && g x) := by
  obtain ⟨P,S,h₁⟩ := hf
  obtain ⟨Q,T,h₂⟩ := hg
  refine ⟨P ∧ Q,fun i => S i ∨ T i,?_⟩
  intro x; simp only [Bool.and_eq_true,h₁,h₂]; grind

private theorem conjunct_wire {k : ℕ} (i : Fin (k+1)) (m : Letter) :
    IsConjunction (fun x : Row k => bitAfter (x i) m) := by
  by_cases h : m.val=2
  · simpa [bitAfter,h] using conjunct_coord i
  · simpa [bitAfter,h] using (conjunct_const (k := k) (m.val == 1))

theorem identity_conjunct_step {k : ℕ} (m : Fin (k+2) → PairChoice) (j : Fin (k+2)) :
    IsConjunction (fun x => updateBits Bool.and m x j) := by
  unfold updateBits Ends.updateBits Ends.bitStep
  split <;> (try split) <;> first | apply conjunct_wire | apply conjunct_and <;> apply conjunct_wire

private theorem conjunct_pre {k : ℕ} (f : Row (k+1) → Bool) (hf : IsConjunction f)
    (m : Fin (k+2) → PairChoice) : IsConjunction (f ∘ updateBits Bool.and m) := by
  obtain ⟨P,S,h⟩ := hf
  have facts (j : Fin (k+2)) := identity_conjunct_step m j
  choose Q T H using facts
  refine ⟨P ∧ ∀ j, S j → Q j,fun i => ∃ j, S j ∧ T j i,?_⟩
  intro x
  simp only [Function.comp_apply,h,H]
  grind

private theorem conjunct_kill {k : ℕ} (j : Fin (k+2)) (m : Fin (k+2) → PairChoice)
    (hm : resetSelected j m = true) (x : Row k) : updateBits Bool.and m x j = false := by
  unfold resetSelected at hm
  unfold updateBits Ends.updateBits Ends.bitStep
  split <;> (try split) <;> simp_all [bitAfter,Ends.identity]

private theorem all_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a=b := by
  cases a <;> cases b <;> simp_all

/-- The uniform bound for a finite conjunction follows by exposing one forced zero
    in a selected site's input. Further wire choices can only replace conjunctions
    by new conjunctions or constants. -/
theorem and_disagreement {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (k : ℕ) (i : Fin (k+1)) :
    shared p Bool.and k (differs (fun x => x i)) ≤ (1-p)^k := by
  apply backward_contraction hp hq _ (fun _ f => IsConjunction f) (fun _ => conjunct_pre) _ _ _ (conjunct_coord i)
  intro k f hf
  obtain ⟨P,S,h⟩ := hf
  by_cases hex : ∃ j, S j
  · obtain ⟨j,hj⟩ := hex
    refine ⟨resetSelected j,(selected_probability p j).ge,?_⟩
    intro m hm x y
    apply all_eq_of_true_iff
    simp only [h]
    constructor <;> intro forced <;> have impossible := forced.2 j hj <;>
      rw [conjunct_kill j m hm] at impossible <;> contradiction
  · refine ⟨fun _ => true,?_,?_⟩
    · simp; linarith
    · intro m _ x y; apply all_eq_of_true_iff
      simp [h,show ∀ j, ¬S j from fun j e => hex ⟨j,e⟩]

def IsUnary {k : ℕ} (f : Row k → Bool) : Prop :=
  ∃ (i : Fin (k+1)) (h : Bool → Bool), ∀ x, f x = h (x i)

private theorem Ends.unary_step (B : Ends) {k : ℕ} (φ : Bool → Bool) (m : Fin (k+2) → PairChoice) (j : Fin (k+2)) :
    IsUnary (fun x => B.updateBits (fun a _ => φ a) m x j) := by
  unfold updateBits bitStep
  split
  · exact ⟨0,fun b => B.left (bitAfter b (m j).2),fun _ => rfl⟩
  · split
    · exact ⟨Fin.last k,fun b => B.right (bitAfter b (m j).1),fun _ => rfl⟩
    · exact ⟨_,fun b => φ (bitAfter b (m j).1),fun _ => rfl⟩

theorem Ends.unary_disagreement (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (φ : Bool → Bool) (k : ℕ) (i : Fin (k+1)) :
    B.shared p (fun a _ => φ a) k (differs (fun x => x i)) ≤ (1-p)^k := by
  apply B.backward_contraction (by linarith) hp hq _ (fun _ f => IsUnary f) _ _ _ _ ⟨i,id,fun _ => rfl⟩
  · intro k f hf m
    obtain ⟨j,h,hf⟩ := hf
    obtain ⟨l,q,hq⟩ := B.unary_step φ m j
    exact ⟨l,h ∘ q,fun x => (hf _).trans (congrArg h (hq x))⟩
  · intro k f hf; obtain ⟨j,h,hf⟩ := hf
    refine ⟨resetSelected j,(selected_probability p j).ge,?_⟩
    intro m hm x y
    rw [hf,hf]
    unfold updateBits bitStep
    unfold resetSelected at hm
    split <;> (try split) <;> simp_all [bitAfter]

theorem Ends.limit_of_disagreements (B : Ends) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) {p : ℝ} (hp : 0 < p) (hq : p < 1/2) (g : Gate)
    (h : ∀ k (i : Fin (k+1)), B.shared p g k (differs (fun x => x i)) ≤ (1-q)^k) :
    Tendsto (B.tv p g) atTop (𝓝 0) := by
  have hr : 0 ≤ 1-q := by linarith
  have hlt : 1-q < 1 := by linarith
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (show ‖1-q‖ < 1 by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hlt)
  have h₂ := summable_geometric_of_lt_one hr hlt
  have H : Summable (fun k : ℕ => ((k:ℝ)+1)*(1-q)^k) := by
    convert h₁.add h₂ using 1; funext k; simp; ring
  refine squeeze_zero (fun k => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
    (fun k => (B.tv_le_disagreements hp.le hq.le g k).trans ?_) H.tendsto_atTop_zero
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h k i

theorem unary_disagreement {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (φ : Bool → Bool) (k : ℕ) (i : Fin (k+1)) :
    shared p (fun a _ => φ a) k (differs (fun x => x i)) ≤ (1-p)^k :=
  Ends.identity.unary_disagreement hp hq φ k i

theorem limit_of_disagreements {p : ℝ} (hp : 0 < p) (hq : p < 1/2) (g : Gate)
    (h : ∀ k (i : Fin (k+1)), shared p g k (differs (fun x => x i)) ≤ (1-p)^k) :
    Tendsto (tv p g) atTop (𝓝 0) := by
  simpa only [Ends.tv_identity] using Ends.identity.limit_of_disagreements hp (by linarith) hp hq g h

end GridBroadcasting
