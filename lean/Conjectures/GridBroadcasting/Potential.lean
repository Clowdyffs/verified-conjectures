module
public import Conjectures.GridBroadcasting.Certificate
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace GridBroadcasting.Local

theorem band_representation {p : ℝ} (hp : 0 ≤ p) (hq : p < 1/2) :
    ∃ b : Band, ∃ z : ℝ, 0 ≤ z ∧ val z (noise b) = p * val z base := by
  by_cases h : p < 1/10
  · have hpos : 0 < 1-10*p := by linarith
    refine ⟨.low, 10*p/(1-10*p), div_nonneg (by linarith) hpos.le, ?_⟩
    simp [noise,base,val]
    field_simp; ring
  · have hpos : 0 < 5-10*p := by linarith
    refine ⟨.high,(10*p-1)/(5-10*p),div_nonneg (by linarith) hpos.le,?_⟩
    simp [noise,base,val]
    field_simp; ring

/-- Extremal probability of receiving a designated bit. The bounds coincide for a known parent. -/
def bound (p : ℝ) (s target : ℕ) (upper : Bool) : ℝ :=
  if (if s == 2 then upper else s == target) then 1-p else p

/-- Probability that the image of the two received sets is the indicated ternary letter. -/
def outputProb (r : Rule) (p : ℝ) (a c y : ℕ) : ℝ :=
  let target := if r = .nand then 1 else 0
  let lo := bound p a 1 false * bound p c target false
  let hi := bound p a 1 true * bound p c target true
  if y = 0 then lo else if y = 1 then 1-hi else hi-lo

def kernel (r : Rule) (p : ℝ) (s t : ℕ) : ℝ :=
  outputProb r p (s/27) (s/9%3) (t/9) * outputProb r p (s/9%3) (s/3%3) (t/3%3) *
    outputProb r p (s/3%3) (s%3) (t%3)

theorem eval_wireBound {p z : ℝ} {b : Band} (repr : val z (noise b) = p * val z base)
    (a target : ℕ) (upper : Bool) :
    val z (wireBound b a target upper) = val z base * bound p a target upper := by
  unfold wireBound bound
  generalize (if a == 2 then upper else a == target) = flag
  cases flag <;> simp [repr] <;> ring

theorem eval_child {p z : ℝ} {b : Band} (repr : val z (noise b) = p * val z base)
    (r : Rule) (a c y : ℕ) : val z (child r b a c y) = (val z base)^2 * outputProb r p a c y := by
  unfold child outputProb
  dsimp only
  split <;> (try split) <;> simp only [val_minus,val_mul,eval_wireBound repr] <;> ring

theorem eval_triple {p z : ℝ} {b : Band} (repr : val z (noise b) = p * val z base)
    (r : Rule) (s t : ℕ) : val z (triple r b s t) = (val z base)^6 * kernel r p s t := by
  simp only [triple,kernel,val_mul,eval_child repr]; ring

theorem eval_sum (z : ℝ) (xs : List P) :
    val z (xs.foldr plus []) = (xs.map (val z)).sum := by
  induction xs with
  | nil => simp [val]
  | cons p ps ih => simp [ih]

theorem eval_drift {p z : ℝ} {b : Band} (repr : val z (noise b) = p * val z base)
    (r : Rule) (s : ℕ) : val z (drift r b s) = (val z base)^6 *
      (val z (weight r b (s/3)) -
       ((List.range 27).map fun t => kernel r p s t * val z (weight r b t)).sum) := by
  simp only [drift,old,expectation,val_minus,val_mul,eval_sum,List.map_map,Function.comp_def,
    eval_triple repr,mul_assoc]
  have factor (xs : List ℕ) :
      (xs.map fun t => val z base ^ 6 * (kernel r p s t * val z (weight r b t))).sum =
      val z base ^ 6 * (xs.map fun t => kernel r p s t * val z (weight r b t)).sum := by
    induction xs with
    | nil => simp
    | cons t ts ih => simp [ih,mul_add]
  rw [factor]
  ring

def KnownTriple (t : ℕ) : Prop := t/9 ≠ 2 ∧ t/3%3 ≠ 2 ∧ t%3 ≠ 2

private theorem zero_coeff (r : Rule) (t : Fin 27) :
    KnownTriple t.val → (coeffs r)[t.val]?.getD (0,0) = (0,0) := by
  have h (r : Rule) : ∀ t : Fin 27, (t.val/9 ≠ 2 ∧ t.val/3%3 ≠ 2 ∧ t.val%3 ≠ 2) →
      (coeffs r)[t.val]?.getD (0,0) = (0,0) := by cases r <;> decide
  exact h r t

def gain (b : Band) (z : ℝ) : ℝ := match b with | .low => z*z | .high => 1

theorem eval_bonus (b : Band) (s : ℕ) (z : ℝ) :
    val z (bonus b s) = if s/27 = 2 then gain b z else 0 := by
  cases b <;> by_cases h : s/27 = 2 <;> simp [bonus,gain,h,val]

/-- Local, all-real-parameter form of the two graph inequalities. The vertex terms
    telescope on cyclic words. W vanishes on triples of known letters. -/
theorem strict_potential_exists (r : Rule) {p : ℝ} (hp : 0 < p) (hq : p < 1/2) :
    ∃ (W L D : ℕ → ℝ) (C ε : ℝ), 0 < C ∧ 0 < ε ∧
      (∀ t < 27, KnownTriple t → W t = 0) ∧
      ∀ s < 81,
        L (s%27) - L (s/3) ≤ W (s/3) - (if s/27 = 2 then C else 0) ∧
        D (s%27) - D (s/3) ≤ W (s/3) - ((List.range 27).map fun t => kernel r p s t * W t).sum -
          (if s/27 = 2 then ε else 0) := by
  obtain ⟨b,z,hz,repr⟩ := band_representation hp.le hq
  have hb : 0 < val z base := by simp [val,base]; linarith
  have hscale : (0:ℝ) < (scale r : ℝ) := by cases r <;> norm_num [scale]
  have hg : 0 < gain b z := by
    cases b with
    | high => norm_num [gain]
    | low =>
      have h : 0 < val z (noise .low) := repr.symm ▸ mul_pos hp hb
      simp only [noise,val,Int.cast_zero,Int.cast_one,mul_zero,add_zero,mul_one,zero_add] at h
      exact mul_pos h h
  let v := fun dr s => val z (vertex r b dr s)
  refine ⟨fun t => val z (weight r b t),v false,fun t => v true t / (val z base)^6,
    (scale r : ℝ) * val z base,gain b z / (val z base)^6, mul_pos hscale hb,div_pos hg (pow_pos hb _), ?_, ?_⟩
  · intro t ht h
    have e := zero_coeff r ⟨t,ht⟩ h
    change (coeffs r)[t]?.getD (0,0) = (0,0) at e
    simp [weight,e]
  · intro s hs
    constructor
    · have h := edge_bound r b hs false hz
      simpa only [Bool.false_eq_true, ↓reduceIte,lower,val_minus,apply_ite (val z),val_times,
        show val z [] = 0 by rfl,v] using h
    · have h := edge_bound r b hs true hz
      simp only [↓reduceIte,checkedDrift,val_minus,eval_drift repr,eval_bonus] at h
      rw [← sub_div,div_le_iff₀ (pow_pos hb 6)]
      by_cases he : s/27 = 2
      · simp only [he,↓reduceIte] at h ⊢
        rw [sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
        simpa [v,mul_comm] using h
      · simpa [he,v,mul_comm] using h

end GridBroadcasting.Local
