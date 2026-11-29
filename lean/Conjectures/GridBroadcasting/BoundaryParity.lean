module
public import Conjectures.GridBroadcasting.Parity
@[expose] public section
namespace GridBroadcasting
open Filter Topology

/-- Derivative of a unary Boolean map over the field with two elements. -/
def unarySlope (f : Bool → Bool) : Bool := f false ^^ f true

/-- After the first step the source mask is the sum in F₂ of two Pascal rows,
    one starting at each boundary site whose unary map depends on its input. -/
def Ends.mask (B : Ends) : (k : ℕ) → Row k
  | 0, _ => true
  | k+1, j => (unarySlope B.left && oddBit (k.choose j.val)) ^^
      (unarySlope B.right && oddBit (k.choose j.rev.val))

@[simp] theorem Ends.mask_left (B : Ends) (k : ℕ) : B.mask (k+1) 0 = unarySlope B.left := by
  simp [mask,oddBit]

@[simp] theorem Ends.mask_right (B : Ends) (k : ℕ) :
    B.mask (k+1) (Fin.last (k+1)) = unarySlope B.right := by
  simp [mask,oddBit]

private theorem pascal (n j : ℕ) (hj : 0 < j) :
    oddBit ((n+1).choose j) = (oddBit (n.choose (j-1)) ^^ oddBit (n.choose j)) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  simp only [Nat.choose_succ_succ,odd_add,Nat.add_one_sub_one]

theorem Ends.mask_interior (B : Ends) {k : ℕ} (j : Fin (k+2)) (hl : j.val ≠ 0) (hr : j.val ≠ k+1) :
    B.mask (k+1) j = (B.mask k ⟨j.val-1,by omega⟩ ^^ B.mask k ⟨j.val,by omega⟩) := by
  cases k with
  | zero => omega
  | succ n =>
    have algebra : ∀ a b u v x y : Bool,
        ((a && (u ^^ v)) ^^ (b && (x ^^ y))) =
        (((a && u) ^^ (b && y)) ^^ ((a && v) ^^ (b && x))) := by decide
    simp only [mask,Fin.val_rev]
    rw [pascal n j.val (by omega),pascal n _ (by omega)]
    rw [show n+1+1+1-(j.val+1)-1 = n+1+1-(j.val+1) by omega,
      show n+1+1+1-(j.val+1) = n+1+1-(j.val-1+1) by omega]
    apply algebra

/-- At times 2^m+1 the mask is supported in the two outermost pairs of sites.
    The existing width-four strip contains these pairs also on the short rows. -/
theorem Ends.mask_off_strip (B : Ends) (m : ℕ) (j : Fin (2^m+2)) (h : j ∉ strip (2^m+1)) :
    B.mask (2^m+1) j = false := by
  have hf : ¬ fringe (2^m+1) j := fun H => h (fringe_mem _ H)
  unfold fringe at hf
  have hj := j.isLt
  have even (i : ℕ) (h₀ : i ≠ 0) (h₁ : i ≠ 2^m) : oddBit ((2^m).choose i) = false := by
    simp [oddBit,Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_choose_pow h₀ h₁)]
  simp [mask,Fin.val_rev,even j.val (by omega) (by omega),
    even (2^m+1-j.val) (by omega) (by omega)]

def Ends.maskShift (B : Ends) (k : ℕ) : Row k ≃ Row k where
  toFun x j := x j ^^ B.mask k j
  invFun x j := x j ^^ B.mask k j
  left_inv x := by funext j; change (x j ^^ B.mask k j ^^ B.mask k j) = x j; simp
  right_inv x := by funext j; change (x j ^^ B.mask k j ^^ B.mask k j) = x j; simp

private theorem unary_covariant (p : ℝ) (f : Bool → Bool) (a l y : Bool) :
    unaryWire p f (a ^^ l) (y ^^ (unarySlope f && l)) = unaryWire p f a y := by
  cases a <;> cases l <;> cases y <;> cases h₀ : f false <;> cases h₁ : f true <;>
    simp [unaryWire,wire,unarySlope,h₀,h₁,add_comm]

theorem Ends.site_mask (B : Ends) {k : ℕ} (p : ℝ) (x : Row k) (j : Fin (k+2)) (y : Bool) :
    B.site p Bool.xor (B.maskShift k x) j (y ^^ B.mask (k+1) j) = B.site p Bool.xor x j y := by
  unfold site
  split
  · rename_i h
    have eq : j=0 := Fin.ext h
    subst j
    have hl : (unarySlope B.left && B.mask k 0) = unarySlope B.left := by
      cases k with
      | zero => simp [mask]
      | succ n => rw [B.mask_left]; simp
    simpa only [maskShift,Equiv.coe_fn_mk,hl,mask_left] using unary_covariant p B.left (x 0) (B.mask k 0) y
  · split
    · rename_i h
      have eq : j = Fin.last (k+1) := Fin.ext h
      subst j
      have hr : (unarySlope B.right && B.mask k (Fin.last k)) = unarySlope B.right := by
        cases k with
        | zero => simp [mask]
        | succ n => rw [B.mask_right]; simp
      simpa only [maskShift,Equiv.coe_fn_mk,hr,mask_right] using unary_covariant p B.right (x (Fin.last k)) (B.mask k (Fin.last k)) y
    · rename_i h
      rw [B.mask_interior j (by assumption) h]
      exact interior_covariant ..

theorem Ends.law_mask (B : Ends) (p : ℝ) (b : Bool) (k : ℕ) (x : Row k) :
    B.law p Bool.xor (!b) k (B.maskShift k x) = B.law p Bool.xor b k x := by
  induction k with
  | zero => simp [law,maskShift,mask]
  | succ k ih =>
    have shiftK (s : Row k) : B.transition p Bool.xor (B.maskShift k s) (B.maskShift _ x) =
        B.transition p Bool.xor s x := Finset.prod_congr rfl fun j _ => B.site_mask p s j (x j)
    simp only [law]
    rw [← Equiv.sum_comp (B.maskShift k)]
    apply Finset.sum_congr rfl; intro s _; rw [ih,shiftK]


noncomputable def Ends.delta (B : Ends) (p : ℝ) (g : Gate) (k : ℕ) (x : Row k) : ℝ :=
  B.law p g true k x - B.law p g false k x

theorem Ends.delta_step (B : Ends) (p : ℝ) (g : Gate) (k : ℕ) (y : Row (k+1)) :
    B.delta p g (k+1) y = ∑ x, B.delta p g k x * B.transition p g x y := by
  simp only [delta,law,sub_mul,Finset.sum_sub_distrib]

theorem Ends.site_nonneg (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (g : Gate) {k : ℕ}
    (x : Row k) (j : Fin (k+2)) (y : Bool) : 0 ≤ B.site p g x j y := by
  have unary (f : Bool → Bool) (a : Bool) : 0 ≤ unaryWire p f a y :=
    Finset.sum_nonneg fun u _ => mul_nonneg (wire_nonneg hp hq ..) (by split <;> norm_num)
  unfold site
  split <;> (try split) <;> first
    | apply unary
    | exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (wire_nonneg hp hq ..) (wire_nonneg hp hq ..)) (by split <;> norm_num)

theorem Ends.tv_antitone (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (g : Gate) : Antitone (B.tv p g) := by
  apply antitone_nat_of_succ_le
  intro k
  simpa only [one_mul,tv,delta] using contract_l1 (B.delta p g k) (B.delta p g (k+1)) 1
    (B.transition p g) (fun x y => Finset.prod_nonneg fun j _ => B.site_nonneg hp hq g x j (y j))
    (B.transition_mass p g) (B.delta_step p g k)

private theorem wire_dom {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (a b u : Bool) :
    p*wire p b u ≤ wire p a u := by
  have h₁ : wire p b u ≤ 1 := by unfold wire; split <;> linarith
  have h₂ : p ≤ wire p a u := by unfold wire; split <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left h₁ hp]

/-- A likelihood comparison also holds for a constant output map, whose support
    need not include both bits. Apply the wire bound before the map. -/
private theorem unary_dom {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (f : Bool → Bool) (a b y : Bool) :
    (p*p)*unaryWire p f b y ≤ unaryWire p f a y := by
  unfold unaryWire
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro u _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by split <;> norm_num)
  have h := wire_dom hp hq a b u
  exact (mul_le_mul_of_nonneg_right (by nlinarith : p*p ≤ p) (wire_nonneg hp (by linarith) ..)).trans h

private theorem interior_dom {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (g : Gate) (a b c d y : Bool) :
    (p*p)*interior p g c d y ≤ interior p g a b y := by
  unfold interior
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum; intro u _
  apply Finset.sum_le_sum; intro v _
  rw [← mul_assoc,mul_mul_mul_comm p p]
  apply mul_le_mul_of_nonneg_right _ (by split <;> norm_num)
  exact mul_le_mul (wire_dom hp hq a c u) (wire_dom hp hq b d v)
    (mul_nonneg hp (wire_nonneg hp (by linarith) ..)) (wire_nonneg hp (by linarith) ..)

private theorem Ends.site_dom (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (g : Gate) {k : ℕ}
    (x z : Row k) (j : Fin (k+2)) (y : Bool) : (p*p)*B.site p g z j y ≤ B.site p g x j y := by
  unfold site
  split <;> (try split) <;> first | apply unary_dom hp hq | apply interior_dom hp hq

private theorem Ends.sparse_dom (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (m : ℕ)
    (x : Row (2^m)) (y : Row (2^m+1)) :
    (p*p)^8 * B.transition p Bool.xor (B.maskShift _ x) y ≤ B.transition p Bool.xor x y := by
  let c := fun j : Fin (2^m+2) => if j ∈ strip (2^m+1) then p*p else 1
  have hc : (p*p)^8 ≤ ∏ j, c j := by
    simp only [c,Fintype.prod_ite_mem,Finset.prod_const]
    exact pow_le_pow_of_le_one (mul_nonneg hp hp) (by nlinarith) (strip_card _)
  have hn := fun j => B.site_nonneg hp (by linarith : p ≤ 1) Bool.xor (B.maskShift _ x) j (y j)
  refine (mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg fun j _ => hn j)).trans ?_
  unfold transition
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro j _; apply mul_nonneg _ (hn j); dsimp [c]; split <;> positivity
  · intro j _
    by_cases hj : j ∈ strip (2^m+1)
    · simpa [c,hj] using B.site_dom hp hq Bool.xor x (B.maskShift _ x) j (y j)
    · simpa only [c,hj,↓reduceIte,one_mul,B.mask_off_strip m j hj,Bool.xor_false] using
        (B.site_mask p x j (y j)).le

theorem Ends.sparse_contraction (B : Ends) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) (m : ℕ) :
    B.tv p Bool.xor (2^m+1) ≤ (1-(p*p)^8)*B.tv p Bool.xor (2^m) := by
  let k := 2^m
  have anti (x : Row k) : B.delta p Bool.xor k (B.maskShift k x) = -B.delta p Bool.xor k x := by
    have h := B.law_mask p false k x
    have h' := B.law_mask p true k x
    simp only [Bool.not_false,Bool.not_true] at h h'
    simp only [delta,h,h']; ring
  exact contract_shift_l1 (B.delta p Bool.xor k) (B.delta p Bool.xor (k+1)) (B.transition p Bool.xor)
    (B.maskShift k) (pow_le_one₀ (mul_nonneg hp hp) (by nlinarith))
    (fun x => (B.maskShift k).left_inv x) anti
    (fun x y => Finset.prod_nonneg fun j _ => B.site_nonneg hp (by linarith) _ x j (y j))
    (B.transition_mass p Bool.xor) (B.sparse_dom hp hq m) (B.delta_step p Bool.xor k)

/-- Contraction at each depth 2^m+1 and data processing at all other depths. -/
theorem Ends.xor_forgets (B : Ends) {p : ℝ} (hp : 0 < p) (hq : p < 1/2) :
    Tendsto (B.tv p Bool.xor) atTop (𝓝 0) := by
  let ρ := 1-(p*p)^8
  have hr : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ (mul_nonneg hp.le hp.le) (by nlinarith))
  have hlt : ρ < 1 := sub_lt_self _ (pow_pos (mul_pos hp hp) _)
  have ha := B.tv_antitone hp.le (by linarith : p ≤ 1) Bool.xor
  have hd (n : ℕ) : B.tv p Bool.xor (2^n+1) ≤ ρ^n := by
    induction n with
    | zero => simpa only [pow_zero,B.tv_zero_depth] using
        (ha (show 0 ≤ 2^0+1 by omega) : B.tv p Bool.xor (2^0+1) ≤ B.tv p Bool.xor 0)
    | succ n ih =>
      have ht : 2^n+1 ≤ 2^(n+1) := by rw [pow_succ]; have := Nat.two_pow_pos n; omega
      rw [pow_succ' ρ]
      exact (B.sparse_contraction hp.le hq.le (n+1)).trans (mul_le_mul_of_nonneg_left ((ha ht).trans ih) hr)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε he
  obtain ⟨N,hN⟩ := hlim ε he
  refine ⟨2^N+1,fun k hk => ?_⟩
  have hn : 0 ≤ B.tv p Bool.xor k := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hn] using
    ((ha hk).trans (hd N)).trans_lt (by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (pow_nonneg hr N)] using hN N (le_refl _))

end GridBroadcasting
