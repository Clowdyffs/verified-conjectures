import Conjectures.DinhRepair.RowSums

namespace DinhRepair

set_option maxRecDepth 8192

private theorem cut_zero_left (u : Byte) : mul 0 u = 0 := by
  simp [mul, mulAux, xtime]

private theorem twice (x a b : Byte) : (x ^^^ a) ^^^ (x ^^^ b) = a ^^^ b := by
  calc
    _ = (x ^^^ x) ^^^ (a ^^^ b) := by ac_rfl
    _ = _ := by simp

private theorem mulAux_right_add (n : Nat) (x a b : Byte) :
    mulAux n x (a ^^^ b) = mulAux n x a ^^^ mulAux n x b := by
  induction n generalizing x a b with
  | zero => simp [mulAux]
  | succ n ih =>
    simp only [mulAux, BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib, ih]
    cases ha : a.getLsbD 0 <;> cases hb : b.getLsbD 0 <;>
      simp [twice] <;> ac_rfl

/-- Project onto the one-byte family of messages vanishing at helper x. -/
private def quotient (x : Byte) (v : Pair) : Pair := (mul x v.1 ^^^ v.2, 0)

private theorem quotient_add (x : Byte) (r s : Pair) :
    quotient x (pairAdd r s) = pairAdd (quotient x r) (quotient x s) := by
  simp only [quotient, pairAdd, mul, mulAux_right_add, BitVec.xor_self]
  congr 1
  ac_rfl

private def qrow (e : Pair) : Pair := (e.2, mul e.1 e.2)

private def cutRows (x : Byte) : List Pair → List Pair
  | [] => []
  | e :: es =>
    if e.1 = x then cutRows x es else quotient x (qrow e) :: cutRows x es

private theorem projected_mem (x : Byte) (p : List Pair) {v : Pair}
    (h : v ∈ sums (p.map qrow)) : quotient x v ∈ sums (cutRows x p) := by
  induction p generalizing v with
  | nil =>
    have heq : v = (0,0) := Finset.mem_singleton.mp h
    subst v
    have z : mul x 0 = 0 := by
      have e := mulAux_right_add 8 x 0 0
      simpa [mul] using e
    change (mul x 0 ^^^ 0, (0:Byte)) ∈ ({(0,0)} : Finset Pair)
    rw [z]
    decide +kernel
  | cons e es ih =>
    simp only [List.map_cons, sums_mem_cons] at h
    by_cases hx : e.1 = x
    · rw [cutRows, ite_eq_left hx]
      rcases h with h | ⟨s, hs, rfl⟩
      · exact ih h
      · rw [quotient_add]
        simpa [quotient, qrow, pairAdd, hx] using ih hs
    · rw [cutRows, ite_eq_right hx, sums_mem_cons]
      rcases h with h | ⟨s, hs, rfl⟩
      · exact .inl (ih h)
      · exact .inr ⟨_, ih hs, (quotient_add ..).symm⟩

private def outsideCount (x : Byte) (p : List Pair) : Nat :=
  p.countP (fun e => e.1 != x)

private theorem cutRows_length (x : Byte) (p : List Pair) :
    (cutRows x p).length = outsideCount x p := by
  induction p with
  | nil => rfl
  | cons e es ih =>
    by_cases hx : e.1 = x <;> simp [cutRows, hx, ih, outsideCount]

private def coefficientInverse (x : Byte) : Byte :=
  (#[0, 1, 142, 244, 71, 167, 122, 186, 173, 157, 221, 152, 61, 170, 93, 150] :
    Array Byte)[x.toNat]!

set_option maxRecDepth 8192 in
private theorem invertible : ∀ x ∈ isal 16, x ≠ 0 → ∀ c : Byte,
    mul x (mul (coefficientInverse x) c) = c := by decide +kernel

/-- Every nonzero ISA-L helper leaves at least eight downloaded bits outside it,
since restricting to polynomials vanishing at that helper leaves a free byte. -/
private theorem cut (A : List Byte) (p : List Pair) (h : Valid A 2 0 p)
    (x : Byte) (hx : x ∈ isal 16) (hne : x ≠ 0) : 8 ≤ outsideCount x p := by
  have sub : allBytes ×ˢ ({0} : Finset Byte) ⊆ sums (cutRows x p) := by
    rintro ⟨v,j⟩ hj
    have eq : j = 0 := Finset.mem_singleton.mp ((Finset.mem_product (s := allBytes) (t := ({0}:Finset Byte)) (p := (v,j))).mp hj).2
    subst j
    let c := mul (coefficientInverse x) v
    have hmem := project_mem (h.2 c)
    change (c,mul 0 c) ∈ sums _ at hmem
    rw [cut_zero_left, List.map_map] at hmem
    have h' := projected_mem x p (v := (c,0)) hmem
    simpa [quotient, c, invertible x hx hne v] using h'
  have lo := Finset.card_le_card sub
  rw [Finset.card_product, byte_card, Finset.card_singleton, Nat.mul_one] at lo
  have hi := sums_card (cutRows x p)
  rw [cutRows_length] at hi
  by_contra! small
  have bound : 2 ^ outsideCount x p ≤ 2^7 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

private def countBit (y x : Byte) : Nat := if y != x then 1 else 0

private theorem outside_cons (x : Byte) (e : Pair) (es : List Pair) :
    outsideCount x (e::es) = outsideCount x es + countBit e.1 x := by
  exact List.countP_cons

private theorem four_counts : ∀ (y : Byte), y ∈ isal 6 → y ≠ 0 →
    countBit y 1 + countBit y 2 + countBit y 3 + countBit y 4 + countBit y 5 = 4 := by
  decide +kernel

/-- Each downloaded bit is outside four of the five possible nonzero helpers. -/
private theorem six_counts (p : List Pair)
    (allowed : ∀ e ∈ p, e.1 ∈ isal 6 ∧ e.1 ≠ 0) :
    outsideCount 1 p + outsideCount 2 p + outsideCount 3 p +
      outsideCount 4 p + outsideCount 5 p = 4*p.length := by
  induction p with
  | nil => rfl
  | cons e es ih =>
    have t := ih (fun j h => allowed _ (List.mem_cons_of_mem _ h))
    obtain ⟨hm, hn⟩ := allowed e (List.mem_cons_self)
    have hh := four_counts _ hm hn
    simp only [outside_cons, List.length_cons]
    omega

theorem isal_six_lower (p : List Pair) (h : Valid (isal 6) 2 0 p) : 10 ≤ p.length := by
  have a := cut _ _ h 1 (by decide) (by decide)
  have b := cut _ _ h 2 (by decide) (by decide)
  have c := cut _ _ h 3 (by decide) (by decide)
  have d := cut _ _ h 4 (by decide) (by decide)
  have e := cut _ _ h 5 (by decide) (by decide)
  have counts := six_counts p h.1
  omega

theorem isal_sixteen_lower (p : List Pair) (h : Valid (isal 16) 2 0 p) : 9 ≤ p.length := by
  cases p with
  | nil =>
    have z := cut _ _ h 1 (by decide) (by decide)
    contradiction
  | cons e es =>
    obtain ⟨hm, hn⟩ := h.1 e List.mem_cons_self
    have lo := cut _ _ h e.1 hm hn
    simp [outsideCount] at lo
    have hi : es.countP (fun w => w.1 != e.1) ≤ es.length := List.countP_le_length
    simp only [List.length_cons]
    omega

end DinhRepair
