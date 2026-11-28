import Conjectures.DinhRepair.Statement
import Mathlib.Tactic

namespace DinhRepair

/-- Polynomial bytes use 2 as a primitive element. The three exponents are
255 divided by each of its prime factors. -/
theorem primitive_checks :
    pow 2 255 = 1 ∧ pow 2 85 ≠ 1 ∧ pow 2 51 ≠ 1 ∧ pow 2 15 ≠ 1 := by
  decide +kernel

theorem subfield_list_check :
    pow 2 17 = 152 ∧ (pow 152 4 ^^^ 152 ^^^ 1) = 0 ∧
    subfield 16 = 0 :: (List.range 15).map (pow 152) := by decide +kernel

private theorem aux_add (n : Nat) (x a b : Byte) :
    mulAux n x (a ^^^ b) = mulAux n x a ^^^ mulAux n x b := by
  induction n generalizing x a b with
  | zero => simp [mulAux]
  | succ n ih =>
    simp only [mulAux, BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib, ih]
    cases h₁ : a.getLsbD 0 <;> cases h₂ : b.getLsbD 0 <;>
      simp only [Bool.xor_false, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] <;> try ac_rfl
    all_goals grind [BitVec.xor_self, BitVec.xor_zero, BitVec.xor_assoc, BitVec.xor_comm]

theorem mul_xor_right (x a b : Byte) : mul x (a ^^^ b) = mul x a ^^^ mul x b :=
  aux_add 8 x a b

theorem mul_zero_right (x : Byte) : mul x 0 = 0 := by
  have h := mul_xor_right x 0 0
  simpa using h

/-- Sum of the first n successive Frobenius conjugates, including x. -/
def traceSum : Nat → Byte → Byte
  | 0, _ => 0
  | n+1, x => x ^^^ traceSum n (mul x x)

set_option maxRecDepth 10000 in
/-- In the Conway polynomial basis the absolute trace is exactly coefficient 5. -/
theorem absolute_trace_byte : ∀ x : Byte,
    traceSum 8 x = if x.getLsbD 5 then 1 else 0 := by decide +kernel

def tracePair (u x : Byte) : Bool := (mul u x).getLsbD 5

theorem tracePair_add (u x y : Byte) :
    tracePair u (x ^^^ y) = (tracePair u x ^^ tracePair u y) := by
  simp only [tracePair, mul_xor_right, BitVec.getLsbD_xor]

private def basis : List Byte := [1, 2, 4, 8, 16, 32, 64, 128]

/-- Add the selected binary basis vectors, or their images under f. -/
private def expand {α : Type} (zero : α) (add : α → α → α) (f : Byte → α) (x : Byte) : α :=
  add (if x.getLsbD 0 then f 1 else zero)
    (add (if x.getLsbD 1 then f 2 else zero)
    (add (if x.getLsbD 2 then f 4 else zero)
    (add (if x.getLsbD 3 then f 8 else zero)
    (add (if x.getLsbD 4 then f 16 else zero)
    (add (if x.getLsbD 5 then f 32 else zero)
    (add (if x.getLsbD 6 then f 64 else zero)
    (add (if x.getLsbD 7 then f 128 else zero) (zero))))))))

private theorem expand_id : ∀ x : Byte, expand 0 (· ^^^ ·) id x = x := by decide +kernel

private theorem expand_linear (f : Byte → Bool)
    (hf : ∀ x y, f (x ^^^ y) = (f x ^^ f y)) (x : Byte) :
    f x = expand false (· ^^ ·) f x := by
  have hz : f 0 = false := by simpa using hf 0 0
  calc
    f x = f (expand 0 (· ^^^ ·) id x) := congrArg f (expand_id x).symm
    _ = _ := by simp only [expand, hf, apply_ite f, id_eq, hz]

private def chooseWeight (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) : Byte :=
  (if b₀ then 173 else 0) ^^^
  (if b₁ then 216 else 0) ^^^
  (if b₂ then 193 else 0) ^^^
  (if b₃ then 67 else 0) ^^^
  (if b₄ then 2 else 0) ^^^
  (if b₅ then 1 else 0) ^^^
  (if b₆ then 142 else 0) ^^^
  (if b₇ then 71 else 0)

/-- The absolute-trace-dual basis, checked against all 256 binary basis profiles. -/
private theorem dual_basis : ∀ a b c d e f g h : Bool,
    basis.map (tracePair (chooseWeight a b c d e f g h)) = [a,b,c,d,e,f,g,h] := by
  decide +kernel

/-- Agreement on the basis implies agreement on all 256 bytes. -/
private theorem linear_ext {f g : Byte → Bool}
    (hf : ∀ x y, f (x ^^^ y) = (f x ^^ f y))
    (hg : ∀ x y, g (x ^^^ y) = (g x ^^ g y))
    (same : basis.map f = basis.map g) : f = g := by
  simp only [basis, List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
  funext x
  rw [expand_linear f hf x, expand_linear g hg x]
  simp only [expand, *]

/-- An arbitrary binary-linear one-bit helper transmission has an absolute-trace
weight in this byte model. -/
theorem every_local_bit (f : Byte → Bool)
    (hf : ∀ x y, f (x ^^^ y) = (f x ^^ f y)) :
    ∃ u : Byte, tracePair u = f := by
  let w := chooseWeight (f 1) (f 2) (f 4) (f 8) (f 16) (f 32) (f 64) (f 128)
  refine ⟨w, linear_ext (tracePair_add w) hf ?_⟩
  exact dual_basis _ _ _ _ _ _ _ _

set_option maxRecDepth 10000 in
/-- Distinct trace weights give distinct one-bit maps. -/
private theorem traceBasis_roundtrip : ∀ u : Byte,
    chooseWeight (tracePair u 1) (tracePair u 2) (tracePair u 4) (tracePair u 8)
      (tracePair u 16) (tracePair u 32) (tracePair u 64) (tracePair u 128) = u := by
  decide +kernel

theorem tracePair_injective : Function.Injective tracePair := by
  intro u v h
  calc
    u = _ := (traceBasis_roundtrip u).symm
    _ = v := by rw [h, traceBasis_roundtrip v]

private theorem xtime_xor (a b : Byte) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  simp only [xtime, BitVec.getLsbD_xor, BitVec.shiftLeft_xor_distrib]
  cases ha : a.getLsbD 7 <;> cases hb : b.getLsbD 7 <;>
    simp only [Bool.xor_false, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  all_goals grind [BitVec.xor_assoc, BitVec.xor_comm, BitVec.xor_self, BitVec.xor_zero]

private theorem aux_left (n : Nat) (a b x : Byte) :
    mulAux n (a ^^^ b) x = mulAux n a x ^^^ mulAux n b x := by
  induction n generalizing a b x with
  | zero => simp [mulAux]
  | succ n ih =>
    simp only [mulAux, xtime_xor, ih]
    cases h : x.getLsbD 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ac_rfl

theorem mul_xor_left (a b x : Byte) : mul (a ^^^ b) x = mul a x ^^^ mul b x :=
  aux_left 8 a b x

private theorem basis_lift {P : Byte → Prop} (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x ^^^ y)) (hb : ∀ b ∈ basis, P b) (x : Byte) : P x := by
  rw [← expand_id x]
  unfold expand
  repeat' first
    | apply ha
    | exact hz
    | (split <;> first | exact hz | (apply hb; simp [basis]))

private theorem byte_ext (f g : Byte → Byte)
    (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hb : ∀ b ∈ basis, f b = g b) (x : Byte) : f x = g x := by
  apply basis_lift _ _ hb x
  · have hf0 := hf 0 0
    have hg0 := hg 0 0
    simp only [BitVec.xor_self] at hf0 hg0
    exact hf0.trans hg0.symm
  · intro a b h₁ h₂
    rw [hf, hg, h₁, h₂]

private theorem comm_table : ∀ a ∈ basis, ∀ b ∈ basis, mul a b = mul b a := by decide +kernel

theorem mul_comm_byte (x y : Byte) : mul x y = mul y x := by
  apply byte_ext (mul x) (fun y => mul y x) (mul_xor_right x) (fun y z => mul_xor_left y z x)
  intro b hb
  exact byte_ext (fun x => mul x b) (mul b) (fun x y => mul_xor_left x y b)
    (mul_xor_right b) (fun a ha => comm_table a ha b hb) x

private theorem assoc_table : ∀ a ∈ basis, ∀ b ∈ basis, ∀ c ∈ basis,
    mul (mul a b) c = mul a (mul b c) := by decide +kernel

theorem mul_assoc_byte (a b c : Byte) : mul (mul a b) c = mul a (mul b c) := by
  apply byte_ext (fun a => mul (mul a b) c) (fun a => mul a (mul b c))
    (by intro x y; simp only [mul_xor_left])
    (fun x y => mul_xor_left x y (mul b c))
  intro i hi
  apply byte_ext (fun b => mul (mul i b) c) (fun b => mul i (mul b c))
    (by intro x y; simp only [mul_xor_left, mul_xor_right])
    (by intro x y; simp only [mul_xor_left, mul_xor_right])
  intro j hj
  exact byte_ext (mul (mul i j)) (fun c => mul i (mul j c))
    (mul_xor_right (mul i j)) (by intro x y; simp only [mul_xor_right])
    (assoc_table i hi j hj) c

/-- The concrete byte arithmetic makes a helper trace on a degree-one
evaluation exactly the sum of its two row-coordinate traces. -/
theorem degree_one_trace (u x a b : Byte) :
    tracePair u (a ^^^ mul x b) = (tracePair u a ^^ tracePair (mul x u) b) := by
  rw [tracePair_add]
  simp only [tracePair, mul_comm_byte x u, mul_assoc_byte]

private def inversePower (x : Byte) : Nat → Byte
  | 0 => 1
  | n+1 => let y := mul x (inversePower x n); mul y y

set_option maxRecDepth 10000 in
/-- Each nonzero byte has a multiplicative inverse under the encoded product. -/
theorem byte_inverse : ∀ x : Byte, x ≠ 0 → mul x (inversePower x 7) = 1 := by decide +kernel

theorem byte_one : ∀ x : Byte, mul 1 x = x := by decide +kernel

abbrev Message₂ := Byte × Byte
abbrev BitRead := Message₂ → Bool

def readRow (r : Row 2) (m : Message₂) : Bool :=
  tracePair (r 0) m.1 ^^ tracePair (r 1) m.2

def addRead (s t : BitRead) (m : Message₂) : Bool := s m ^^ t m

def localRead (xu : Byte × Byte) (m : Message₂) : Bool :=
  tracePair xu.2 (m.1 ^^^ mul xu.1 m.2)

theorem read_row (x u : Byte) : readRow (row 2 x u) = localRead (x,u) := by
  funext m
  exact (degree_one_trace u x m.1 m.2).symm

private theorem trace_zero_left (x : Byte) : tracePair 0 x = false := by
  rw [tracePair, mul_comm_byte 0 x, mul_zero_right]; rfl

private theorem trace_zero_right (x : Byte) : tracePair x 0 = false := by
  rw [tracePair, mul_zero_right]; rfl

private theorem read_zero : readRow (fun _ => 0) = fun _ => false := by
  funext m
  simp only [readRow, trace_zero_left, Bool.xor_self]

private theorem read_add (r s : Row 2) : readRow (rowAdd r s) = addRead (readRow r) (readRow s) := by
  funext m
  simp only [readRow, rowAdd, tracePair, addRead, mul_xor_left, BitVec.getLsbD_xor]
  simp only [Bool.xor_assoc, Bool.xor_left_comm]

/-- Rows are equal exactly when their binary functions agree on all affine messages. -/
theorem readRow_injective : Function.Injective readRow := by
  intro r s h
  have h₀ : r 0 = s 0 := tracePair_injective (by
    funext x
    simpa only [readRow, trace_zero_right, Bool.xor_false, Bool.false_xor] using congrFun h (x,0))
  have h₁ : r 1 = s 1 := tracePair_injective (by
    funext x
    simpa only [readRow, trace_zero_right, Bool.xor_false, Bool.false_xor] using congrFun h (0,x))
  funext i
  fin_cases i <;> assumption

private theorem read_span {rs : List (Row 2)} {v : Row 2}
    (h : Span (fun _ => 0) rowAdd rs v) :
    Span (fun _ => false) addRead (rs.map readRow) (readRow v) := by
  induction h with
  | nil => rw [read_zero]; exact .nil
  | skip _ ih => exact .skip ih
  | take _ ih => rw [read_add]; exact .take ih

private theorem reflect_read {rs : List (Row 2)} {g : BitRead}
    (h : Span (fun _ => false) addRead (rs.map readRow) g) :
    ∃ r, Span (fun _ => 0) rowAdd rs r ∧ readRow r = g := by
  induction rs generalizing g with
  | nil => cases h; exact ⟨_, .nil, read_zero⟩
  | cons r rs ih =>
    cases h with
    | skip h =>
      obtain ⟨s,hs,he⟩ := ih h
      exact ⟨s, .skip hs, he⟩
    | take h =>
      obtain ⟨s,hs,he⟩ := ih h
      exact ⟨_, .take hs, by rw [read_add, he]⟩

/-- Model equivalence for every k=2 instance: a plan meets the coefficient-row
criterion iff XORs of its downloaded bits recover every target trace, as
functions on *all* ordered pairs of message symbols. -/
theorem valid_iff_downloads (A : List Byte) (a : Byte) (p : List (Byte × Byte)) :
    Valid A 2 a p ↔ (∀ xu ∈ p, xu.1 ∈ A ∧ xu.1 ≠ a) ∧
      ∀ c : Byte, Span (fun _ => false) addRead (p.map localRead) (localRead (a,c)) := by
  let rs := p.map fun (xu : Byte × Byte) => row 2 xu.1 xu.2
  have maps : rs.map readRow = p.map localRead := by
    simp only [rs, List.map_map, Function.comp_def]
    exact List.map_congr_left (fun (xu : Byte × Byte) _ => read_row xu.1 xu.2)
  refine ⟨fun h => ⟨h.1, fun c => ?_⟩, fun h => ⟨h.1, fun c => ?_⟩⟩
  · rw [← maps, ← read_row]
    exact read_span (h.2 c)
  · have hh := h.2 c
    rw [← maps, ← read_row] at hh
    obtain ⟨r,hr,he⟩ := reflect_read hh
    rw [readRow_injective he] at hr
    exact hr

end DinhRepair
