import Conjectures.DinhRepair.Statement

namespace DinhRepair

/-! One pair (helper, trace weight) is one downloaded bit. Each certificate
also specifies eight masks, one for each standard basis weight of the target.
We check every target trace by taking XORs of the indicated masks. -/

private abbrev Certificate := List (Byte × Byte) × List Nat

/-- Entry i is the subset decoding the trace of the target with weight 2^i. -/
private def decodeMask : List Nat → Byte → Nat
  | [], _ => 0
  | m :: ms, c =>
      (if c.getLsbD 0 then m else 0) ^^^ decodeMask ms (c >>> 1)

private def select {k : Nat} : List (Row k) → Nat → Row k
  | [], _ => fun _ => 0
  | v :: vs, m =>
      let tail := select vs (m / 2)
      if m.testBit 0 then rowAdd v tail else tail

private theorem select_mem {k : Nat} (vs : List (Row k)) (m : Nat) :
    Span (fun _ => 0) rowAdd vs (select vs m) := by
  induction vs generalizing m with
  | nil => exact .nil
  | cons v vs ih =>
    simp only [select]
    split
    · exact .take (ih _)
    · exact .skip (ih _)

private def planRows (p : List (Byte × Byte)) : List (Row 2) :=
  p.map (fun xu => row 2 xu.1 xu.2)

private def Checked (A : List Byte) (b : Nat) (cert : Byte → Certificate) : Prop :=
  ∀ a ∈ A,
    (cert a).1.length ≤ b ∧
    (∀ xu ∈ (cert a).1, xu.1 ∈ A ∧ xu.1 ≠ a) ∧
    ∀ (c : Byte) (i : Fin 2),
      select (planRows (cert a).1) (decodeMask (cert a).2 c) i = row 2 a c i

private theorem realizes {A b cert} (h : Checked A b cert) (a : Byte) (ha : a ∈ A) :
    ∃ p, Valid A 2 a p ∧ p.length ≤ b := by
  obtain ⟨len, avail, decoder⟩ := h a ha
  refine ⟨(cert a).1, ⟨avail, ?_⟩, len⟩
  intro c
  have eq := funext (decoder c)
  rw [← eq]
  exact select_mem _ _

/-- Nine offsets δ = 1,…,9, with weights δ⁻¹.
Each decoding mask has even weight, cancelling the slope after recentering. -/
private def isalSixteen (a : Byte) : Certificate :=
  ([(a ^^^ 1, 1), (a ^^^ 2, 142), (a ^^^ 3, 244), (a ^^^ 4, 71),
    (a ^^^ 5, 167), (a ^^^ 6, 122), (a ^^^ 7, 186), (a ^^^ 8, 173),
    (a ^^^ 9, 157)],
   [39, 221, 450, 77, 504, 120, 278, 374])

/-- All five helpers send two bits, one of weight δ⁻¹ and one of weight wδ⁻¹.
The offset and inverse pairs for the six erasures fall into three pairs under
translation by 1. -/
private def isalSix (a : Byte) : Certificate :=
  let (offsets, ms) : Certificate :=
    if a.toNat < 2 then
      ([(1,1), (2,142), (3,244), (4,71), (5,167)],
       [645, 685, 544, 514, 500, 387, 204, 15])
    else if a.toNat < 4 then
      ([(1,1), (2,142), (3,244), (6,122), (7,186)],
       [85, 125, 245, 215, 1000, 537, 335, 15])
    else
      ([(1,1), (4,71), (5,167), (6,122), (7,186)],
       [57, 990, 51, 437, 175, 340, 1000, 680])
  let w : Byte := if a.toNat < 4 then 10 else 4
  (offsets.flatMap (fun (d, inv) => [(a ^^^ d, inv), (a ^^^ d, mul w inv)]), ms)

/-- Helper pairs in the printed subfield order. The nuisance weights are 1,2,
and, where needed, 4. Dependent rows have been omitted. -/
private def subSix (a : Byte) : Certificate :=
  match a.toNat with
  | 0 =>
    ([(1,1), (152,11), (78,69), (10,221), (153,220),
      (1,2), (152,22), (78,138), (10,167), (153,165)],
     [24, 768, 204, 771, 172, 599, 201, 931])
  | 1 =>
    ([(0,1), (152,220), (78,147), (10,152), (153,11),
      (0,2), (152,165), (78,59), (10,45), (153,22)],
     [29, 928, 884, 945, 340, 600, 894, 753])
  | 152 =>
    ([(0,11), (1,220), (78,215), (10,68), (153,1),
      (0,22), (1,165), (78,179), (10,136), (153,2)],
     [23, 736, 970, 753, 490, 108, 965, 785])
  | 78 =>
    ([(0,69), (1,147), (152,215), (10,146), (0,138),
      (1,59), (152,179), (10,57), (0,9), (152,123), (10,114)],
     [10, 160, 1526, 1546, 1743, 159, 1520, 1642])
  | 10 =>
    ([(0,221), (1,152), (152,68), (78,146), (153,79),
      (0,167), (1,45), (152,136), (78,57), (153,158)],
     [30, 960, 763, 970, 955, 591, 742, 106])
  | 153 =>
    ([(0,220), (1,11), (152,1), (10,79), (0,165),
      (1,22), (152,2), (10,158), (0,87), (1,44), (152,4)],
     [853, 1599, 922, 1593, 1018, 57, 912, 1689])
  | _ => ([], [])

/-- The full subfield is additive, so translating the zero-erasure schedule
from the shorter list supplies all sixteen schedules. -/
private def subSixteen (a : Byte) : Certificate :=
  let (base, ms) := subSix 0
  (base.map (fun (d, u) => (a ^^^ d, u)), ms)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem isal_upper (a : Byte) (ha : a ∈ isal 16) :
    ∃ p, Valid (isal 16) 2 a p ∧ p.length ≤ 9 := by
  apply realizes (cert := isalSixteen) _ a ha
  unfold Checked
  decide +kernel

theorem isal_upper_six (a : Byte) (ha : a ∈ isal 6) :
    ∃ p, Valid (isal 6) 2 a p ∧ p.length ≤ 10 := by
  apply realizes (cert := isalSix) _ a ha
  unfold Checked
  decide +kernel

theorem subfield_upper_six (a : Byte) (ha : a ∈ subfield 6) :
    ∃ p, Valid (subfield 6) 2 a p ∧ p.length ≤ 11 := by
  apply realizes (cert := subSix) _ a ha
  unfold Checked
  decide +kernel

theorem subfield_upper (a : Byte) (ha : a ∈ subfield 16) :
    ∃ p, Valid (subfield 16) 2 a p ∧ p.length ≤ 10 := by
  apply realizes (cert := subSixteen) _ a ha
  unfold Checked
  decide +kernel

end DinhRepair
