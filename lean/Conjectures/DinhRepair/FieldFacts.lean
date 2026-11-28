import Conjectures.DinhRepair.Statement
import Mathlib.Tactic

namespace DinhRepair

/-- Dot product with the chosen binary coordinate mask. -/
private def parityN (m x : Byte) : Nat → Bool
  | 0 => false
  | n+1 => parityN m x n ^^ (m.getLsbD n && x.getLsbD n)

private def parity (m x : Byte) := parityN m x 8

private theorem masked_xor (m a b : Bool) : (m && (a ^^ b)) = ((m && a) ^^ (m && b)) := by
  cases m <;> cases a <;> cases b <;> rfl

private theorem exchange : ∀ a b c d : Bool,
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide

private theorem parityN_xor (m a b : Byte) (n : Nat) :
    parityN m (a ^^^ b) n = (parityN m a n ^^ parityN m b n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [parityN, ih, BitVec.getLsbD_xor, masked_xor]; apply exchange

private theorem parity_xor (m a b : Byte) :
    parity m (a ^^^ b) = (parity m a ^^ parity m b) := parityN_xor m a b 8

/-- A nonzero binary functional annihilating the line t·F16. -/
private def mask (t : Byte) : Byte :=
  (#[
  1, 26, 21, 19, 18, 13, 23, 6, 1, 18, 26, 26, 28, 18, 12, 9,
  2, 14, 1, 7, 21, 5, 21, 28, 6, 4, 1, 28, 3, 19, 19, 6,
  5, 18, 13, 3, 2, 18, 14, 13, 18, 6, 4, 7, 18, 21, 6, 21,
  12, 6, 9, 4, 2, 5, 6, 14, 7, 21, 23, 21, 23, 9, 12, 3,
  4, 2, 1, 3, 26, 26, 7, 14, 5, 13, 1, 23, 13, 23, 26, 26,
  1, 2, 12, 18, 9, 7, 14, 18, 1, 4, 18, 9, 12, 5, 18, 3,
  3, 14, 12, 28, 19, 2, 9, 19, 5, 9, 4, 13, 12, 7, 13, 28,
  14, 23, 18, 4, 28, 2, 18, 23, 28, 19, 19, 18, 3, 5, 7, 18,
  9, 28, 5, 23, 2, 23, 7, 3, 21, 4, 21, 13, 14, 28, 13, 9,
  4, 12, 26, 26, 2, 7, 28, 5, 26, 26, 28, 3, 21, 14, 21, 12,
  2, 12, 5, 4, 3, 21, 1, 21, 19, 13, 14, 19, 13, 7, 1, 12,
  2, 21, 9, 21, 1, 19, 19, 5, 3, 23, 4, 14, 1, 9, 7, 23,
  7, 6, 13, 12, 3, 2, 6, 13, 23, 4, 5, 14, 19, 12, 23, 19,
  4, 19, 19, 7, 9, 2, 26, 26, 3, 6, 14, 9, 26, 26, 6, 5,
  13, 2, 28, 4, 1, 13, 9, 3, 6, 9, 5, 7, 1, 14, 28, 6,
  6, 2, 23, 12, 23, 28, 1, 6, 7, 28, 4, 3, 14, 12, 1, 5
  ] : Array Byte)[t.toNat]!

theorem mul_zero_left : ∀ u : Byte, mul 0 u = 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem traceCheck :
    ∀ x ∈ subfield 16, x ≠ 0 → ∀ u : Byte,
      (mul x u = 0 → u = 0) ∧ parity (mask (mul x u)) u = false := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem properCheck : ∀ t : Byte, ∃ c : Byte, parity (mask t) c = true := by
  decide +kernel

theorem fieldObstruction (t : Byte) :
    ∃ P : Byte → Prop, P 0 ∧ (∀ a b : Byte, P a → P b → P (a ^^^ b)) ∧
      (∃ c : Byte, ¬ P c) ∧ (∀ x u : Byte, x ∈ subfield 16 → x ≠ 0 →
        mul x u = 0 ∨ mul x u = t → P u) := by
  have hz : ∀ m : Byte, parity m 0 = false := by decide +kernel
  have z := hz (mask t)
  refine ⟨fun u => parity (mask t) u = false, z, ?_, ?_, ?_⟩
  · intro a b ha hb
    change parity (mask t) (a ^^^ b) = false
    rw [parity_xor, ha, hb]
    rfl
  · obtain ⟨c,hc⟩ := properCheck t
    exact ⟨c, by simpa [hc]⟩
  · intro x u hx hx0 h
    obtain ⟨hinj, hv⟩ := traceCheck x hx hx0 u
    rcases h with h | h
    · simpa [hinj h] using z
    · simpa only [h] using hv

end DinhRepair
