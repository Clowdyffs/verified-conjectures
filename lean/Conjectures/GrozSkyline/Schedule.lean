import Conjectures.GrozSkyline.Cost

namespace SkylineAudit.Schedule
open SkylineAudit.Cost

/-- The argument of a pass is a batch-size exponent e; the budget is
min n (2^e). Try e=2^j, starting at j=0. Even the last attempt is executed. -/
def go {α : Type} (pass : Nat → Option α × Nat) : Nat → Nat → Option α × Nat
  | 0, j => pass (2^j)
  | fuel+1, j =>
    let (out,c) := pass (2^j)
    match out with
    | some a => (some a,c)
    | none =>
      let (answer,tail) := go pass fuel (j+1)
      (answer,c+tail)

def run {α : Type} (n : Nat) (pass : Nat → Option α × Nat) : Option α × Nat :=
  go pass n 0

/-- The output is that of an actually successful pass. Charge every attempt
up to and including success; if it was not the first, its predecessor failed. -/
private theorem go_spec {α : Type} (pass : Nat → Option α × Nat) (K : Nat)
    (cost : ∀ j, (pass (2^j)).2 ≤ K*2^j) (fuel j : Nat)
    (last : (pass (2^(j+fuel))).1.isSome = true) :
    ∃ t a, (go pass fuel j).1 = some a ∧ (pass (2^t)).1 = some a ∧
      (t = j ∨ ∃ k, t = k+1 ∧ (pass (2^k)).1 = none) ∧
      (go pass fuel j).2 + K*2^j ≤ 2*(K*2^t) := by
  induction fuel generalizing j with
  | zero =>
    cases h : (pass (2^j)).1 with
    | none => simp [h] at last
    | some a =>
      refine ⟨j,a,h,h,Or.inl rfl,?_⟩
      have := cost j
      change (pass (2^j)).2 + K*2^j ≤ _
      omega
  | succ fuel ih =>
    cases h : (pass (2^j)).1 with
    | some a =>
      refine ⟨j,a,?_,h,Or.inl rfl,?_⟩
      · simp [go,h]
      · simp [go,h]
        have := cost j
        omega
    | none =>
      have finalTail : (pass (2^(j+1+fuel))).1.isSome = true := by
        simpa only [Nat.add_assoc,Nat.add_comm 1 fuel] using last
      obtain ⟨t,a,ans,hit,prev,cap⟩ := ih (j+1) finalTail
      refine ⟨t,a,?_,hit,?_,?_⟩
      · simpa [go,h] using ans
      · rcases prev with first | prev
        · exact Or.inr ⟨j,first,h⟩
        · exact Or.inr prev
      · simp only [go,h]
        have := cost j
        rw [Nat.pow_succ,← Nat.mul_assoc] at cap
        omega

/-- First-success restart with an unknown skyline cardinality. Its result is
a successful concrete pass's exact output. The factor K absorbs linear n*d. -/
theorem run_spec {α : Type} (pass : Nat → Option α × Nat) (n h K : Nat)
    (within : h ≤ n) (positive : 0 < h)
    (success : ∀ e, 0 < e → ((pass e).1.isSome = true ↔ h ≤ budget n e))
    (perPass : ∀ e, 0 < e → (pass e).2 ≤ K*e) :
    ∃ e a, (run n pass).1 = some a ∧ (pass e).1 = some a ∧
      (run n pass).2 ≤ 4*K*(1+h.log2) := by
  have last : (pass (2^(0+n))).1.isSome = true := by
    simp only [Nat.zero_add]
    apply (success _ (Nat.two_pow_pos _)).2
    apply Nat.le_min.mpr
    exact ⟨within, Nat.le_trans within
      (Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self ..)) (Nat.le_of_lt (Nat.lt_two_pow_self ..)))⟩
  obtain ⟨t,a,ans,hit,stop,total⟩ := go_spec pass K
    (fun i => perPass _ (Nat.two_pow_pos _)) n 0 last
  have top : 2^t ≤ 2*(1+h.log2) := by
    rcases stop with rfl | ⟨j,rfl,fail⟩
    · simp; omega
    · have notEnough : ¬h ≤ budget n (2^j) := by
        intro enough
        have := (success _ (Nat.two_pow_pos _)).2 enough
        simp [fail] at this
      have old : 2^(2^j) ≤ h := by unfold budget at notEnough; omega
      have e : 2^j ≤ h.log2 := (Nat.le_log2 (by omega)).2 old
      rw [Nat.pow_succ]
      omega
  refine ⟨2^t,a,ans,hit,?_⟩
  calc (run n pass).2 ≤ 2*(K*2^t) := by dsimp [run]; omega
       _ ≤ 2*(K*(2*(1+h.log2))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K top)
       _ = 4*K*(1+h.log2) := by grind

#print axioms run_spec
end SkylineAudit.Schedule
