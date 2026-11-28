import Conjectures.TarjanCompression.Statement

namespace DirectCompression

private theorem big (k j : Nat) : j + 1 ≤ row k j := by
  induction k generalizing j with
  | zero =>
    change j + 1 ≤ 2^j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  | succ k ih =>
    induction j with
    | zero => simp [row]
    | succ j h =>
      change j+1+1 ≤ (row k)^[j+1] 2
      rw [Function.iterate_succ_apply']
      exact le_trans (Nat.succ_le_succ h) (ih _)

private theorem twice_le_pow (s : Nat) (hs : 1 ≤ s) : 2*s ≤ 2^s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  induction n with
  | zero => decide
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.add_one, pow_succ]
    omega

theorem direct {valid : Sample → Prop} (h : Recurrence valid) (k j : Nat)
    (hj : 0 < j) (x : Sample) (hx : valid x) (hh : x.height ≤ row k j) :
    x.cost ≤ (k+1)*x.paths + 4*x.mass*j := by
  induction k generalizing j x with
  | zero =>
    change x.height ≤ 2^j at hh
    by_cases small : x.height ≤ j
    · have ht := h.trivialCost x hx
      have hl : x.height-1 ≤ j := by omega
      nlinarith [Nat.mul_le_mul_left (2*x.mass) hl]
    · obtain ⟨b,t,hb,ht,bh,th,bm,tm,pm,c⟩ := h.cut x j hx (by omega)
      have cb := h.trivialCost b hb
      have ct := h.trivialCost t ht
      have bb := Nat.mul_le_mul bm (show b.height-1 ≤ j-1 by omega)
      have tt := Nat.mul_le_mul_left t.mass (show t.height-1 ≤ 2^j by omega)
      rw [pow_succ] at tm
      have jj : j-1+1=j := by omega
      nlinarith [congrArg (fun a => x.mass*a) jj, Nat.mul_le_mul_left x.mass (show 1 ≤ j by omega)]
  | succ k outer =>
    induction j generalizing x with
    | zero => omega
    | succ j inner =>
      cases j with
      | zero =>
        change x.height ≤ (row k)^[1] 2 at hh
        simp at hh
        by_cases small : x.height ≤ 1
        · have ht := h.trivialCost x hx
          simp [show x.height-1=0 by omega] at ht
          omega
        · obtain ⟨b,t,hb,ht,bh,th,bm,tm,pm,c⟩ := h.cut x 1 hx (by omega)
          have cb := h.trivialCost b hb
          simp [show b.height-1=0 by omega] at cb
          have ct := outer 2 (by decide) t ht (by omega)
          norm_num at tm
          nlinarith [Nat.mul_le_mul_left (k+1) (show t.paths ≤ x.paths by omega)]
      | succ j =>
        let s := row (k+1) (j+1)
        have hs : 1 ≤ s := by have := big (k+1) (j+1); dsimp [s]; omega
        have hr : row (k+1) (j+1+1) = row k s := by
          exact Function.iterate_succ_apply' (row k) (j+1) 2
        rw [hr] at hh
        by_cases small : x.height ≤ s
        · have z := inner (by omega) x hx small
          nlinarith
        · obtain ⟨b,t,hb,ht,bh,th,bm,tm,pm,c⟩ := h.cut x s hx (by omega)
          have cb := inner (by omega) b hb bh
          have ct := outer s (by omega) t ht (by omega)
          have pd := Nat.mul_le_mul_left t.mass (twice_le_pow s hs)
          rw [pow_succ] at tm
          nlinarith [Nat.mul_le_mul_right (j+1) bm, Nat.mul_le_mul_left (k+2) pm]

private theorem increasing (k : Nat) : StrictMono (row k) := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases k with
  | zero =>
    change 2^j < 2^(j+1)
    rw [pow_succ]
    have := Nat.two_pow_pos j
    omega
  | succ k =>
    change (row k)^[j] 2 < (row k)^[j+1] 2
    rw [Function.iterate_succ_apply']
    exact big k _

private theorem levelGrowth (k : Nat) : k+2 ≤ row k 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change k+1+2 ≤ row k (row k 2)
    exact le_trans (Nat.succ_le_succ ih) (big k _)



private theorem levelExists (h j : Nat) (hj : 0 < j) : ∃ k, h < row k j := by
  refine ⟨h+1, ?_⟩
  have g := levelGrowth h
  have eqn : row (h+1) 1 = row h 2 := rfl
  have order := (increasing (h+1)).monotone (show 1 ≤ j by omega)
  omega

theorem inverseBound {valid : Sample → Prop} (h : Recurrence valid)
    (x : Sample) (hx : valid x) (height : x.height ≤ Nat.clog 2 x.mass) :
    x.cost ≤ alpha x.paths x.mass * x.paths + 4*(x.mass + x.paths) := by
  let j := density x.paths x.mass
  have hj : 0 < j := by dsimp [j, density]; omega
  let witness := levelExists (Nat.clog 2 x.mass) j hj
  have cap := Nat.find_spec witness
  have bound := direct h (Nat.find witness) j hj x hx (by omega)
  have massBound : x.mass*j ≤ x.mass + x.paths := by
    dsimp [j, density]
    have ratio := Nat.div_mul_le_self x.paths x.mass
    rw [Nat.mul_comm] at ratio
    rcases le_total 1 (x.paths/x.mass) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h, Nat.mul_one]; omega
  have eqn : alpha x.paths x.mass = 1 + Nat.find witness := by
    unfold alpha
    congr 1
    apply le_antisymm
    · exact Nat.sInf_le cap
    · exact Nat.find_min' witness (Nat.sInf_mem witness)
  rw [eqn]
  nlinarith

theorem resolution : Resolution := fun _ h _ hx ht => inverseBound h _ hx ht

theorem examples : row 0 3 = 8 ∧ row 1 2 = 16 ∧ row 2 1 = 16 := by decide

/-- A nonzero-mass sample admissible for the recurrence. -/
theorem singleLeaf : Recurrence (· = ⟨0,1,1,0⟩) := by
  constructor
  · rintro _ rfl
    decide
  · rintro _ s rfl hs
    exact (Nat.not_lt_zero _ hs).elim

#print axioms resolution
#print axioms direct
#print axioms inverseBound
end DirectCompression
