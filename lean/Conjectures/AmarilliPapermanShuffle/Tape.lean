import Conjectures.AmarilliPapermanShuffle.Proof

namespace PairShuffle.Tape

private theorem run_add (a b : Nat) (s : Config) :
    run (a+b) s = run b (run a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => simpa only [Nat.succ_add,run] using ih (tick s)

private def letters : List Token → Nat
  | [] => 0
  | t::ts => (if t.isSome then 1 else 0) + letters ts

private theorem letters_tokens (ls : List (List Bool)) : letters (tokens ls) = total ls := by
  have word (w : List Bool) (ts : List Token) :
      letters (w.map some ++ none :: ts) = w.length + letters ts := by
    induction w with
    | nil => simp [letters]
    | cons y ys ih => simp [letters,ih]; omega
  induction ls with
  | nil => rfl
  | cons w ws ih =>
    change letters ((w.map some ++ [none]) ++ tokens ws) = w.length + total ws
    simp only [List.append_assoc,List.cons_append,List.nil_append,word,ih]

private theorem count_pass (ts l : List Token) (n : Nat) :
    run ts.length ⟨.count (decide (n%2=1)),l,ts,n/2,fun _ => false⟩ =
      ⟨.count (decide ((n+letters ts)%2=1)),ts.reverse ++ l,[],(n+letters ts)/2,fun _ => false⟩ := by
  induction ts generalizing l n with
  | nil => simp [letters,run] <;> rfl
  | cons t ts ih =>
    cases t with
    | none => simpa [letters,run,tick,List.reverse_cons,List.append_assoc] using ih (none::l) n
    | some y =>
      have flip : (!decide (n%2=1)) = decide ((n+1)%2=1) := by
        by_cases hn : n%2=1 <;> simp [hn] <;> omega
      have half : (if n%2=1 then n/2+1 else n/2) = (n+1)/2 := by
        split <;> rename_i h <;> simp_all <;> omega
      simpa [letters,run,tick,flip,half,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
        ih (some y::l) (n+1)

private theorem back_input (l r : List Token) (h : Nat) :
    run l.length ⟨.backInput,l,r,h,fun i => i == h⟩ = ⟨.backInput,[],l.reverse ++ r,h,fun i => i == h⟩ := by
  induction l generalizing r with
  | nil => rfl
  | cons t l ih => simpa [run,tick,List.reverse_cons,List.append_assoc] using ih (t::r)

private theorem back_work (h : Nat) (g : Bool) (l r : List Token) (m : Nat → Bool) :
    run (h+1) ⟨.backWork g,l,r,h,m⟩ = ⟨.check none g,l,r,0,m⟩ := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih

private def good (s : Registers Bool) (h : Nat) := decide (s.peak ≤ h ∧ s.need ≤ h)

-- A delimiter returns the work head to its left end. The charge for this
-- return is paid by the preceding right moves.
private theorem second (ts l : List Token) (s : Registers Bool) (h : Nat) :
    ∃ k ≤ 3*ts.length+s.need+1,
      (run k ⟨.check s.pending (good s h),l,ts,s.need,fun i => i == h⟩).q =
        .done (good (scan allowed ts s) h) := by
  induction ts generalizing l s with
  | nil => exact ⟨1,by simp, rfl⟩
  | cons t ts ih =>
    let s' := step allowed s t
    obtain ⟨k,bound,ih'⟩ := ih (t::l) s'
    change _ ≤ 3*ts.length+s'.need+1 at bound

    cases t with
    | none =>
      have g : good s' h = good s h := by simp [good,s',step,Nat.max_le]
      have first : run (1+(s.need+1)) ⟨.check s.pending (good s h),l,none::ts,s.need,fun i => i == h⟩ =
          ⟨.check s'.pending (good s' h),none::l,ts,s'.need,fun i => i == h⟩ := by
        rw [run_add]
        simpa [run,tick,s',step,g,good,Nat.max_le] using back_work s.need (good s h) (none::l) ts (fun i => i == h)
      refine ⟨1+(s.need+1)+k,?_,?_⟩
      · simp [s',step] at bound
        simp only [List.length_cons]; omega
      · rw [run_add,first]; exact ih'
    | some y =>
      have first : tick ⟨.check s.pending (good s h),l,some y::ts,s.need,fun i => i == h⟩ =
          ⟨.check s'.pending (good s' h),some y::l,ts,s'.need,fun i => i == h⟩ := by
        have advance : (good s h && !(s.need == h)) =
            decide (s.peak ≤ h ∧ s.need+1 ≤ h) := by
          apply Bool.eq_iff_iff.mpr
          simp [good]; omega
        cases hp : s.pending with
        | none => simp [tick,s',step,hp,good] at *; exact advance
        | some x =>
          cases ha : allowed x y <;> simp [tick,s',step,hp,ha,good] at * <;> exact advance
      refine ⟨k+1,?_,?_⟩
      · have v : s'.need ≤ s.need+1 := by
          cases hp : s.pending with
          | none => simp [s',step,hp]
          | some x => cases ha : allowed x y <;> simp [s',step,hp,ha]
        simp only [List.length_cons]; omega
      · change (run k (tick _)).q = _
        rw [first]; exact ih'

/-- Starting on the explicit tuple encoding, a deterministic two-tape
machine halts in at most 6m+6 unit moves and accepts exactly the legal inputs. -/
theorem decides (ls : List (List Bool)) :
    let ts := tokens ls
    ∃ k ≤ 6*ts.length+6, ∃ answer,
      (run k ⟨.count false,[],ts,0,fun _ => false⟩).q = .done answer ∧
      (answer = true ↔ Run allowed ls) := by
  let ts := tokens ls
  let n := total ls
  change ∃ k ≤ 6*ts.length+6, ∃ answer, (run k _).q = .done answer ∧ _
  have nle : n ≤ ts.length := by rw [show ts.length = n+ls.length from token_count ls]; omega
  have a := count_pass ts [] 0
  simp [ts,letters_tokens] at a
  change run ts.length _ = ⟨.count (decide (n%2=1)),ts.reverse,[],n/2,fun _ => false⟩ at a
  by_cases odd : n%2=1
  · refine ⟨ts.length+1,by omega,false,?_,?_⟩
    · rw [run_add,a]; simp [run,tick,odd]
    · rw [shuffle_iff allowed (by intro x y; cases x <;> cases y <;> decide)]
      simp; intro h eq; change n=2*h at eq; omega
  · have b := back_input ts.reverse [] (n/2)
    simp at b
    have c := back_work (n/2) true [] ts (fun i => i == n/2)
    obtain ⟨k,hk,hq⟩ := second ts [] init (n/2)
    have bound : k ≤ 3*ts.length+1 := by simpa [init] using hk
    refine ⟨ts.length+1+ts.length+1+(n/2+1)+k,by omega,good (scan allowed ts init) (n/2),?_,?_⟩
    · rw [run_add _ k, run_add _ (n/2+1), run_add (ts.length+1+ts.length) 1,
          run_add (ts.length+1) ts.length, run_add ts.length 1, a]
      rw [show decide (n%2=1) = false from decide_eq_false odd]
      change (run k (run (n/2+1) (run 1 (run ts.length ⟨.backInput,ts.reverse,[],n/2,fun i => i == n/2⟩)))).q = _
      rw [b]
      change (run k (run (n/2+1) ⟨.backWork true,[],ts,n/2,fun i => i == n/2⟩)).q = _
      rw [c]; simpa [good,init] using hq
    · have correct := machine_correct ls
      have s := scan_eq allowed ls 0 0
      change scan allowed ts init = _ at s
      rw [s] at correct ⊢
      simpa [output,good,Nat.zero_max,show total ls%2=0 by change n%2=0; omega,n] using correct

end PairShuffle.Tape

namespace PairShuffle

theorem tractability : Conjecture := ⟨counter_certificate, Tape.decides⟩

end PairShuffle
