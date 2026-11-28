import Conjectures.AmarilliPapermanShuffle.Statement

namespace PairShuffle
variable {α : Type} (P : α → α → Bool)

/-- A tiling of one chain with exact count of allowed internal pairs. -/
inductive Tiling (P : α → α → Bool) : List α → Nat → Prop
  | nil : Tiling P [] 0
  | single {xs k} (x : α) : Tiling P xs k → Tiling P (x :: xs) k
  | pair {x y xs k} : P x y = true → Tiling P xs k →
      Tiling P (x :: y :: xs) (k+1)

def greedy : List α → Nat
  | [] | [_] => 0
  | x :: y :: xs =>
    if P x y then greedy xs + 1 else greedy (y :: xs)

private theorem drop_first {x : α} {xs k} (h : Tiling P (x :: xs) k) :
    ∃ j, Tiling P xs j ∧ k ≤ j+1 := by
  cases h with
  | single _ t => exact ⟨_, t, by omega⟩
  | pair _ t => exact ⟨_, .single _ t, by omega⟩

theorem greedy_max : ∀ (xs : List α) (k : Nat), Tiling P xs k → k ≤ greedy P xs
  | [], _, .nil => Nat.zero_le _
  | [_], _, .single _ .nil => Nat.zero_le _
  | x :: y :: xs, k, h => by
    cases h with
    | single _ t =>
      simp only [greedy]
      split
      · obtain ⟨j, u, hj⟩ := drop_first P t
        have := greedy_max xs j u
        omega
      · exact greedy_max (y :: xs) k t
    | pair ok u =>
      simp only [greedy, ok, ite_true]
      exact Nat.add_le_add_right (greedy_max xs _ u) 1

theorem greedy_realizes : ∀ (xs : List α) (k : Nat), k ≤ greedy P xs → Tiling P xs k
  | [], k, hk => by simp [greedy] at hk; subst k; exact .nil
  | [x], k, hk => by simp [greedy] at hk; subst k; exact .single x .nil
  | x :: y :: xs, k, hk => by
    simp only [greedy] at hk
    split at hk
    next ok =>
      cases k with
      | zero => exact .single _ (.single _ (greedy_realizes xs 0 (Nat.zero_le _)))
      | succ j => exact .pair ok (greedy_realizes xs j (by omega))
    next => exact .single _ (greedy_realizes (y::xs) k hk)

theorem total_perm {ls ms : List (List α)} (p : ls.Perm ms) : total ls = total ms := by
  induction p <;> simp_all [total] <;> omega

theorem total_ge {ls : List (List α)} {w} (hw : w ∈ ls) : w.length ≤ total ls := by
  induction ls with
  | nil => simp at hw
  | cons v vs ih =>
    simp only [List.mem_cons] at hw
    rcases hw with rfl | h
    · simp [total]
    · have := ih h; simp only [total]; omega

theorem zero_total {ls : List (List α)} (h : total ls = 0) : ∀ w ∈ ls, w = [] := by
  intro w hw
  have := total_ge hw
  exact List.length_eq_zero_iff.mp (by omega)

private theorem empty_total {ls : List (List α)} (h : ∀ w ∈ ls, w = []) : total ls = 0 := by
  induction ls with
  | nil => rfl
  | cons v vs ih =>
    have hv := h v (by simp)
    have hs := ih (fun w hw => h w (by simp [hw]))
    simp [total,hv,hs]

private theorem balanced_step (h : Nat) (ls : List (List α))
    (tot : total ls = 2*(h+1)) (cap : ∀ w ∈ ls, w.length ≤ h+1) :
    ∃ (x y : α) (xs ys : List α) (os : List (List α)), ls.Perm ((x::xs)::(y::ys)::os) ∧
       total (xs::ys::os) = 2*h ∧ ∀ w ∈ xs::ys::os, w.length ≤ h := by
  let cmp (a b : List α) := decide (b.length ≤ a.length)
  let sorted := ls.mergeSort cmp
  have p : ls.Perm sorted := (List.mergeSort_perm ls cmp).symm
  have ord : sorted.Pairwise (fun a b => b.length ≤ a.length) := by
    simpa [sorted, cmp] using List.pairwise_mergeSort (le := cmp)
      (by intro a b c; simp [cmp]; omega) (by intro a b; simp [cmp]; omega) ls
  have ts : total sorted = 2*(h+1) := (total_perm p).symm.trans tot
  have cs : ∀ w ∈ sorted, w.length ≤ h+1 := fun w hw => cap w (p.mem_iff.mpr hw)
  cases eq : sorted with
  | nil => simp [eq, total] at ts <;> omega
  | cons a rest =>
    cases rest with
    | nil =>
      have ca := cs a (by simp [eq])
      simp [eq, total] at ts <;> omega
    | cons b rest =>
      simp only [eq, List.pairwise_cons] at ord
      have oa := ord.1
      have ob := ord.2.1
      have ca := cs a (by simp [eq])
      have cb := cs b (by simp [eq])
      have ab := oa b (by simp)
      simp only [eq, total] at ts
      have pb : b ≠ [] := by
        intro hz
        subst b
        have hz : ∀ v ∈ rest, v = [] := by
          intro v hv
          exact List.length_eq_zero_iff.mp (by simpa using ob v hv)
        have := empty_total hz
        simp at ts
        omega
      cases b with
      | nil => contradiction
      | cons y ys =>
        cases a with
        | nil => simp at ab
        | cons x xs =>
          refine ⟨x, y, xs, ys, rest, eq ▸ p, ?_, ?_⟩
          · simp only [List.length_cons] at ts
            simp only [total]
            omega
          · intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | rfl | hw
            · simp at ca; omega
            · simp at cb; omega
            · have wb := ob w hw
              have wr := total_ge hw
              simp only [List.length_cons] at ca cb ab ts wb
              omega

theorem balanced (orient : ∀ x y, P x y = true ∨ P y x = true) (h : Nat) :
    ∀ ls, total ls = 2*h → (∀ w ∈ ls, w.length ≤ h) → Run P ls := by
  induction h with
  | zero =>
    intro ls ht _
    exact .empty (zero_total (by omega))
  | succ h ih =>
    intro ls ht hc
    obtain ⟨x,y,xs,ys,os,perm,nt,nc⟩ := balanced_step h ls ht hc
    exact .rearrange perm.symm (.distinct (orient x y) (ih _ nt nc))

private theorem tile_bound {w k} (t : Tiling P w k) : 2*k ≤ w.length := by
  induction t <;> simp_all <;> omega

private theorem extract_nonempty (ls : List (List α)) (h : 0 < total ls) :
    ∃ (y : α) (ys : List α) (os : List (List α)), ls.Perm ((y::ys)::os) := by
  classical
  apply Classical.byContradiction
  intro no
  have : total ls = 0 := empty_total (by
    intro v hv
    cases v with
    | nil => rfl
    | cons y ys =>
      exact False.elim (no ⟨y, ys, _, List.perm_cons_erase hv⟩))
  omega

theorem tile_run (orient : ∀ x y, P x y = true ∨ P y x = true)
    {w k} (tile : Tiling P w k) :
    ∀ ls, total ls + 2*k = w.length → Run P (w :: ls) := by
  induction tile with
  | nil =>
    intro ls ht
    exact .empty (zero_total (by simpa [total] using ht))
  | single x t ih =>
    rename_i xs k
    intro ls ht
    have limit := tile_bound P t
    simp only [List.length_cons] at ht
    obtain ⟨y,ys,os,perm⟩ := extract_nonempty ls (by omega)
    have size := total_perm perm
    simp only [total, List.length_cons] at size
    apply Run.rearrange (perm.cons (x::xs)).symm
    apply Run.distinct (orient x y)
    exact ih _ (by simp only [total]; omega)
  | pair ok t ih =>
    intro ls ht
    exact .same ok (ih _ (by simp only [List.length_cons] at ht; omega))

def admissible (ls : List (List α)) (h : Nat) : Prop :=
  ∀ w ∈ ls, w.length ≤ h + greedy P w

private theorem greedy_single (x : α) (xs : List α) : greedy P xs ≤ greedy P (x::xs) :=
  greedy_max P _ _ (.single x (greedy_realizes P xs _ (Nat.le_refl _)))

private theorem greedy_pair {x y : α} (ok : P x y = true) (xs : List α) :
    greedy P xs + 1 ≤ greedy P (x::y::xs) :=
  greedy_max P _ _ (.pair ok (greedy_realizes P xs _ (Nat.le_refl _)))

theorem run_summary {ls : List (List α)} (r : Run P ls) :
    ∃ h, total ls = 2*h ∧ admissible P ls h := by
  induction r with
  | empty he =>
    exact ⟨0, empty_total he, fun w hw => by simp [he w hw,greedy]⟩
  | rearrange perm _ ih =>
    obtain ⟨h,sz,b⟩ := ih
    exact ⟨h, (total_perm perm).symm.trans sz, fun _ hw => b _ (perm.mem_iff.mpr hw)⟩
  | same ok prev ih =>
    rename_i x y xs ls
    obtain ⟨h,sz,b⟩ := ih
    refine ⟨h+1, by simp only [total,List.length_cons] at sz ⊢; omega, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | other
    · have := b xs (by simp)
      have := greedy_pair P ok xs
      simp only [List.length_cons]
      omega
    · have := b w (by simp [other]); omega
  | distinct compat prev ih =>
    rename_i x y xs ys ls
    obtain ⟨h,sz,b⟩ := ih
    refine ⟨h+1, by simp only [total,List.length_cons] at sz ⊢; omega, ?_⟩
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | other
    · have := b xs (by simp)
      have := greedy_single P x xs
      simp only [List.length_cons]
      omega
    · have := b ys (by simp)
      have := greedy_single P y ys
      simp only [List.length_cons]
      omega
    · have := b w (by simp [other]); omega

/-- Exact characterization of shuffle acceptance for an unbounded family of
input chains, with no bounds on their lengths. -/
theorem shuffle_iff (orient : ∀ x y, P x y = true ∨ P y x = true) (ls : List (List α)) :
    Run P ls ↔ ∃ h, total ls = 2*h ∧ admissible P ls h := by
  constructor
  · exact run_summary P
  · rintro ⟨h,sz,fit⟩
    classical
    by_cases bal : ∀ w ∈ ls, w.length ≤ h
    · exact balanced P orient h ls sz bal
    · simp only [Classical.not_forall] at bal
      obtain ⟨w,hw,big⟩ := bal
      let os := ls.erase w
      have perm : ls.Perm (w::os) := List.perm_cons_erase hw
      have len := total_perm perm
      simp only [total] at len
      have b := fit w hw
      let d := w.length-h
      have qty : total os + 2*d = w.length := by dsimp [d]; omega
      have enough : d ≤ greedy P w := by dsimp [d]; omega
      exact .rearrange perm.symm (tile_run P orient (greedy_realizes P w d enough) os qty)

/-- A decision procedure by finite scans of the input and its chains. -/
def accepts (ls : List (List α)) : Bool :=
  let n := total ls
  n % 2 == 0 && ls.all (fun w => decide (w.length ≤ n/2 + greedy P w))

theorem accepts_iff (orient : ∀ x y, P x y = true ∨ P y x = true) (ls : List (List α)) :
    accepts P ls = true ↔ Run P ls := by
  rw [shuffle_iff P orient]
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨even, ok⟩
    exact ⟨total ls / 2,by omega,ok⟩
  · rintro ⟨h,hs,ok⟩
    have : total ls / 2 = h := by omega
    exact ⟨by omega,this ▸ ok⟩

/-- False labels a, true labels b. The only inadmissible pair is ba. -/
theorem csh_correct (ls : List (List Bool)) :
    accepts allowed ls = true ↔ Run allowed ls :=
  accepts_iff allowed (by intro x y; cases x <;> cases y <;> decide) ls



def step (s : Registers α) (token : Option α) : Registers α :=
  match token with
  | none => ⟨s.n, max s.peak s.need, 0, none⟩
  | some y =>
    match s.pending with
    | none => ⟨s.n+1, s.peak, s.need+1, some y⟩
    | some x => if P x y then ⟨s.n+1,s.peak,s.need,none⟩
                else ⟨s.n+1,s.peak,s.need+1,some y⟩

def scan (P : α → α → Bool) (input : List (Option α)) (s : Registers α) : Registers α :=
  input.foldl (step P) s

private theorem greedy_bound (w : List α) : 2*greedy P w ≤ w.length :=
  tile_bound P (greedy_realizes P w _ (Nat.le_refl _))

private theorem word_scan : ∀ (w : List α) n b k,
    scan P (w.map some ++ [none]) ⟨n,b,k,none⟩ =
      ⟨n+w.length, max b (k+(w.length - greedy P w)), 0, none⟩
  | [], n,b,k => by simp [scan,step,greedy]
  | [x], n,b,k => by simp [scan,step,greedy]
  | x::y::xs, n,b,k => by
    by_cases ok : P x y = true
    · have ih := word_scan xs (n+2) b (k+1)
      simp only [scan, List.map_cons, List.cons_append,List.foldl_cons,step,ok,ite_true] at ih ⊢
      rw [ih]
      have hb := greedy_bound P xs
      simp only [List.length_cons,greedy,ok,ite_true]
      congr 1 <;> first | omega | (congr 1 <;> omega)
    · have ih := word_scan (y::xs) (n+1) b (k+1)
      simp only [scan,List.map_cons,List.cons_append,List.foldl_cons,step,ok,Bool.false_eq_true,ite_false] at ih ⊢
      rw [ih]
      have hb := greedy_bound P (y::xs)
      simp only [List.length_cons] at hb
      simp only [List.length_cons, greedy,ok,Bool.false_eq_true,ite_false]
      congr 1 <;> first | omega | (congr 1 <;> omega)

def peakNeed : List (List α) → Nat
 | [] => 0
 | w :: ws => max (w.length - greedy P w) (peakNeed ws)

theorem scan_eq : ∀ ls n b,
    scan P (tokens ls) ⟨n,b,0,none⟩ = ⟨n+total ls, max b (peakNeed P ls), 0, none⟩
 | [], n,b => by simp [scan,tokens,total,peakNeed]
 | w::ws, n,b => by
   unfold scan
   simp only [tokens,List.flatMap_cons]
   rw [List.foldl_append]
   change scan P (tokens ws) (scan P (w.map some ++ [none]) ⟨n,b,0,none⟩) = _
   rw [word_scan, Nat.zero_add,scan_eq ws]
   simp [total,peakNeed,Nat.add_assoc,Nat.max_assoc]

theorem peak_le_iff (ls : List (List α)) (h : Nat) :
    peakNeed P ls ≤ h ↔ admissible P ls h := by
  induction ls with
  | nil => simp [peakNeed,admissible]
  | cons w ws ih =>
    change (max _ _ ≤ h) ↔ _
    rw [Nat.max_le, ih]
    simp only [admissible,List.mem_cons,forall_eq_or_imp]
    exact and_congr_left_iff.mpr (fun _ => by omega)

theorem machine_correct (ls : List (List Bool)) :
    output (scan allowed (tokens ls) init) = true ↔ Run allowed ls := by
  rw [shuffle_iff allowed (by intro x y; cases x <;> cases y <;> decide)]
  unfold init
  rw [scan_eq]
  simp only [output,Nat.zero_add,Nat.zero_max,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,peak_le_iff]
  constructor
  · rintro ⟨even,ok⟩; exact ⟨total ls/2,by omega,ok⟩
  · rintro ⟨h,hs,ok⟩
    have : total ls/2 = h := by omega
    exact ⟨by omega,this ▸ ok⟩

/-- Every intermediate counter fits in a word holding the number of tokens
read. One transition consumes exactly one input token. -/
theorem scan_bounded (ts : List (Option α)) (s : Registers α) (b : Nat)
    (h : s.n ≤ b ∧ s.peak ≤ b ∧ s.need ≤ b) :
    let out := scan P ts s
    out.n ≤ b+ts.length ∧ out.peak ≤ b+ts.length ∧ out.need ≤ b+ts.length := by
  induction ts generalizing s b with
  | nil => simpa [scan] using h
  | cons t ts ih =>
    have nxt : (step P s t).n ≤ b+1 ∧ (step P s t).peak ≤ b+1 ∧ (step P s t).need ≤ b+1 := by
      cases t with
      | none => simp [step]; omega
      | some y =>
        cases hp : s.pending with
        | none => simp [step,hp]; omega
        | some x =>
          by_cases ok : P x y = true <;> simp [step,hp,ok] <;> omega
    have h' := ih _ _ nxt
    simpa [scan, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

theorem token_count (ls : List (List α)) : (tokens ls).length = total ls + ls.length := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [tokens,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      List.length_nil,total] at *
    omega


private def decoder : Table
  | _, none => .closeChain
  | none, some y => .newPending y
  | some x, some y => if allowed x y then .usePair else .newPending y

private theorem execute_eq (ts : List (Option Bool)) :
    execute decoder ts = scan allowed ts init := by
  have sameStep : (fun (s : Registers Bool) t => enact s (decoder s.pending t)) = step allowed := by
    funext s t
    cases s with
    | mk n b k p =>
      cases t with
      | none => rfl
      | some y =>
        cases p with
        | none => rfl
        | some x => cases x <;> cases y <;> rfl
  simp only [execute, scan, sameStep]

theorem counter_certificate : CounterCertificate := by
  refine ⟨decoder, ?_, ?_, token_count⟩
  · intro ls
    rw [execute_eq]
    exact machine_correct ls
  · intro ts
    rw [execute_eq]
    simpa using scan_bounded allowed ts init 0 (by decide)

example : Run allowed [] := .empty (by simp)
example : Run allowed [[false,true]] := (csh_correct _).mp (by decide)
example : ¬ Run allowed [[true,false]] := fun h => by
  have := (csh_correct _).mpr h
  contradiction
example : Run allowed [[true],[false]] := (csh_correct _).mp (by decide)
end PairShuffle
