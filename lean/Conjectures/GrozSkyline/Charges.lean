import Conjectures.GrozSkyline.Oracle

namespace SkylineAudit.Charges
open SkylineAudit.Program SkylineAudit.Cost

/-- Exact number of evaluated Boolean oracle tests, including short-circuiting. -/
def lexCalls (lt : Oracle) : List Nat → Nat → Nat → Bool × Nat
  | [],_,_ => (true,0)
  | a::axes,i,j =>
    if lt a i j then (true,1) else if lt a j i then (false,2) else
      let (result,k) := lexCalls lt axes i j
      (result,k+2)

theorem lex_calls (lt : Oracle) (axes : List Nat) (i j : Nat) :
    (lexCalls lt axes i j).1 = lex lt axes i j ∧
    (lexCalls lt axes i j).2 ≤ 2*axes.length := by
  induction axes with
  | nil => simp [lexCalls,lex]
  | cons a axes ih =>
    simp only [lexCalls,lex,List.length_cons]
    cases lt a i j <;> cases lt a j i <;> simp_all <;> omega

def chooseCalls (lt : Oracle) (axes : List Nat) : List Nat → Option Nat × Nat
  | [] => (none,0)
  | h::t =>
    let (out,c) := chooseCalls lt axes t
    match out with
    | none => (some h,c)
    | some p =>
      let (le,k) := lexCalls lt axes h p
      (some (if le then p else h),c+k)

theorem choose_calls (lt : Oracle) (axes ids : List Nat) :
    (chooseCalls lt axes ids).1 = choose lt axes ids ∧
    (chooseCalls lt axes ids).2 ≤ 2*axes.length*ids.length := by
  induction ids with
  | nil => simp [choose,chooseCalls]
  | cons x xs ih =>
    obtain ⟨value,cost⟩ := ih
    cases h : (chooseCalls lt axes xs).1 with
    | none =>
      have hp := value.symm.trans h
      simp [chooseCalls,choose,h,hp,Nat.mul_succ]
      omega
    | some p =>
      have hp := value.symm.trans h
      obtain ⟨val,cap⟩ := lex_calls lt axes x p
      simp only [chooseCalls,choose,h,hp,val,List.length_cons,Nat.mul_succ, true_and]
      omega

/-- A counted comparison may itself make several raw oracle calls. -/
def mergeCalls {α : Type} (compare : α → α → Bool × Nat) :
    List α → List α → List α × Nat
  | [],ys => (ys,0)
  | x::xs,[] => (x::xs,0)
  | x::xs,y::ys =>
    let (le,k) := compare x y
    if le then
      let (out,c) := mergeCalls compare xs (y::ys)
      (x::out,k+c)
    else
      let (out,c) := mergeCalls compare (x::xs) ys
      (y::out,k+c)

theorem merge_calls {α : Type} (compare : α → α → Bool × Nat) (cmp : α → α → Bool)
    (L : Nat) (primitive : ∀ i j, (compare i j).1 = cmp i j ∧ (compare i j).2 ≤ L)
    (xs ys : List α) :
    (mergeCalls compare xs ys).1 = (merge cmp xs ys).1 ∧
    (mergeCalls compare xs ys).2 ≤ L*(merge cmp xs ys).2 := by
  induction xs generalizing ys with
  | nil => simp [mergeCalls,merge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeCalls,merge]
    | cons y ys jr =>
      obtain ⟨eq,cap⟩ := primitive x y
      cases h : cmp x y with
      | true =>
        obtain ⟨ans,bound⟩ := ih (y::ys)
        simp [mergeCalls,merge,eq,h,ans,Nat.mul_succ]
        omega
      | false =>
        obtain ⟨ans,bound⟩ := jr
        simp [mergeCalls,merge,eq,h,ans,Nat.mul_succ]
        omega

def sortCalls {α : Type} (compare : α → α → Bool × Nat) : Nat → List α → List α × Nat
  | 0, xs => (xs,0)
  | e+1, xs =>
    let cut := xs.length/2
    let (ls,lc) := sortCalls compare e (xs.take cut)
    let (rs,rc) := sortCalls compare e (xs.drop cut)
    let (out,mc) := mergeCalls compare ls rs
    (out,lc+rc+mc)

theorem sort_calls {α : Type} (compare : α → α → Bool × Nat) (cmp : α → α → Bool)
    (L : Nat) (primitive : ∀ i j, (compare i j).1 = cmp i j ∧ (compare i j).2 ≤ L)
    (e : Nat) (xs : List α) :
    (sortCalls compare e xs).1 = (sort cmp e xs).1 ∧
    (sortCalls compare e xs).2 ≤ L*(sort cmp e xs).2 := by
  induction e generalizing xs with
  | zero => simp [sortCalls,sort]
  | succ e ih =>
    let left := xs.take (xs.length/2)
    let right := xs.drop (xs.length/2)
    obtain ⟨le,lc⟩ := ih left
    obtain ⟨re,rc⟩ := ih right
    obtain ⟨m,mc⟩ := merge_calls compare cmp L primitive (sort cmp e left).1 (sort cmp e right).1
    simp only [sortCalls,sort,Nat.mul_add]
    change (mergeCalls compare (sortCalls compare e left).1 (sortCalls compare e right).1).1 = _ ∧
      (sortCalls compare e left).2 + (sortCalls compare e right).2 +
      (mergeCalls compare (sortCalls compare e left).1 (sortCalls compare e right).1).2 ≤ _
    rw [le,re]
    exact ⟨m,Nat.add_le_add (Nat.add_le_add lc rc) mc⟩

theorem lex_sort_calls (lt : Oracle) (axes : List Nat) (e : Nat) (ids : List Nat) :
    let compare := fun i j => lexCalls lt axes j i
    let cmp := fun i j => lex lt axes j i
    (sortCalls compare e ids).1 = (sort cmp e ids).1 ∧
      (sortCalls compare e ids).2 ≤ 2*axes.length*(sort cmp e ids).2 :=
  sort_calls _ _ _ (fun i j => lex_calls lt axes j i) e ids

#print axioms lex_sort_calls
#print axioms choose_calls
end SkylineAudit.Charges
