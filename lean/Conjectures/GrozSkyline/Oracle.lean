import Conjectures.GrozSkyline.Cost
import Conjectures.GrozSkyline.Mask

namespace SkylineAudit.Program
open SkylineAudit.Ranks SkylineAudit.Cost

abbrev Values := Nat → Nat → Nat
abbrev Oracle := Nat → Nat → Nat → Bool
def Faithful (lt : Oracle) (v : Values) := ∀ a i j, lt a i j = decide (v i a < v j a)
def vector (v : Values) (axes : List Nat) (i : Nat) := axes.map (v i)

/-- Actual ID comparison. Each decision observes one strict coordinate query.
Charge two queries per axis as a safe upper bound for lexicographic comparisons. -/
def lex (lt : Oracle) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | a::axes, i,j =>
    if lt a i j then true else if lt a j i then false else lex lt axes i j

theorem lex_iff (faith : Faithful lt v) (axes : List Nat) (i j : Nat) :
    lex lt axes i j = true ↔ vector v axes i ≤ vector v axes j := by
  induction axes with
  | nil => simp [lex,vector]
  | cons a xs ih =>
    simp only [lex, faith a i j, faith a j i, decide_eq_true_eq, vector, List.map_cons,List.cons_le_cons_iff]
    by_cases h : v i a < v j a
    · simp [h]
    · by_cases k : v j a < v i a
      · simp [h,k,Nat.ne_of_gt k]
      · have eq : v i a = v j a := by omega
        simpa [h,k,eq,vector] using ih

/-- Finite partition, using b=width+1. The recursive argument always decreases. -/
def chunks (width : Nat) (ids : List Nat) : List (List Nat) :=
  if h : ids = [] then [] else
    ids.take (width+1) :: chunks width (ids.drop (width+1))
termination_by ids.length
decreasing_by
  have pos := List.length_pos_iff.mpr h
  simp; omega

theorem chunk_spec (w : Nat) (ids : List Nat) :
    (chunks w ids).flatten = ids ∧
    (∀ g ∈ chunks w ids, g.length ≤ w+1) ∧
    (chunks w ids).length*(w+1) ≤ ids.length+w := by
  fun_induction chunks w ids with
  | case1 => simp
  | case2 ids nonempty ih =>
    obtain ⟨flat,small,space⟩ := ih
    refine ⟨by simp [flat], ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | h
      · simp; omega
      · exact small g h
    · by_cases fin : ids.length ≤ w+1
      · have hd : ids.drop (w+1) = [] := List.drop_eq_nil_iff.mpr fin
        have pos := List.length_pos_iff.mpr nonempty
        simp [hd,chunks]
        omega
      · simp only [List.length_cons,Nat.succ_mul]
        simp only [List.length_drop] at space
        omega

/-- Tournament on the nonempty batch heads. -/
def choose (lt : Oracle) (axes : List Nat) : List Nat → Option Nat
  | [] => none
  | h :: t =>
    match choose lt axes t with
    | none => some h
    | some p => some (if lex lt axes h p then p else h)

theorem choose_none (lt : Oracle) (axes ids : List Nat) :
    choose lt axes ids = none ↔ ids = [] := by
  cases ids with
  | nil => simp [choose]
  | cons x xs => simp only [choose,List.cons_ne_nil,iff_false]; cases choose lt axes xs <;> simp

theorem choose_spec (faith : Faithful lt v) (axes ids : List Nat) (p : Nat)
    (pick : choose lt axes ids = some p) :
    p ∈ ids ∧ ∀ x ∈ ids, vector v axes x ≤ vector v axes p := by
  induction ids generalizing p with
  | nil => simp [choose] at pick
  | cons h t ih =>
    cases ht : choose lt axes t with
    | none =>
      obtain rfl := (choose_none _ _ _).mp ht
      simp [choose] at pick
      subst p; simp
    | some y =>
      have ⟨mem,best⟩ := ih y ht
      by_cases order : lex lt axes h y = true
      · have le := (lex_iff faith _ _ _).mp order
        simp [choose,ht,order] at pick
        subst p; simp [mem,le]; exact best
      · have le := Std.le_of_not_ge (fun hy => order ((lex_iff faith _ _ _).mpr hy))
        simp [choose,ht,order] at pick
        subst p
        exact ⟨by simp, fun x hx => by rcases List.mem_cons.mp hx with rfl | tx; exact Std.le_refl _; exact Std.le_trans (best _ tx) le⟩

end SkylineAudit.Program
