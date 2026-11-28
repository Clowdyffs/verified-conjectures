import Std

/- The mathematical interface to a skyline pass. "le x y" means every coordinate
of x is at most the corresponding coordinate of y. Distinct input IDs may
have equal vectors. A pass returns every maximal ID, including duplicates. -/
namespace SkylineAudit
variable {α : Type} (le : α → α → Prop)

def Maximal (s : α → Prop) (x : α) : Prop :=
  s x ∧ ∀ y, s y → le x y → le y x

def Residual (s : α → Prop) (p x : α) : Prop :=
  s x ∧ ¬le x p

def OutputBlock (s : α → Prop) (p x : α) : Prop :=
  s x ∧ le x p ∧ le p x

theorem split (trans : ∀ {a b c}, le a b → le b c → le a c)
    {s : α → Prop} {p x : α} (chosen : Maximal le s p) :
    Maximal le s x ↔ OutputBlock le s p x ∨ Maximal le (Residual le s p) x := by
  constructor
  · rintro ⟨xs, xmax⟩
    by_cases h : le x p
    · exact Or.inl ⟨xs, h, xmax p chosen.1 h⟩
    · exact Or.inr ⟨⟨xs, h⟩, fun y ys hy => xmax y ys.1 hy⟩
  · rintro (⟨xs, xp, px⟩ | ⟨⟨xs, nxp⟩, xmax⟩)
    · refine ⟨xs, fun y ys xy => ?_⟩
      exact trans (chosen.2 y ys (trans px xy)) px
    · refine ⟨xs, fun y ys xy => ?_⟩
      exact xmax y ⟨ys, fun yp => nxp (trans xy yp)⟩ xy

/-- Finite list of pivots chosen from successive residual sets. -/
inductive Pass : (α → Prop) → List α → Prop
  | done {s} : (∀ x, ¬s x) → Pass s []
  | emit {s p ps} : Maximal le s p → Pass (Residual le s p) ps → Pass s (p :: ps)

def Blocks (s : α → Prop) : List α → α → Prop
  | [], _ => False
  | p :: ps, x => OutputBlock le s p x ∨ Blocks (Residual le s p) ps x

theorem complete (trans : ∀ {a b c}, le a b → le b c → le a c)
    {s ps} (run : Pass le s ps) (x : α) :
    Maximal le s x ↔ Blocks le s ps x := by
  induction run with
  | done empty => exact ⟨fun h => empty x h.1, False.elim⟩
  | emit chosen _ ih =>
    exact (split le trans chosen).trans (or_congr Iff.rfl ih)

#print axioms complete
end SkylineAudit

namespace SkylineAudit.Ranks
/-- Ranks in each coordinate's ordered alphabet. Mismatched lengths are incomparable. -/
def Dom : List Nat → List Nat → Prop
  | [], [] => True
  | a :: xs, b :: ys => a ≤ b ∧ Dom xs ys
  | _, _ => False

def Earlier : List Nat → List Nat → Prop
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ Earlier xs ys)
  | _, _ => False

theorem dom_trans {x y z : List Nat} (xy : Dom x y) (yz : Dom y z) : Dom x z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [Dom]
  | cons a xs ih =>
    cases y <;> cases z <;> simp_all only [Dom]
    exact ⟨Nat.le_trans xy.1 yz.1, ih xy.2 yz.2⟩

theorem dom_eq_or_earlier {x y : List Nat} (h : Dom x y) : x = y ∨ Earlier x y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [Dom]
  | cons a xs ih =>
    cases y with
    | nil => exact False.elim h
    | cons b ys =>
      have ab : a ≤ b := h.1
      by_cases eq : a = b
      · subst b
        rcases ih h.2 with eq | lt
        · exact Or.inl (congrArg (List.cons a) eq)
        · exact Or.inr (Or.inr ⟨rfl, lt⟩)
      · exact Or.inr (Or.inl (by omega))

theorem lex_pivot {ι : Type} {s : ι → Prop} {p : ι} (r : ι → List Nat)
    (hp : s p) (largest : ∀ y, s y → ¬Earlier (r p) (r y)) :
    SkylineAudit.Maximal (fun x y => Dom (r x) (r y)) s p := by
  refine ⟨hp, fun y hy py => ?_⟩
  rcases dom_eq_or_earlier py with eq | lt
  · simpa only [eq] using py
  · exact False.elim (largest y hy lt)

#print axioms lex_pivot
end SkylineAudit.Ranks

namespace SkylineAudit.Ranks

theorem earlier_lt {xs ys : List Nat} (h : Earlier xs ys) : xs < ys := by
  apply List.lex_lt.mp
  induction xs generalizing ys with
  | nil => cases ys <;> contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      rcases h with h | ⟨eq, tail⟩
      · exact .rel h
      · subst b
        exact .cons (ih tail)

def below : List Nat → List Nat → Bool
  | [], [] => true
  | a :: xs, b :: ys => decide (a ≤ b) && below xs ys
  | _, _ => false

@[simp] theorem below_iff (xs ys : List Nat) : below xs ys = true ↔ Dom xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [below, Dom]
  | cons a xs ih => cases ys <;> simp [below, Dom, ih]

@[simp] theorem dom_refl (xs : List Nat) : Dom xs xs := by
  induction xs <;> simp_all [Dom]

local instance : Max (List Nat) := maxOfLe

@[simp] theorem below_false_iff (xs ys : List Nat) : below xs ys = false ↔ ¬Dom xs ys := by
  rw [← below_iff]
  cases below xs ys <;> decide

/-- Returns all ranked input vectors on the skyline, preserving their multiplicities. -/
def peel : Nat → List (List Nat) → List (List Nat)
  | 0, _ => []
  | fuel + 1, pts =>
    match pts.max? with
    | none => []
    | some top => pts.filter (· == top) ++ peel fuel (pts.filter (fun p => !below p top))

theorem peel_correct (fuel : Nat) (pts : List (List Nat)) (enough : pts.length ≤ fuel)
    (x : List Nat) : x ∈ peel fuel pts ↔ SkylineAudit.Maximal Dom (· ∈ pts) x := by
  induction fuel generalizing pts with
  | zero =>
    have empty : pts = [] := List.length_eq_zero_iff.mp (by omega)
    subst pts
    simp [peel, SkylineAudit.Maximal]
  | succ fuel ih =>
    unfold peel
    split
    next he =>
      have empty : pts = [] := List.max?_eq_none_iff.mp he
      subst pts
      simp [SkylineAudit.Maximal]
    next top he =>
      obtain ⟨ht, hmax⟩ := List.max?_eq_some_iff.mp he
      have chosen : SkylineAudit.Maximal Dom (· ∈ pts) top :=
        lex_pivot id ht (fun y hy h => Std.not_lt_of_ge (hmax y hy) (earlier_lt h))
      have smaller : (pts.filter (fun p => !below p top)).length < pts.length := by
        exact List.length_filter_lt_length_iff_exists.mpr ⟨top, ht, by simp⟩
      rw [List.mem_append, ih _ (by omega), SkylineAudit.split Dom dom_trans chosen]
      apply or_congr
      · simp only [List.mem_filter, beq_iff_eq, SkylineAudit.OutputBlock]
        constructor
        · rintro ⟨hx, rfl⟩
          exact ⟨hx, dom_refl _, dom_refl _⟩
        · rintro ⟨hx, xt, tx⟩
          rcases dom_eq_or_earlier tx with eq | bad
          · exact ⟨hx, eq.symm⟩
          · exact False.elim (Std.not_lt_of_ge (hmax _ hx) (earlier_lt bad))
      · simp [SkylineAudit.Maximal, SkylineAudit.Residual]

#print axioms peel_correct
end SkylineAudit.Ranks

namespace SkylineAudit.Ranks
local instance : Max (List Nat) := maxOfLe

/-- The greatest nonempty batch head is a global lexicographic maximum. -/
theorem batch_head {batches : List (List (List Nat))} {top : List Nat}
    (choice : (batches.filterMap List.max?).max? = some top) :
    top ∈ batches.flatten ∧ ∀ x ∈ batches.flatten, x ≤ top := by
  obtain ⟨head_mem, head_max⟩ := List.max?_eq_some_iff.mp choice
  constructor
  · obtain ⟨batch, batch_mem, h⟩ := List.mem_filterMap.mp head_mem
    exact List.mem_flatten.mpr ⟨batch, batch_mem, List.max?_mem h⟩
  · intro x hx
    obtain ⟨batch, batch_mem, xb⟩ := List.mem_flatten.mp hx
    cases h : batch.max? with
    | none =>
      have := List.max?_eq_none_iff.mp h
      subst batch
      simp at xb
    | some head =>
      exact Std.le_trans ((List.max?_eq_some_iff.mp h).2 _ xb)
        (head_max _ (List.mem_filterMap.mpr ⟨batch, batch_mem, h⟩))

#print axioms batch_head
end SkylineAudit.Ranks

namespace SkylineAudit.Ranks

/-- A batch column stored in a search tree. Use lt for the lower insertion
rank and le for the upper rank, both monotone in the sorted column. -/
inductive Column where
  | leaf
  | node (left : Column) (value : Nat) (right : Column)
  deriving Repr

def Column.keys : Column → List Nat
  | .leaf => []
  | .node l x r => l.keys ++ x :: r.keys

def Column.ordered : Column → Prop
  | .leaf => True
  | .node l x r => l.ordered ∧ r.ordered ∧
      (∀ a ∈ l.keys, a ≤ x) ∧ (∀ b ∈ r.keys, x ≤ b)

def Column.height : Column → Nat
  | .leaf => 0
  | .node l _ r => 1 + max l.height r.height

/-- First component is the insertion rank; second is the number of tests.
Subtree sizes are available as metadata and need no coordinate comparisons. -/
def Column.search (test : Nat → Bool) : Column → Nat × Nat
  | .leaf => (0, 0)
  | .node l x r =>
    if test x then
      let (i,c) := r.search test
      (l.keys.length + 1 + i, c+1)
    else
      let (i,c) := l.search test
      (i,c+1)

theorem search_correct (test : Nat → Bool)
    (mono : ∀ {a b}, a ≤ b → test b = true → test a = true)
    (t : Column) (sorted : t.ordered) :
    (t.search test).1 = (t.keys.filter test).length ∧ (t.search test).2 ≤ t.height := by
  induction t with
  | leaf => simp [Column.search, Column.keys, Column.height]
  | node l x r il ir =>
    rcases sorted with ⟨ol, orr, left, right⟩
    obtain ⟨fl,cl⟩ := il ol
    obtain ⟨fr,cr⟩ := ir orr
    cases ht : test x with
    | true =>
      have all_l : (l.keys.filter test).length = l.keys.length :=
        List.length_filter_eq_length_iff.mpr (fun a ha => mono (left a ha) ht)
      simp only [Column.search, ht, ↓reduceIte, Column.keys, List.filter_append,
        List.filter_cons, List.length_append, List.length_cons, all_l, fr, Column.height]
      omega
    | false =>
      have all_r : r.keys.filter test = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        cases h : test b with
        | false => simp
        | true => have := mono (right b hb) h; simp_all
      simp only [Column.search, ht, Bool.false_eq_true, ↓reduceIte, Column.keys,
        List.filter_append, List.filter_cons, all_r, List.append_nil, fl, Column.height]
      exact ⟨trivial, by omega⟩

#print axioms search_correct
end SkylineAudit.Ranks

namespace SkylineAudit.Ranks
local instance : Max (List Nat) := maxOfLe

/-- A maximal vector is returned with its complete input multiplicity. -/
theorem peel_count {fuel : Nat} {pts : List (List Nat)} (enough : pts.length ≤ fuel)
    {x : List Nat} (appears : x ∈ peel fuel pts) :
    (peel fuel pts).count x = pts.count x := by
  induction fuel generalizing pts with
  | zero => simp [peel] at appears
  | succ fuel ih =>
    unfold peel at appears ⊢
    cases he : pts.max? with
    | none => simp [he] at appears
    | some top =>
      simp only [he] at appears ⊢
      let rest := pts.filter (fun p => !below p top)
      have smaller : rest.length < pts.length :=
        List.length_filter_lt_length_iff_exists.mpr
          ⟨top, List.max?_mem he, by simp⟩
      have e : rest.length ≤ fuel := by omega
      rw [List.count_append]
      by_cases eq : x = top
      · subst top
        have absent : x ∉ peel fuel rest := by
          intro hit
          have := ((peel_correct fuel rest e x).mp hit).1
          simp [rest] at this
        rw [List.count_eq_zero_of_not_mem absent, Nat.add_zero]
        exact List.count_filter (by simp)
      · have noBlock : x ∉ pts.filter (· == top) := by simp [eq]
        rw [List.count_eq_zero_of_not_mem noBlock, Nat.zero_add]
        rcases List.mem_append.mp appears with block | hit
        · exact False.elim (noBlock block)
        · have residual := ((peel_correct fuel rest e x).mp hit).1
          have survives := (List.mem_filter.mp residual).2
          exact (ih e hit).trans (List.count_filter survives)

#print axioms peel_count
end SkylineAudit.Ranks

namespace SkylineAudit.Ranks
def Column.fromSorted : Nat → List Nat → Column
  | 0, _ => .leaf
  | e+1, xs =>
    let cut := xs.length / 2
    match xs.drop cut with
    | [] => .leaf
    | k :: after => .node (fromSorted e (xs.take cut)) k (fromSorted e after)

theorem Column.build_height (e : Nat) (xs : List Nat) : (fromSorted e xs).height ≤ e := by
  induction e generalizing xs with
  | zero => simp [fromSorted,height]
  | succ e ih =>
    simp only [fromSorted]
    split
    · simp [height]
    · simp only [height]
      rw [Nat.add_comm 1]; exact Nat.add_le_add_right (Nat.max_le.mpr ⟨ih _,ih _⟩) 1

theorem Column.build_keys (e : Nat) (xs : List Nat) (size : xs.length < 2^e) :
    (fromSorted e xs).keys = xs := by
  induction e generalizing xs with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by simp only [Nat.pow_zero] at size; omega)
    subst xs
    rfl
  | succ e ih =>
    let cut := xs.length/2
    have original := List.take_append_drop cut xs
    change (match xs.drop cut with
      | [] => Column.leaf
      | k :: after => .node (fromSorted e (xs.take cut)) k (fromSorted e after)).keys = xs
    cases h : xs.drop cut with
    | nil =>
      have z := List.length_drop (i := cut) (l := xs)
      rw [h] at z
      simp only [List.length_nil] at z
      have empty : xs = [] := List.length_eq_zero_iff.mp (by dsimp [cut] at z; omega)
      simp [keys,empty]
    | cons k after =>
      have z := List.length_drop (i := cut) (l := xs)
      rw [h] at z
      simp only [List.length_cons] at z
      rw [Nat.pow_succ] at size
      have la : (xs.take cut).length < 2^e := by simp only [List.length_take,cut]; omega
      have ra : after.length < 2^e := by dsimp [cut] at z; omega
      simpa only [keys,ih _ la,ih _ ra,h] using original

theorem Column.ordered_of_keys (t : Column) (h : t.keys.Pairwise (· ≤ ·)) : t.ordered := by
  induction t with
  | leaf => trivial
  | node l x r hl hr =>
    simp only [keys, List.pairwise_append, List.pairwise_cons] at h
    exact ⟨hl h.1, hr h.2.1.2, fun a ha => h.2.2 a ha x (by simp), h.2.1.1⟩

theorem Column.ranked_query (xs : List Nat) (e : Nat) (cap : xs.length ≤ 2^e)
    (sorted : xs.Pairwise (· ≤ ·)) (test : Nat → Bool)
    (mono : ∀ {a b}, a ≤ b → test b = true → test a = true) :
    let ans := (fromSorted (e+1) xs).search test
    ans.1 = (xs.filter test).length ∧ ans.2 ≤ e+1 := by
  have exactKeys := build_keys (e+1) xs (by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := e); omega)
  have ordered := ordered_of_keys (fromSorted (e+1) xs) (by rw [exactKeys]; exact sorted)
  have ⟨ok,cost⟩ := search_correct test mono _ ordered
  rw [exactKeys] at ok
  exact ⟨ok, Nat.le_trans cost (build_height _ _)⟩

#print axioms Column.ranked_query
end SkylineAudit.Ranks

namespace SkylineAudit.Ranks
local instance : Max (List Nat) := maxOfLe

def pivots : Nat → List (List Nat) → List (List Nat)
  | 0, _ => []
  | fuel+1, pts =>
    match pts.max? with
    | none => []
    | some p => p :: pivots fuel (pts.filter (fun x => !below x p))

theorem pivots_maximal (fuel : Nat) (pts : List (List Nat)) :
    (pivots fuel pts).Nodup ∧
    ∀ x ∈ pivots fuel pts, SkylineAudit.Maximal Dom (· ∈ pts) x := by
  induction fuel generalizing pts with
  | zero => simp [pivots]
  | succ fuel ih =>
    unfold pivots
    split
    next => simp
    next p he =>
      let r := pts.filter (fun x => !below x p)
      obtain ⟨nodup, sound⟩ := ih r
      obtain ⟨mem,best⟩ := List.max?_eq_some_iff.mp he
      have pivot : SkylineAudit.Maximal Dom (· ∈ pts) p :=
        lex_pivot id mem (fun y hy h => Std.not_lt_of_ge (best y hy) (earlier_lt h))
      constructor
      · apply List.nodup_cons.mpr
        refine ⟨?_,nodup⟩
        intro hp
        have := (sound p hp).1
        simp [r] at this
      · intro x hx
        rcases List.mem_cons.mp hx with eq | hit
        · simpa [eq] using pivot
        · apply (SkylineAudit.split Dom dom_trans pivot).mpr
          right
          have h := sound x hit
          simpa [r,SkylineAudit.Maximal,SkylineAudit.Residual] using h

/-- A budget b is exhausted iff it is possible to extract at least b+1
distinct pivots; the (b+1)-st may be identified only as an existential
witness when the real implementation aborts on a nonempty remainder. -/
def exhausted (b : Nat) (pts : List (List Nat)) : Prop :=
  (pivots (b+1) pts).length = b+1

theorem budget_lt_output {b : Nat} {pts : List (List Nat)} (aborts : exhausted b pts) :
    b < (peel pts.length pts).eraseDups.length := by
  obtain ⟨distinct, sound⟩ := pivots_maximal (b+1) pts
  have sub : pivots (b+1) pts ⊆ (peel pts.length pts).eraseDups := by
    intro x hx
    exact List.mem_eraseDups.mpr ((peel_correct _ _ (Nat.le_refl _) _).mpr (sound _ hx))
  have length_le := distinct.length_le_of_subset sub
  change (pivots (b+1) pts).length = b+1 at aborts
  omega

#print axioms budget_lt_output
end SkylineAudit.Ranks
