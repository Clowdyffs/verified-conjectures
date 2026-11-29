import Conjectures.AyyerLinussonRavichandranAlternate.Alternate
import Conjectures.AyyerLinussonRavichandranAlternate.Base

namespace ArborealBunkbed.Alternate

def names (p : Pair) : List Nat := [p.a,p.b,p.c,p.d]
def scope (ps : List Pair) : List Nat := ps.flatMap names

/-- One out of two edges is mandatory. Labels are kept on all named vertices. -/
def raw : List Pair → (Nat → Nat) → Nat
  | [], _ => 1
  | p::ps, l =>
    let take (u v : Nat) := if l u = l v then 0 else raw ps (joinLabel (l u) (l v) ∘ l)
    take p.a p.b + take p.c p.d

def Agree (xs : List Nat) (f g : Nat → Nat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, (f x = f y ↔ g x = g y)

theorem join_eq_iff {K : Type} [DecidableEq K] (a b x y : K) :
    joinLabel a b x = joinLabel a b y ↔
      x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold joinLabel
  split_ifs <;> grind

theorem agree_join {xs : List Nat} {f g : Nat → Nat} (h : Agree xs f g)
    {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs) :
    Agree xs (joinLabel (f a) (f b) ∘ f) (joinLabel (g a) (g b) ∘ g) := by
  intro x hx y hy
  simp only [Function.comp_apply, join_eq_iff, h x hx y hy, h x hx a ha,
    h x hx b hb, h y hy a ha, h y hy b hb]

theorem raw_congr {ps : List Pair} {f g : Nat → Nat} (h : Agree (scope ps) f g) :
    raw ps f = raw ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    have term (u v : Nat) (hu : u ∈ names p) (hv : v ∈ names p) :
        (if f u = f v then 0 else raw ps (joinLabel (f u) (f v) ∘ f)) =
        (if g u = g v then 0 else raw ps (joinLabel (g u) (g v) ∘ g)) := by
      have h₁ : u ∈ scope (p::ps) := by simp [scope, hu]
      have h₂ : v ∈ scope (p::ps) := by simp [scope, hv]
      by_cases eq : f u = f v
      · simp [eq, (h u h₁ v h₂).mp eq]
      · simp only [eq, mt (h u h₁ v h₂).mpr eq, ite_false]
        apply ih
        intro x hx y hy
        exact agree_join h h₁ h₂ x (by simp [scope] at hx ⊢; exact Or.inr hx)
          y (by simp [scope] at hy ⊢; exact Or.inr hy)
    exact congrArg₂ Nat.add (term p.a p.b (by simp [names]) (by simp [names]))
      (term p.c p.d (by simp [names]) (by simp [names]))

/-- Vertices outside the active boundary start in distinct new components. -/
def reference (live : List Nat) (key x : Nat) : Nat :=
  if x ∈ live then (key >>> (4*live.idxOf x)) % 16 else 16+x

def compareOn (xs : List Nat) (f g : Nat → Nat) : Bool :=
  xs.all fun x ↦ xs.all fun y ↦ decide (f x = f y ↔ g x = g y)

theorem compareOn_sound {xs : List Nat} {f g : Nat → Nat}
    (h : compareOn xs f g = true) : Agree xs f g := by
  intro x hx y hy
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy)

theorem reference_ne {v x : Nat} (vs : List Nat) (key : Nat) (h : v ≠ x) :
    reference vs key v ≠ 16+x := by
  unfold reference
  split
  · have := Nat.mod_lt (key >>> (4*vs.idxOf v)) (by decide : 0 < 16)
    omega
  · omega

theorem agree_from_boundary {ps : List Pair} {old live bag : List Nat}
    {u v p q : Nat} (ho : old ⊆ bag) (hn : live ⊆ bag) (hu : u ∈ bag) (hv : v ∈ bag)
    (hc : (scope ps).filter (fun x ↦ bag.contains x) ⊆ live)
    (ha : Agree live (joinLabel (reference old p u) (reference old p v) ∘ reference old p)
                      (reference live q)) :
    Agree (scope ps) (joinLabel (reference old p u) (reference old p v) ∘ reference old p)
                      (reference live q) := by
  let old' := joinLabel (reference old p u) (reference old p v) ∘ reference old p
  have outside (x : Nat) (hx : x ∉ bag) :
      old' x = 16+x ∧ reference live q x = 16+x := by
    have H : reference old p x = 16+x := by simp [reference, mt (@ho x) hx]
    have ne := (reference_ne old p (show v ≠ x from fun e ↦ hx (e ▸ hv))).symm
    constructor
    · simp only [old', Function.comp_apply, H, joinLabel, ne, ite_false]
    · simp [reference, mt (@hn x) hx]
  have distinct (x y : Nat) (hx : x ∈ bag) (hy : y ∉ bag) :
      old' x ≠ 16+y ∧ reference live q x ≠ 16+y := by
    have xne : x ≠ y := fun e ↦ hy (e ▸ hx)
    have une : u ≠ y := fun e ↦ hy (e ▸ hu)
    exact ⟨by
      dsimp [old', joinLabel]
      split
      · exact reference_ne old p une
      · exact reference_ne old p xne,
      reference_ne live q xne⟩
  intro x hx y hy
  change (old' x = old' y ↔ _)
  by_cases h₁ : x ∈ bag <;> by_cases h₂ : y ∈ bag
  · exact ha x (hc (by simp [hx,h₁])) y (hc (by simp [hy,h₂]))
  · obtain ⟨a,b⟩ := distinct x y h₁ h₂
    simp [(outside y h₂).1,(outside y h₂).2,a,b]
  · obtain ⟨a,b⟩ := distinct y x h₂ h₁
    simp [(outside x h₁).1,(outside x h₁).2,a.symm,b.symm]
  · simp [(outside x h₁).1,(outside x h₁).2,(outside y h₂).1,(outside y h₂).2]

def rawPoints (old live : List Nat) (key u v : Nat) (after : Certificate.Row) (size n : Nat) : Bool :=
  let f := reference old key
  if f u = f v then n == 0 else
    0 < n && n ≤ size &&
      compareOn live (joinLabel (f u) (f v) ∘ f) (reference live (after (n-1)).key)

def rawCheck (p : Pair) (old live : List Nat) (row after : Certificate.Row) (m i : Nat) : Bool :=
  let e := row i
  rawPoints old live e.key p.a p.b after m e.skip &&
    rawPoints old live e.key p.c p.d after m e.take &&
      e.value == value after e.skip + value after e.take

theorem raw_sound_step {p : Pair} {ps : List Pair} {old live : List Nat}
    (hn : live ⊆ old ++ names p)
    (hc : (scope ps).filter (fun x ↦ (old ++ names p).contains x) ⊆ live)
    (row after : Certificate.Row) (n m : Nat)
    (hv : ∀ i < n, rawCheck p old live row after m i = true)
    (hs : ∀ i < m, raw ps (reference live (after i).key) = (after i).value) :
    ∀ i < n, raw (p::ps) (reference old (row i).key) = (row i).value := by
  intro i hi
  have h := hv i hi
  simp only [rawCheck, Bool.and_eq_true, beq_iff_eq] at h
  let f := reference old (row i).key
  have term (u v j : Nat) (hu : u ∈ names p) (hw : v ∈ names p)
      (hj : rawPoints old live (row i).key u v after m j = true) :
      (if f u = f v then 0 else raw ps (joinLabel (f u) (f v) ∘ f)) = value after j := by
    by_cases eq : f u = f v
    · simp [rawPoints, f, show reference old (row i).key u = reference old (row i).key v from eq] at hj
      simp [eq, hj, value]
    · have hh : ¬reference old (row i).key u = reference old (row i).key v := eq
      simp [rawPoints,hh] at hj
      have hag := agree_from_boundary (ps := ps) (bag := old ++ names p)
        (List.subset_append_left ..) hn (by simp [hu]) (by simp [hw]) hc (compareOn_sound hj.2)
      rw [ite_eq_right eq, raw_congr hag, hs _ (by omega)]
      simp [value, Nat.ne_of_gt hj.1.1]
  exact (congrArg₂ Nat.add (term _ _ _ (by simp [names]) (by simp [names]) h.1.1)
    (term _ _ _ (by simp [names]) (by simp [names]) h.1.2)).trans h.2.symm

end ArborealBunkbed.Alternate
