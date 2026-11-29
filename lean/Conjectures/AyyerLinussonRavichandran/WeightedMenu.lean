import Conjectures.AyyerLinussonRavichandranAlternate.RawColourings

/-! A weighted boundary partition certificate retaining every three-port state. -/
namespace ArborealBunkbed.WeightedMenu
open Alternate

abbrev E := Nat × Nat
abbrev Menu := List (Nat × List E)
abbrev Labels := Nat → Nat

def ends (es : List E) := es.flatMap fun e ↦ [e.1,e.2]
def ports (m : Menu) := m.flatMap fun t ↦ ends t.2
def support (ms : List Menu) := ms.flatMap ports

def take (l : Labels) : List E → Option Labels
  | [] => some l
  | (a,b)::es => if l a = l b then none else take (joinLabel (l a) (l b) ∘ l) es

def eval (k : Labels → Nat) (l : Labels) (t : Nat × List E) : Nat :=
  t.1 * ((take l t.2).map k).getD 0

def raw : List Menu → Labels → Nat
  | [], _ => 1
  | m::ms, l => (m.map (eval (raw ms) l)).sum

theorem take_congr {xs : List Nat} {f g : Labels} (h : Agree xs f g)
    (es : List E) (he : ends es ⊆ xs) :
    match take f es, take g es with
    | none, none => True
    | some f', some g' => Agree xs f' g'
    | _, _ => False := by
  induction es generalizing f g with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have ha : a ∈ xs := he (by simp [ends])
    have hb : b ∈ xs := he (by simp [ends])
    simp only [take]
    by_cases hab : f a = f b
    · simp [hab,(h a ha b hb).mp hab]
    · simp only [hab, mt (h a ha b hb).mpr hab, ite_false]
      exact ih (agree_join h ha hb) (fun x hx ↦ he (by simp [ends] at hx ⊢; exact Or.inr (Or.inr hx)))

theorem raw_congr {ms : List Menu} {f g : Labels} (h : Agree (support ms) f g) :
    raw ms f = raw ms g := by
  induction ms generalizing f g with
  | nil => rfl
  | cons m ms ih =>
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    have he : ends t.2 ⊆ support (m::ms) := by
      intro x hx
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,ht,hx⟩)
    have hc := take_congr h t.2 he
    unfold eval
    cases hf : take f t.2 <;> cases hg : take g t.2 <;> simp_all
    rename_i u v
    have eq := ih (f := u) (g := v)
      (fun x hx y hy ↦ hc x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))
    simp [eq]

def Fits (bag : List Nat) (f : Labels) : Prop :=
  (∀ x ∉ bag, f x = 16+x) ∧ (∀ x ∈ bag, ∀ y ∉ bag, f x ≠ 16+y)

theorem fits_ref {live bag : List Nat} (h : live ⊆ bag) (p : Nat) :
    Fits bag (reference live p) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ reference_ne live p (fun e ↦ hy (e ▸ hx))⟩
  simp [reference, mt (@h x) hx]

theorem fits_join {bag : List Nat} {f : Labels} (h : Fits bag f)
    {a b : Nat} (ha : a ∈ bag) (hb : b ∈ bag) :
    Fits bag (joinLabel (f a) (f b) ∘ f) := by
  constructor
  · intro x hx
    simp [joinLabel,h.1 x hx,(h.2 b hb x hx).symm]
  · intro x hx y hy
    simp only [Function.comp_apply,joinLabel]
    split
    · exact h.2 a ha y hy
    · exact h.2 x hx y hy

theorem fits_take {bag : List Nat} {f g : Labels} {es : List E}
    (h : Fits bag f) (he : ends es ⊆ bag) (hs : take f es = some g) : Fits bag g := by
  induction es generalizing f with
  | nil =>
    have eq : f=g := by simpa [take] using hs
    exact eq ▸ h
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [take] at hs
    split at hs
    · contradiction
    · exact ih (fits_join h (he (by simp [ends])) (he (by simp [ends])))
        (fun x hx ↦ he (by simp [ends] at hx ⊢; exact Or.inr (Or.inr hx))) hs

theorem boundary {xs bag live : List Nat} {f g : Labels}
    (hf : Fits bag f) (hg : Fits bag g)
    (hc : xs.filter (fun x ↦ bag.contains x) ⊆ live) (ha : Agree live f g) :
    Agree xs f g := by
  intro x hx y hy
  by_cases h₁ : x ∈ bag <;> by_cases h₂ : y ∈ bag
  · exact ha x (hc (by simp [hx,h₁])) y (hc (by simp [hy,h₂]))
  · simp [hf.1 y h₂,hg.1 y h₂,hf.2 x h₁ y h₂,hg.2 x h₁ y h₂]
  · simp [hf.1 x h₁,hg.1 x h₁,(hf.2 y h₂ x h₁).symm,(hg.2 y h₂ x h₁).symm]
  · simp [hf.1 x h₁,hg.1 x h₁,hf.1 y h₂,hg.1 y h₂]

structure Entry where
  key : Nat
  value : Nat
  links : Nat
abbrev Row := Nat → Entry
def child (e : Entry) (j : Nat) := (e.links >>> (12*j)) % 4096
def value (after : Row) (j : Nat) := if j=0 then 0 else (after (j-1)).value

def point (old live : List Nat) (key : Nat) (es : List E) (after : Row) (size j : Nat) : Bool :=
  match take (reference old key) es with
  | none => j == 0
  | some f => 0 < j && j ≤ size && compareOn live f (reference live (after (j-1)).key)

def check (m : Menu) (old live : List Nat) (row after : Row) (size i : Nat) : Bool :=
  let e := row i
  (m.zipIdx.all fun (t,k) ↦ point old live e.key t.2 after size (child e k)) &&
    e.value == (m.zipIdx.map fun (t,k) ↦ t.1*value after (child e k)).sum

theorem sound_step {m : Menu} {ms : List Menu} {old live : List Nat}
    (hn : live ⊆ old ++ ports m)
    (hc : (support ms).filter (fun x ↦ (old ++ ports m).contains x) ⊆ live)
    (row after : Row) (n size : Nat)
    (hv : ∀ i < n, check m old live row after size i = true)
    (hs : ∀ i < size, raw ms (reference live (after i).key) = (after i).value) :
    ∀ i < n, raw (m::ms) (reference old (row i).key) = (row i).value := by
  intro i hi
  have h := hv i hi
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  rw [raw, h.2]
  apply congrArg List.sum
  conv_lhs => rw [← List.zipIdx_map_fst 0 m, List.map_map]
  apply List.map_congr_left
  intro tk hk
  obtain ⟨t,k⟩ := tk
  have hp := List.all_eq_true.mp h.1 (t,k) hk
  have ht : t ∈ m := by
    have hm := List.mem_map_of_mem (f := Prod.fst) hk
    simpa using hm
  have he : ends t.2 ⊆ old ++ ports m := fun x hx ↦
    List.mem_append_right old (List.mem_flatMap.mpr ⟨t,ht,hx⟩)
  let j := child (row i) k
  change point old live (row i).key t.2 after size j = true at hp
  change eval (raw ms) _ t = t.1 * value after j
  unfold eval
  cases eq : take (reference old (row i).key) t.2 with
  | none =>
    simp [point,eq] at hp
    simp [hp,value]
  | some f =>
    simp [point,eq] at hp
    have ha := boundary (fits_take (fits_ref (List.subset_append_left ..) _) he eq)
      (fits_ref hn _) hc (compareOn_sound hp.2)
    rw [Option.map_some, Option.getD_some, raw_congr ha, hs _ (by omega)]
    simp [value, Nat.ne_of_gt hp.1.1]

end ArborealBunkbed.WeightedMenu
