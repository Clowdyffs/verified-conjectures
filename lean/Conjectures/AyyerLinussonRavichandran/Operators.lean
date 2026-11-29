import Mathlib.Algebra.Module.Pi
import Conjectures.AyyerLinussonRavichandran.Eliminate
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Ring

namespace ArborealBunkbed.Operators
open PartitionLaw Eliminate Classical

variable {V : Type}
abbrev End (V : Type) := Module.End ℝ (Obs V)

noncomputable def E (a b : V) : End V where
  toFun := insertEdge a b
  map_add' f g := by ext r; by_cases h : r.r a b <;> simp [insertEdge,h]
  map_smul' x f := by ext r; by_cases h : r.r a b <;> simp [insertEdge,h]

theorem E_apply (a b : V) (f : Obs V) (r : Setoid V) :
    E a b f r = if r.r a b then 0 else f (join r a b) := rfl

theorem E_symm (a b : V) : E a b = E b a := by
  ext f r
  simp only [E_apply,join_flip r a b]
  rw [show r.r a b ↔ r.r b a from ⟨r.symm,r.symm⟩]

theorem E_loop (a : V) : E a a = 0 := by
  ext f r
  simp [E_apply,r.refl]

theorem two (a b c d : V) (f : Obs V) (r : Setoid V) :
    (E a b * E c d) f r =
      if r.r a b ∨ (join r a b).r c d then 0 else f (join (join r a b) c d) := by
  change E a b (E c d f) r = _
  simp only [E_apply]
  split_ifs <;> tauto

theorem E_comm (a b c d : V) : Commute (E a b) (E c d) := by
  ext f r
  rw [two,two,join_commute]
  have hc : (r.r a b ∨ (join r a b).r c d) ↔ (r.r c d ∨ (join r c d).r a b) := by
    simp only [join_rel]
    constructor <;> rintro (h | h | ⟨h,k⟩ | ⟨h,k⟩)
    · tauto
    · tauto
    · exact Or.inr (Or.inr (Or.inl ⟨r.symm h, r.symm k⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r.symm k, r.symm h⟩))
    · tauto
    · tauto
    · exact Or.inr (Or.inr (Or.inl ⟨r.symm h, r.symm k⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r.symm k, r.symm h⟩))
  simp [hc]

theorem E_square (a b : V) : E a b * E a b = 0 := by
  ext f r
  simp [two,joined]

theorem E_triangle (a b c : V) : E a b * E a c = E a b * E b c := by
  ext f r
  rw [two,two]
  let t := join r a b
  have h : t.r a b := joined ..
  have he : t.r a c ↔ t.r b c := ⟨fun z ↦ t.trans (t.symm h) z, t.trans h⟩
  have eq : join t a c = join t b c := by
    ext x y
    rw [join_rel t a c x y,join_rel t b c x y]
    have e (z : V) : t.r z a ↔ t.r z b := ⟨fun w ↦ t.trans w h, fun w ↦ t.trans w (t.symm h)⟩
    rw [e x,e y]
  change (if r.r a b ∨ t.r a c then 0 else f (join t a c)) = _
  rw [he,eq]

noncomputable def wordOp (es : List (Edge V)) : End V := (es.map fun e ↦ E e.1 e.2).prod

theorem word_apply (es : List (Edge V)) (f : Obs V) : wordOp es f = fixed es f := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change E e.1 e.2 (wordOp es f) = insertEdge e.1 e.2 (fixed es f)
    rw [ih]; rfl

abbrev Rule (V : Type) := List (Nat × List (Edge V))
noncomputable def law (m : Rule V) : End V := (m.map fun t ↦ (t.1 : ℝ) • wordOp t.2).sum

noncomputable def soft (w : ℝ) (a b : V) : End V := 1 + w • E a b

theorem soft_apply (w : ℝ) (a b : V) (f : Obs V) (r : Setoid V) :
    soft w a b f r = optional w (a,b) f r := rfl

end ArborealBunkbed.Operators
