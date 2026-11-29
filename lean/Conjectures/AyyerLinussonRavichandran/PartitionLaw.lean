import Conjectures.AyyerLinussonRavichandran.ForestFold
import Conjectures.AyyerLinussonRavichandranAlternate.RawColourings

/-! Forest weights acting on an arbitrary observable of the terminal partition. -/
namespace ArborealBunkbed.PartitionLaw
open Classical
variable {V K : Type}

noncomputable def join (r : Setoid V) (a b : V) : Setoid V :=
  Setoid.ker (joinLabel (Quotient.mk r a) (Quotient.mk r b) ∘ Quotient.mk r)

theorem join_rel (r : Setoid V) (a b x y : V) :
    (join r a b).r x y ↔
      r.r x y ∨ (r.r x a ∧ r.r y b) ∨ (r.r x b ∧ r.r y a) := by
  change joinLabel _ _ (Quotient.mk r x) = joinLabel _ _ (Quotient.mk r y) ↔ _
  simp [Alternate.join_eq_iff, Quotient.eq]

theorem join_ker [DecidableEq K] (l : V → K) (a b : V) :
    join (Setoid.ker l) a b = Setoid.ker (joinLabel (l a) (l b) ∘ l) := by
  ext x y
  rw [join_rel]
  exact (Alternate.join_eq_iff (l a) (l b) (l x) (l y)).symm

theorem old_le_join (r : Setoid V) (a b : V) : r ≤ join r a b :=
  fun x y h ↦ (join_rel ..).mpr (Or.inl h)

theorem joined (r : Setoid V) (a b : V) : (join r a b).r a b :=
  (join_rel ..).mpr (Or.inr (Or.inl ⟨r.refl a, r.refl b⟩))

theorem join_le (r t : Setoid V) (a b : V) (h : r ≤ t) (hab : t.r a b) : join r a b ≤ t := by
  intro x y hxy
  rcases (join_rel ..).mp hxy with old | ⟨ha,hb⟩ | ⟨hb,ha⟩
  · exact h old
  · exact t.trans (t.trans (h ha) hab) (t.symm (h hb))
  · exact t.trans (t.trans (h hb) (t.symm hab)) (t.symm (h ha))

theorem join_commute (r : Setoid V) (a b c d : V) :
    join (join r a b) c d = join (join r c d) a b := by
  have sub (a b c d : V) : join (join r a b) c d ≤ join (join r c d) a b :=
    join_le _ _ _ _ (join_le _ _ _ _ ((old_le_join r c d).trans (old_le_join _ a b)) (joined ..))
      ((old_le_join (join r c d) a b) (joined r c d))
  exact le_antisymm (sub a b c d) (sub c d a b)

abbrev Obs (V : Type) := Setoid V → ℝ

noncomputable def insertEdge (a b : V) (f : Obs V) (r : Setoid V) : ℝ :=
  if r.r a b then 0 else f (join r a b)

noncomputable def optional (w : ℝ) (e : V × V) (f : Obs V) (r : Setoid V) : ℝ :=
  f r + w*insertEdge e.1 e.2 f r

noncomputable def run (w : ℝ) (es : List (V × V)) (f : Obs V) : Obs V :=
  es.foldr (optional w) f

theorem run_reachable [DecidableEq K] (w : ℝ) (es : List (V × V)) (l : V → K) (s t : V) :
    run w es (fun r ↦ if r.r s t then 1 else 0) (Setoid.ker l) = scan w s t es l := by
  induction es generalizing l with
  | nil => simp [run,scan,Setoid.ker]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    change optional w (a,b) (run w es _) (Setoid.ker l) = _
    simp only [optional, insertEdge, join_ker, scan, ih]
    change _ + w*(if l a = l b then 0 else _) = _
    split <;> simp_all

end ArborealBunkbed.PartitionLaw
