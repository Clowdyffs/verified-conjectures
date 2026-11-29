import Conjectures.AyyerLinussonRavichandran.PartitionLaw

/-! Eliminate a private vertex from an arbitrary forest fragment. A private
vertex is either isolated or attached to one component of the old vertices. -/
namespace ArborealBunkbed.Eliminate
open PartitionLaw Classical

variable {V W : Type}
abbrev Edge (V : Type) := V × V

def edgeMap (s : V → W) (e : Edge V) : Edge W := (s e.1,s e.2)

noncomputable def fixed (es : List (Edge V)) (f : Obs V) : Obs V :=
  es.foldr (fun e ↦ insertEdge e.1 e.2) f

theorem fixed_append (xs ys : List (Edge V)) (f : Obs V) :
    fixed (xs++ys) f = fixed xs (fixed ys f) := by simp [fixed]

theorem join_comap (s : W → V) (r : Setoid V) (a b : W) :
    join (Setoid.comap s r) a b = Setoid.comap s (join r (s a) (s b)) := by
  ext x y
  change (join (Setoid.comap s r) a b).r x y ↔ (join r (s a) (s b)).r (s x) (s y)
  rw [join_rel,join_rel]
  rfl

noncomputable def ext (r : Setoid V) : Option V → Setoid (Option V)
  | none => Setoid.ker (Option.map (Quotient.mk r))
  | some a => Setoid.comap (fun x ↦ x.getD a) r

def drop (s : Setoid (Option V)) := Setoid.comap some s

@[simp] theorem ext_old (r : Setoid V) (o : Option V) (x y : V) :
    (ext r o).r (some x) (some y) ↔ r.r x y := by
  cases o
  · change some (Quotient.mk r x) = some (Quotient.mk r y) ↔ _
    simp [Quotient.eq]
  · rfl

@[simp] theorem free_left (r : Setoid V) (a : V) : ¬(ext r none).r none (some a) := by
  change ¬ (none : Option (Quotient r)) = some _
  simp

@[simp] theorem free_right (r : Setoid V) (a : V) : ¬(ext r none).r (some a) none := by
  change ¬ some _ = (none : Option (Quotient r))
  simp

@[simp] theorem attached_left (r : Setoid V) (a x : V) :
    (ext r (some a)).r none (some x) ↔ r.r a x := Iff.rfl

@[simp] theorem attached_right (r : Setoid V) (a x : V) :
    (ext r (some a)).r (some x) none ↔ r.r x a := Iff.rfl

@[simp] theorem drop_ext (r : Setoid V) (o : Option V) : drop (ext r o) = r := by
  ext x y
  exact ext_old .. 

theorem ext_join_old (r : Setoid V) (o : Option V) (a b : V) :
    join (ext r o) (some a) (some b) = ext (join r a b) o := by
  cases o with
  | none =>
    ext x y
    rw [join_rel]
    cases x <;> cases y <;> simp [join_rel]
  | some v => exact join_comap _ _ _ _

theorem attach_first (r : Setoid V) (a : V) :
    join (ext r none) (some a) none = ext r (some a) := by
  ext x y
  rw [join_rel]
  cases x with
  | none => cases y <;> simp [Setoid.comm]
  | some x => cases y <;> simp [Setoid.comm]

theorem join_flip (r : Setoid V) (a b : V) : join r a b = join r b a := by
  ext x y
  simp only [join_rel]
  tauto

/-- The remaining old edges after eliminating one initially private vertex.
A loop at the private vertex rejects the whole fixed choice. -/
def reduce : Option V → List (Edge (Option V)) → Option (List (Edge V))
  | _, [] => some []
  | _, (none,none)::_ => none
  | o, (some x,some y)::es => (reduce o es).map ((x,y)::·)
  | none, (some x,none)::es | none, (none,some x)::es => reduce (some x) es
  | some a, (some x,none)::es => (reduce (some a) es).map ((x,a)::·)
  | some a, (none,some x)::es => (reduce (some a) es).map ((a,x)::·)

noncomputable def applyReduced (r : Setoid V) (f : Obs V) : Option (List (Edge V)) → ℝ
  | none => 0
  | some es => fixed es f r

theorem prepend (a b : V) (es : Option (List (Edge V))) (r : Setoid V) (f : Obs V) :
    applyReduced r f (es.map ((a,b)::·)) =
      if r.r a b then 0 else applyReduced (join r a b) f es := by
  cases es <;> simp [applyReduced,fixed,insertEdge]

/-- Elimination is exact for every incoming partition, including one already
identifying some boundary vertices, and every observable on the old vertices. -/
theorem eliminate (es : List (Edge (Option V))) (o : Option V) (r : Setoid V) (f : Obs V) :
    fixed es (f ∘ drop) (ext r o) = applyReduced r f (reduce o es) := by
  induction es generalizing r o with
  | nil => simp [fixed,reduce,applyReduced]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    change (if (ext r o).r x y then 0 else fixed es (f ∘ drop) (join (ext r o) x y)) = _
    cases x <;> cases y
    · simp [reduce,applyReduced,(ext r o).refl]
    · rename_i b
      cases o with
      | none =>
        have hn : ¬ (ext r none).r none (some b) := free_left r b
        simp [hn,reduce,join_flip (ext r none) none (some b),attach_first,ih]
      | some a =>
        change (if r.r a b then 0 else _) = _
        rw [reduce,prepend,show join (ext r (some a)) none (some b) = ext (join r a b) (some a) from
          join_comap (fun x : Option V ↦ x.getD a) r none (some b)]
        split <;> first | rfl | apply ih
    · rename_i a
      cases o with
      | none =>
        have hn : ¬ (ext r none).r (some a) none := free_right r a
        simp [hn,reduce,attach_first,ih]
      | some b =>
        change (if r.r a b then 0 else _) = _
        rw [reduce,prepend,show join (ext r (some b)) (some a) none = ext (join r a b) (some b) from
          join_comap (fun x : Option V ↦ x.getD b) r (some a) none]
        split <;> first | rfl | apply ih
    · rename_i a b
      simp only [ext_old,ext_join_old,reduce,prepend]
      split <;> first | rfl | apply ih

theorem reduce_map (s : V → W) (es : List (Edge (Option V))) (o : Option V) :
    reduce (o.map s) (es.map (edgeMap (Option.map s))) =
      (reduce o es).map (List.map (edgeMap s)) := by
  induction es generalizing o with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    have h0 := ih none
    have h1 (a : V) := ih (some a)
    simp only [Option.map_none] at h0
    simp only [Option.map_some] at h1
    cases x <;> cases y <;> cases o <;>
      simp [edgeMap,reduce,h0,h1, Option.map_map,Function.comp_def]

end ArborealBunkbed.Eliminate
