import Conjectures.AyyerLinussonRavichandran.Operators

namespace ArborealBunkbed.Fragments
open Operators PartitionLaw Eliminate Classical
variable {V W : Type}

/-- The absent edge carries integer weight 64 and the present edge weight 1. -/
def patterns : List (Edge V) → Rule V
  | [] => [(1,[])]
  | e::es => (patterns es).map (fun t ↦ (64*t.1,t.2)) ++
             (patterns es).map (fun t ↦ (t.1,e::t.2))

noncomputable def val (s : Setoid V) (f : Obs V) (m : Rule V) : ℝ :=
  (m.map fun t ↦ (t.1:ℝ)*fixed t.2 f s).sum

theorem val_eq (m : Rule V) (f : Obs V) (r : Setoid V) : val r f m = law m f r := by
  induction m with
  | nil => rfl
  | cons t m ih => simp [val,law,word_apply] at ih ⊢; exact ih

theorem patterns_eq (es : List (Edge V)) (f : Obs V) (r : Setoid V) :
    val r f (patterns es) = (64:ℝ)^es.length * run (1/64) es f r := by
  induction es generalizing r with
  | nil => simp [val,patterns,fixed,run]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    change val r f (patterns ((a,b)::es)) =
      64^((a,b)::es).length * PartitionLaw.optional (1/64) (a,b) (run (1/64) es f) r
    have first (m : Rule V) : (m.map (fun t ↦ (64*(t.1:ℝ))*fixed t.2 f r)).sum =
        64 * val r f m := by
      induction m with
      | nil => simp [val]
      | cons t m ind =>
        simp only [List.map_cons,List.sum_cons,val] at ind ⊢
        rw [ind]; ring
    simp only [patterns,val,List.map_append,List.map_map,List.sum_append,Function.comp_def,
      List.length_cons,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    rw [first,ih]
    by_cases hab : r.r a b
    · simp [fixed,PartitionLaw.optional,insertEdge,hab]; ring
    · simp only [fixed,List.foldr_cons,PartitionLaw.optional,insertEdge,hab,ite_false]
      have h := ih (join r a b)
      unfold val fixed at h
      rw [h]
      ring

def lower (m : Rule (Option V)) : Rule V :=
  m.filterMap fun t ↦ (reduce none t.2).map (t.1,·)

theorem lower_eq (m : Rule (Option V)) (f : Obs V) (r : Setoid V) :
    val (ext r none) (f ∘ drop) m = val r f (lower m) := by
  induction m with
  | nil => rfl
  | cons t m ih =>
    simp only [val,List.map_cons,List.sum_cons] at ih ⊢
    rw [eliminate,ih]
    cases he : reduce none t.2 with
    | none => simp [lower,he,applyReduced]
    | some es => simp [lower,he,applyReduced]

def rename (s : V → W) (m : Rule V) : Rule W :=
  m.map (fun t ↦ (t.1,t.2.map (edgeMap s)))

theorem lower_rename (s : V → W) (m : Rule (Option V)) :
    lower (rename (Option.map s) m) = rename s (lower m) := by
  induction m with
  | nil => rfl
  | cons t m ih =>
    have h := reduce_map s t.2 none
    simp only [Option.map_none] at h
    cases hr : reduce none t.2 <;> simp [lower,rename,h,hr] at ih ⊢ <;> exact ih

theorem patterns_rename (s : V → W) (es : List (Edge V)) :
    patterns (es.map (edgeMap s)) = rename s (patterns es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [patterns,ih,rename,List.map_map,Function.comp_def]

theorem fixed_comap (s : V → W) (es : List (Edge V)) (f : Obs V) (r : Setoid W) :
    fixed es f (Setoid.comap s r) = fixed (es.map (edgeMap s)) (fun r ↦ f (Setoid.comap s r)) r := by
  induction es generalizing r with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    change (if r.r (s a) (s b) then 0 else _) = (if r.r (s a) (s b) then 0 else _)
    rw [join_comap]
    split <;> first | rfl | apply ih

theorem val_rename (s : V → W) (m : Rule V) (f : Obs V) (r : Setoid W) :
    val (Setoid.comap s r) f m = val r (fun r ↦ f (Setoid.comap s r)) (rename s m) := by
  simp [val,rename,List.map_map,Function.comp_def,fixed_comap]

/-- Transport a forest scan along any exact extension of partitions. -/
theorem transport (s : V → W) (φ : Setoid V → Setoid W)
    (hr : ∀ r a b, (φ r).r (s a) (s b) ↔ r.r a b)
    (hj : ∀ r a b, join (φ r) (s a) (s b) = φ (join r a b))
    (es : List (Edge V)) (w : ℝ) (F : Obs W) (r : Setoid V) :
    run w (es.map (edgeMap s)) F (φ r) = run w es (F ∘ φ) r := by
  induction es generalizing r with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    change PartitionLaw.optional w (s a,s b) (run w (es.map (edgeMap s)) F) (φ r) =
      PartitionLaw.optional w (a,b) (run w es (F ∘ φ)) r
    simp only [PartitionLaw.optional,insertEdge,hr,hj,ih]

end ArborealBunkbed.Fragments
