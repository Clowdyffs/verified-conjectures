import Conjectures.AyyerLinussonRavichandran.Network
import Conjectures.AyyerLinussonRavichandran.Fragments

namespace ArborealBunkbed.Devices
open PartitionLaw Eliminate Operators Fragments Network Classical
variable {V I J C : Type}

def name : Option V × Bool ≃ Option (Option (V × Bool)) where
  toFun
    | (some v,s) => some (some (v,s))
    | (none,false) => some none
    | (none,true) => none
  invFun
    | some (some (v,s)) => (some v,s)
    | some none => (none,false)
    | none => (none,true)
  left_inv p := by obtain ⟨v,s⟩ := p; cases v <;> cases s <;> rfl
  right_inv p := by rcases p with _ | (_ | ⟨v,s⟩) <;> rfl

def up (p : V × Bool) : Option V × Bool := (some p.1,p.2)
def liftMap (s : V → C) (p : V × Bool) : C × Bool := (s p.1,p.2)
def nilR (V : Type) := Setoid.ker (id : V → V)

noncomputable def added (r : Setoid (V × Bool)) : Setoid (Option V × Bool) :=
  Setoid.comap name (ext (ext r none) none)

theorem added_rel (r : Setoid (V × Bool)) (a b : V × Bool) :
    (added r).r (up a) (up b) ↔ r.r a b := by
  rcases a with ⟨a,s⟩; rcases b with ⟨b,t⟩
  exact (ext_old (ext r none) none _ _).trans (ext_old r none _ _)

theorem added_join (r : Setoid (V × Bool)) (a b : V × Bool) :
    join (added r) (up a) (up b) = added (join r a b) := by
  unfold added
  rw [join_comap]
  change Setoid.comap name (join _ (some (some a)) (some (some b))) = _
  rw [ext_join_old,ext_join_old]

theorem ext_nil (V : Type) : ext (nilR V) none = nilR (Option V) := by
  ext x y
  change (ext (nilR V) none).r x y ↔ x=y
  cases x <;> cases y <;> simp <;> rfl

theorem added_nil : added (nilR (V × Bool)) = nilR (Option V × Bool) := by
  unfold added
  rw [ext_nil,ext_nil]
  ext x y
  exact name.injective.eq_iff

def inner (j : Option (J × Bool)) : Edge (Option (Option (J × Bool))) :=
  match j with
  | none => (some none,none)
  | some (i,s) => (some (some (i,s)),if s then none else some none)

def device (js : List (Option (J × Bool))) : Rule (J × Bool) :=
  lower (lower (patterns (js.map inner)))

theorem extra_names (b : Base V I) (loc : J ↪ V) (j : Option (J × Bool)) :
    edgeMap name ((extend b loc).ports (addedAtom j)) =
      edgeMap (Option.map (Option.map (liftMap loc))) (inner j) := by
  rcases j with _ | ⟨j,(_|_)⟩ <;> rfl

def extraEdges (b : Base V I) (loc : J ↪ V) (js : List (Option (J × Bool))) :=
  js.map fun j ↦ (extend b loc).ports (addedAtom j)

theorem extra_eq (b : Base V I) (loc : J ↪ V) (js : List (Option (J × Bool)))
    (f : Obs (V × Bool)) (r : Setoid (V × Bool)) :
    val (added r) (fun R ↦ f (Setoid.comap up R))
        (patterns (extraEdges b loc js)) =
      val r f (rename (liftMap loc) (device js)) := by
  let F : Obs (Option V × Bool) := fun R ↦ f (Setoid.comap up R)
  have h := val_rename (s := (name : Option V × Bool ≃ _))
    (patterns (extraEdges b loc js)) F (ext (ext r none) none)
  change val (Setoid.comap name (ext (ext r none) none)) F _ = _
  rw [h, ← patterns_rename]
  have hed : (extraEdges b loc js).map (edgeMap name) =
      (js.map inner).map (edgeMap (Option.map (Option.map (liftMap loc)))) := by
    simp [extraEdges,List.map_map,Function.comp_def,extra_names]
  rw [hed,patterns_rename]
  change val (ext (ext r none) none) ((f ∘ drop) ∘ drop) _ = _
  rw [lower_eq,lower_eq,lower_rename,lower_rename]
  rfl

noncomputable def Z (es : List (Edge V)) : End V := (es.map fun e ↦ (64:ℝ) • (1:End V) + E e.1 e.2).prod

theorem Z_run (es : List (Edge V)) (f : Obs V) (r : Setoid V) :
    Z es f r = (64:ℝ)^es.length * run (1/64) es f r := by
  induction es generalizing r with
  | nil => simp [Z,run]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    change 64 * Z es f r + (E a b (Z es f)) r = 64^((a,b)::es).length * PartitionLaw.optional (1/64) (a,b) (run (1/64) es f) r
    simp only [E_apply,PartitionLaw.optional,insertEdge,ih,List.length_cons,pow_succ]
    split <;> ring

theorem Z_val (es : List (Edge V)) (f : Obs V) (r : Setoid V) :
    Z es f r = val r f (patterns es) := (Z_run ..).trans (patterns_eq ..).symm

theorem Z_append (xs ys : List (Edge V)) : Z (xs++ys) = Z xs * Z ys := by simp [Z]

theorem Z_transport (s : V → C) (φ : Setoid V → Setoid C)
    (hr : ∀ r a b, (φ r).r (s a) (s b) ↔ r.r a b)
    (hj : ∀ r a b, join (φ r) (s a) (s b) = φ (join r a b))
    (es : List (Edge V)) (F : Obs C) (r : Setoid V) :
    Z (es.map (edgeMap s)) F (φ r) = Z es (F ∘ φ) r := by
  rw [Z_run,Z_run,List.length_map,transport s φ hr hj]

structure Realization (C : Type) where
  V : Type
  I : Type
  finite : Fintype V
  base : Base V I
  order : Order V I
  mark : C ↪ V

noncomputable def expect (m : Realization C) (f : Obs (C × Bool)) : ℝ :=
  Z (bedList m.base m.order) (fun r ↦ f (Setoid.comap (liftMap m.mark) r)) (nilR _)

def attach (m : Realization C) (at_ : J ↪ C) (js : List (Option (J×Bool)))
    (hn : js.Nodup) (hc : ∀ j, j∈js) : Realization C :=
  letI := m.finite
  ⟨Option m.V, m.I ⊕ J, inferInstance, extend m.base (at_.trans m.mark),
    extendOrder m.order js hn hc, m.mark.trans ⟨some,Option.some_injective _⟩⟩

theorem attach_expect (m : Realization C) (at_ : J ↪ C) (js : List (Option (J×Bool)))
    (hn : js.Nodup) (hc : ∀ j, j∈js) (f : Obs (C × Bool)) :
    expect (attach m at_ js hn hc) f =
      expect m (law (rename (liftMap at_) (device js)) f) := by
  let loc := at_.trans m.mark
  let F : Obs (Option m.V × Bool) :=
    fun r ↦ f (Setoid.comap (up ∘ liftMap m.mark) r)
  have hed : bedList (extend m.base loc) (extendOrder m.order js hn hc) =
      (bedList m.base m.order).map (edgeMap up) ++ extraEdges m.base loc js := by
    simp only [bedList,extendOrder,List.map_append,List.map_map,extraEdges]
    congr 1
    apply List.map_congr_left
    intro i _
    cases i <;> rfl
  change Z (bedList (extend m.base loc) (extendOrder m.order js hn hc)) F (nilR _) = _
  rw [hed,Z_append, ← added_nil]
  change Z ((bedList m.base m.order).map (edgeMap up)) (Z (extraEdges m.base loc js) F) (added (nilR _)) = _
  rw [Z_transport up added added_rel added_join]
  unfold expect
  apply congrArg (fun f ↦ Z (bedList m.base m.order) f (nilR _))
  funext r
  change Z (extraEdges m.base loc js) (fun R ↦ (fun s ↦ f (Setoid.comap (liftMap m.mark) s)) (Setoid.comap up R)) (added r) = _
  rw [Z_val,extra_eq m.base loc js (fun s ↦ f (Setoid.comap (liftMap m.mark) s)) r, ← val_eq]
  have h := val_rename (liftMap m.mark) (rename (liftMap at_) (device js)) f r
  rw [h]
  congr 1
  simp [rename,List.map_map,Function.comp_def,edgeMap,liftMap,loc]

end ArborealBunkbed.Devices
