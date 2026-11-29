import Conjectures.AyyerLinussonRavichandran.ForestFold
import Conjectures.AyyerLinussonRavichandran.Eliminate
import Mathlib.Tactic.DeriveFintype

namespace ArborealBunkbed.Network
open SimpleGraph Eliminate PartitionLaw Classical
variable {V I : Type}

/-- The type I gives unique labels to the unordered base edges. -/
structure Base (V I : Type) where
  ends : I → V × V
  distinct : ∀ i, (ends i).1 ≠ (ends i).2
  unique : Function.Injective (pairKey ∘ ends)

inductive Atom (V I : Type) where
  | rung (v : V)
  | horizontal (i : I) (side : Bool)
  deriving DecidableEq, Fintype

def Base.graph (b : Base V I) := SimpleGraph.fromRel fun x y ↦ ∃ i, b.ends i = (x,y)
def Base.ports (b : Base V I) : Atom V I → Edge (V × Bool)
  | .rung v => ((v,false),(v,true))
  | .horizontal i s => (((b.ends i).1,s),((b.ends i).2,s))

theorem Base.nondiag (b : Base V I) (a : Atom V I) : (b.ports a).1 ≠ (b.ports a).2 := by
  cases a with
  | rung => simp [ports]
  | horizontal i s => simpa [ports] using b.distinct i

theorem Base.unique_ports (b : Base V I) : Function.Injective (pairKey ∘ b.ports) := by
  intro p q h
  cases p with
  | rung x =>
    cases q with
    | rung y => simpa [ports,pairKey,Sym2.eq_iff] using h
    | horizontal i t => cases t <;> simp_all [ports,pairKey]
  | horizontal i s =>
    cases q with
    | rung x => cases s <;> simp_all [ports,pairKey]
    | horizontal j t =>
      simp only [Function.comp_apply,ports,pairKey,Sym2.eq_iff,Prod.mk.injEq] at h
      rcases h with ⟨⟨ha,hs⟩,hb,_⟩ | ⟨⟨ha,hs⟩,hb,_⟩
      · exact congrArg₂ Atom.horizontal (b.unique (Sym2.eq_iff.mpr (Or.inl ⟨ha,hb⟩))) hs
      · exact congrArg₂ Atom.horizontal (b.unique (Sym2.eq_iff.mpr (Or.inr ⟨ha,hb⟩))) hs

theorem Base.graph_adj (b : Base V I) (x y : V) :
    b.graph.Adj x y ↔ ∃ i, pairKey (b.ends i) = s(x,y) := by
  simp only [graph,fromRel_adj,pairKey,Sym2.eq_iff]
  constructor
  · rintro ⟨_,⟨i,h⟩ | ⟨i,h⟩⟩
    · exact ⟨i,Or.inl (Prod.ext_iff.mp h)⟩
    · exact ⟨i,Or.inr (Prod.ext_iff.mp h)⟩
  · rintro ⟨i,⟨ha,hb⟩ | ⟨ha,hb⟩⟩
    · exact ⟨ha ▸ hb ▸ b.distinct i, Or.inl ⟨i,Prod.ext ha hb⟩⟩
    · exact ⟨hb ▸ ha ▸ (b.distinct i).symm, Or.inr ⟨i,Prod.ext ha hb⟩⟩

theorem Base.bed_adj (b : Base V I) (x y : V × Bool) :
    (bunkbed b.graph).Adj x y ↔ ∃ e, pairKey (b.ports e) = s(x,y) := by
  rcases x with ⟨v,s⟩
  rcases y with ⟨w,t⟩
  constructor
  · rintro ⟨_, h | h⟩
    all_goals rcases h with ⟨hv, hs⟩ | ⟨hs, hv⟩
    all_goals dsimp only at hv hs
    · subst w
      exact ⟨.rung v, by cases s <;> cases t <;> simp_all [ports,pairKey]⟩
    · obtain ⟨i,he⟩ := (b.graph_adj v w).mp hv
      exact ⟨.horizontal i s, by rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        simp_all [ports,pairKey,Sym2.eq_iff]⟩
    · subst w
      exact ⟨.rung v, by cases s <;> cases t <;> simp_all [ports,pairKey]⟩
    · obtain ⟨i,he⟩ := (b.graph_adj w v).mp hv
      exact ⟨.horizontal i s, by rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        simp_all [ports,pairKey,Sym2.eq_iff]⟩
  · rintro ⟨e,he⟩
    have adj : (bunkbed b.graph).Adj (b.ports e).1 (b.ports e).2 := by
      cases e with
      | rung v => simp [bunkbed,ports]
      | horizontal i s =>
        have ha := (b.graph_adj _ _).mpr ⟨i,rfl⟩
        simp [bunkbed,ports,ha,b.distinct i]
    exact (adj_congr_of_sym2 _ he).mp adj

structure Order (V I : Type) where
  atoms : List (Atom V I)
  distinct : atoms.Nodup
  complete : ∀ a, a ∈ atoms

def bedList (b : Base V I) (o : Order V I) := o.atoms.map b.ports

theorem weight [Fintype V] [DecidableEq V] (b : Base V I) (o : Order V I)
    (w : ℝ) (x y : V × Bool) :
    run w (bedList b o) (fun r ↦ if r.r x y then 1 else 0) (Setoid.ker id) =
      connectedWeight b.graph w x y := by
  rw [run_reachable]
  apply scan_bunkbed
  · rw [bedList,List.map_map]
    exact o.distinct.map b.unique_ports
  · intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact b.nondiag a
  · ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp [bedList,Function.comp_def,mem_edgeSet,b.bed_adj,o.complete]

/-- Attach one new base vertex to a duplicate-free indexed set of old neighbours. -/
def extend {J : Type} (b : Base V I) (at_ : J ↪ V) : Base (Option V) (I ⊕ J) where
  ends
    | .inl i => (some (b.ends i).1,some (b.ends i).2)
    | .inr j => (some (at_ j),none)
  distinct i := by cases i <;> simp [b.distinct]
  unique := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        apply congrArg Sum.inl
        apply b.unique
        simp only [Function.comp_apply,pairKey,Sym2.eq_iff,Option.some.injEq] at h ⊢
        exact h
      | inr j => simp [pairKey,Sym2.eq_iff] at h
    | inr j =>
      cases y with
      | inl i => simp [pairKey,Sym2.eq_iff] at h
      | inr k => simpa [pairKey,Sym2.eq_iff] using h

def oldAtom {J : Type} : Atom V I ↪ Atom (Option V) (I ⊕ J) where
  toFun
    | .rung v => .rung (some v)
    | .horizontal i s => .horizontal (.inl i) s
  inj' := by intro x y h; cases x <;> cases y <;> simp_all

def addedAtom {J : Type} : Option (J × Bool) ↪ Atom (Option V) (I ⊕ J) where
  toFun
    | none => .rung none
    | some (j,s) => .horizontal (.inr j) s
  inj' := by intro x y h; cases x <;> cases y <;> simp_all [Prod.ext_iff]

def extendOrder {J : Type} (o : Order V I) (js : List (Option (J × Bool)))
    (hn : js.Nodup) (hc : ∀ j, j ∈ js) : Order (Option V) (I ⊕ J) where
  atoms := o.atoms.map oldAtom ++ js.map addedAtom
  distinct := by
    rw [List.nodup_append]
    refine ⟨o.distinct.map oldAtom.injective, hn.map addedAtom.injective, ?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hy
    cases j <;> cases a <;> cases hj
  complete x := by
    cases x with
    | rung v =>
      cases v with
      | none => exact List.mem_append_right _ (List.mem_map.mpr ⟨none,hc _,rfl⟩)
      | some v => exact List.mem_append_left _ (List.mem_map.mpr ⟨.rung v,o.complete _,rfl⟩)
    | horizontal i s =>
      cases i with
      | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨.horizontal i s,o.complete _,rfl⟩)
      | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨some (j,s),hc _,rfl⟩)

end ArborealBunkbed.Network
