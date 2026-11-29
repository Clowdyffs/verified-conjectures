import Conjectures.AyyerLinussonRavichandranAlternate.ColouringSound

namespace ArborealBunkbed.AlternateWitness
open AltStatement Choices SimpleGraph

abbrev V := Fin 31
abbrev P := V × Bool

def occ (i : Fin 21) : V := ⟨i.val, by omega⟩
def centre (i : Fin 10) : V := ⟨21+i.val, by omega⟩

def es : List (V × V) := (List.finRange 21).flatMap fun i ↦
  (if h : 0 < i.val then [(occ ⟨i.val-1, by omega⟩,occ i)] else []) ++
    [(occ i,centre Construction.word[i])]

def ts : List V := (List.finRange 10).map centre
def core := SimpleGraph.fromRel fun u v ↦ (u,v) ∈ es
def src : V := 0
def dst : V := 20

def probe (same : Bool) : P × P := ((src,false),(dst,!same))
def fixed (same : Bool) := probe same :: posts ts

def initial (p : P) : Nat :=
  if p.1.val < 21 then 2*p.1.val + p.2.toNat
  else 42 + (p.1.val-21) + 10*p.2.toNat

def contracted (same : Bool) (p : P) : Nat :=
  if p.1.val < 21 then
    if p = (dst,!same) then 0 else 2*p.1.val + p.2.toNat
  else 42+(p.1.val-21)

theorem initial_injective : Function.Injective initial := by
  change ∀ ⦃x y : P⦄, initial x = initial y → x = y
  decide +kernel

theorem fixed_labels (s : Bool) : merge (fixed s) initial = some (contracted s) := by
  cases s <;> decide +kernel

theorem map_to_raw (s : Bool) :
    (es.map layers).map (rawPair (contracted s)) = Alternate.group (Core.coreEdges s 1 1) := by
  cases s <;> decide +kernel

def wired (s : Bool) :=
  ((choices (es.map layers)).map fun xs ↦ accepted initial (fixed s ++ xs)).sum

theorem wired_eq_raw (s : Bool) :
    wired s = Alternate.raw (Alternate.group (Core.coreEdges s 1 1)) id := by
  rw [← map_to_raw, raw_precompose]
  unfold wired
  apply congrArg List.sum
  apply List.map_congr_left
  intro xs _
  simp [accepted,merge_append,fixed_labels]

theorem no_dup (s : Bool) :
    ((fixed s ++ alternatives (es.map layers)).map pairKey).Nodup := by
  cases s <;> decide +kernel

theorem no_loops (s : Bool) :
    ∀ e ∈ fixed s ++ alternatives (es.map layers), e.1 ≠ e.2 := by
  have h : (fixed s ++ alternatives (es.map layers)).all (fun e ↦ decide (e.1 ≠ e.2)) = true := by
    cases s <;> decide +kernel
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

noncomputable def total : Nat := by
  classical
  exact ((choices (es.map layers)).map fun xs ↦
    if (overlay (posts ts ++ xs) ⊥).IsAcyclic then 1 else 0).sum

theorem wired_add_connected (s : Bool) :
    wired s + connected es ts src dst (!s) = total := by
  classical
  unfold wired connected total
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro xs hx
  have sub := (chosen_sublist _ _ hx).append_left (fixed s)
  have hn := (sub.map pairKey).nodup (no_dup s)
  have he (e) (hm : e ∈ fixed s ++ xs) := no_loops s e (sub.subset hm)
  rw [accepted_eq_forest _ _ initial_injective hn he]
  let H : SimpleGraph P := overlay (posts ts ++ xs) ⊥
  let e := probe s
  have hg : overlay (fixed s ++ xs) ⊥ = H ⊔ edge e.1 e.2 := by
    change overlay (posts ts ++ xs) (⊥ ⊔ edge e.1 e.2) = _
    rw [overlay_sup]
  have ne : e.1 ≠ e.2 := he _ (List.mem_cons_self ..)
  have hadj : ¬H.Adj e.1 e.2 := by
    intro hh
    rcases overlay_adj.mp hh with h | ⟨f,hf,ha⟩
    · exact h
    · have key := ((adj_edge ..).mp ha).1
      exact (List.nodup_cons.mp hn).1 (List.mem_map.mpr ⟨f,hf,key⟩)
  have sep : (H ⊔ edge e.1 e.2).IsAcyclic ↔ H.IsAcyclic ∧ ¬H.Reachable e.1 e.2 := by
    rw [isAcyclic_sup_fromEdgeSet_iff]
    simp [ne,hadj]
  change (if (overlay (fixed s ++ xs) ⊥).IsAcyclic then 1 else 0) +
    (if H.IsAcyclic ∧ H.Reachable e.1 e.2 then 1 else 0) = (if H.IsAcyclic then 1 else 0)
  rw [hg]
  by_cases a : H.IsAcyclic <;> by_cases r : H.Reachable e.1 e.2 <;> simp [sep,a,r]

open Classical in
theorem core_keys : (es.map pairKey).toFinset = core.edgeFinset := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet]
    change _ ↔ x ≠ y ∧ ((x,y) ∈ es ∨ (y,x) ∈ es)
    rw [List.mem_toFinset, List.mem_map]
    have nd (p) (hp : p ∈ es) : p.1 ≠ p.2 :=
      of_decide_eq_true (List.all_eq_true.mp
        (show es.all (fun e ↦ decide (e.1 ≠ e.2)) = true by decide +kernel) p hp)
    constructor
    · rintro ⟨p,hp,he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨nd p hp, Or.inl hp⟩
      · exact ⟨(nd p hp).symm, Or.inr hp⟩
    · rintro ⟨_,h | h⟩
      · exact ⟨(x,y),h,rfl⟩
      · exact ⟨(y,x),h,Sym2.eq_swap⟩

theorem false_of_wired (h : wired false < wired true) : ¬ AltStatement.Conjecture := by
  intro hc
  have le := hc V core es ts (by decide +kernel) core_keys (by decide +kernel) src dst
  have hs := wired_add_connected true
  have hx := wired_add_connected false
  simp only [Bool.not_true, Bool.not_false] at hs hx
  omega

end ArborealBunkbed.AlternateWitness
