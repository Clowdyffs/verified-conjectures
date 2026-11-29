import Conjectures.AyyerLinussonRavichandranAlternate.Statement
import Conjectures.AyyerLinussonRavichandranAlternate.RawColourings

namespace ArborealBunkbed.AltStatement
open Choices SimpleGraph Classical

variable {V : Type}

def alternatives {E : Type} (ps : List (E × E)) : List E :=
  ps.flatMap fun p ↦ [p.1,p.2]

theorem chosen_sublist {E : Type} (ps : List (E × E)) (es : List E)
    (h : es ∈ choices ps) : es.Sublist (alternatives ps) := by
  induction ps generalizing es with
  | nil =>
    simp [choices] at h
    simp [h]
  | cons p ps ih =>
    rcases p with ⟨lo,hi⟩
    simp only [choices, List.mem_append, List.mem_map] at h
    rcases h with ⟨xs,hx,rfl⟩ | ⟨xs,hx,rfl⟩
    · exact ((ih xs hx).cons hi).cons_cons lo
    · exact ((ih xs hx).cons_cons hi).cons lo

def rawPair (l : V → Nat) (p : (V × V) × (V × V)) : Alternate.Pair :=
  ⟨l p.1.1,l p.1.2,l p.2.1,l p.2.2⟩

def accepted (l : V → Nat) (es : List (V × V)) : Nat :=
  if (merge es l).isSome then 1 else 0

theorem raw_precompose (ps : List ((V × V) × (V × V))) (name : V → Nat) (l : Nat → Nat) :
    Alternate.raw (ps.map (rawPair name)) l =
      ((choices ps).map (accepted (l ∘ name))).sum := by
  induction ps generalizing l with
  | nil => simp [Alternate.raw, choices, accepted, merge]
  | cons p ps ih =>
    rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
    have term (u v : V) :
        (if l (name u) = l (name v) then 0
          else Alternate.raw (ps.map (rawPair name)) (joinLabel (l (name u)) (l (name v)) ∘ l)) =
          ((choices ps).map (fun xs ↦ accepted (l ∘ name) ((u,v)::xs))).sum := by
      by_cases h : l (name u) = l (name v)
      · simp [h, accepted, merge, Function.comp_def]
      · rw [ite_eq_right h, ih]
        simp [accepted, merge, Function.comp_def,h]
        rfl
    simpa [Alternate.raw, rawPair, choices, List.map_map, Function.comp_def] using
      congrArg₂ Nat.add (term a b) (term c d)

theorem overlay_append (xs ys : List (V × V)) (H : SimpleGraph V) :
    overlay (xs ++ ys) H = overlay ys (overlay xs H) := by
  induction xs generalizing H with
  | nil => rfl
  | cons e xs ih => exact ih _

theorem overlay_sup (xs : List (V × V)) (H J : SimpleGraph V) :
    overlay xs (H ⊔ J) = overlay xs H ⊔ J := by
  induction xs generalizing H with
  | nil => rfl
  | cons e xs ih =>
    simp only [overlay]
    rw [sup_right_comm H J (edge e.1 e.2), ih]

theorem accepted_eq_forest (es : List (V × V)) (init : V → Nat)
    (hi : Function.Injective init) (hn : (es.map pairKey).Nodup)
    (he : ∀ e ∈ es, e.1 ≠ e.2) :
    accepted init es = (if (overlay es ⊥).IsAcyclic then 1 else 0) := by
  classical
  have hc := merge_correct es ⊥ init hn (fun e h ↦ ⟨he e h, by simp⟩) (by simp)
    (fun x y ↦ reachable_bot.trans hi.eq_iff.symm)
  cases h : merge es init with
  | none => simp [h] at hc; simp [accepted,h,hc]
  | some l => simp [h] at hc; simp [accepted,h,hc.1]

theorem overlay_adj {xs : List (V × V)} {H : SimpleGraph V} {a b : V} :
    (overlay xs H).Adj a b ↔ H.Adj a b ∨ ∃ e ∈ xs, (edge e.1 e.2).Adj a b := by
  induction xs generalizing H with
  | nil => simp [overlay]
  | cons e xs ih =>
    simp only [overlay, ih, sup_adj, List.mem_cons]
    grind

end ArborealBunkbed.AltStatement
