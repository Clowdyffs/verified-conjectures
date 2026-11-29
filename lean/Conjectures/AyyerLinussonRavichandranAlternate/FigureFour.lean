import Conjectures.AyyerLinussonRavichandranAlternate.ColouringSound

namespace ArborealBunkbed.FigureFour
open SimpleGraph AltStatement Choices

abbrev P := Fin 4 × Bool
def square : List (Fin 4 × Fin 4) := [(0,1),(1,2),(2,3),(3,0)]
def ts : List (Fin 4) := [0]
def full := posts ts ++ alternatives (square.map layers)
def initial (x : P) := 2*x.1.val + x.2.toNat
def count (u v : Fin 4) (s : Bool) : Nat :=
  ((choices (square.map layers)).map fun xs ↦
    match merge (posts ts ++ xs) initial with
    | none => 0
    | some l => if l (u,false) = l (v,s) then 1 else 0).sum

theorem count_eq (u v : Fin 4) (s : Bool) : count u v s = connected square ts u v s := by
  classical
  unfold count connected
  apply congrArg List.sum
  apply List.map_congr_left
  intro xs hx
  have hsub := (chosen_sublist _ _ hx).append_left (posts ts)
  have hnd := (hsub.map pairKey).nodup (show (full.map pairKey).Nodup by decide +kernel)
  have hnat : Function.Injective initial := by
    change ∀ ⦃x y : P⦄, initial x = initial y → x=y
    decide +kernel
  have hc := merge_correct (posts ts ++ xs) ⊥ initial hnd
    (fun e he ↦ ⟨of_decide_eq_true (List.all_eq_true.mp
      (show full.all (fun e ↦ decide (e.1 ≠ e.2)) = true by decide +kernel) e (hsub.subset he)), by simp⟩)
    (by simp) (fun x y ↦ reachable_bot.trans hnat.eq_iff.symm)
  cases hm : merge (posts ts ++ xs) initial with
  | none => simp [hm] at hc; simp [hc]
  | some l => rw [hm] at hc; simp only [hc.1, true_and, hc.2 (u,false) (v,s)]

/-- Figure 4 of ALR v1. The total is the count from an endpoint to itself. -/
theorem printed_counts :
    connected square ts 1 1 false = 14 ∧
    connected square ts 1 3 false = 6 ∧ connected square ts 1 3 true = 4 ∧
    connected square ts 1 2 false = 8 ∧ connected square ts 1 2 true = 2 := by
  simp only [← count_eq]
  decide +kernel
end ArborealBunkbed.FigureFour
