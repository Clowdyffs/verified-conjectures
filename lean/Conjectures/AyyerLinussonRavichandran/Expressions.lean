import Conjectures.AyyerLinussonRavichandran.Algebra
import Conjectures.AyyerLinussonRavichandran.WeightedMenu

namespace ArborealBunkbed.Expressions
open Operators Devices PartitionLaw Eliminate Fragments ForestAlgebra Classical

variable {V W : Type}
inductive Expr (V : Type) where
  | unit
  | atom (m : Rule V)
  | prod (a b : Expr V)
  | power (a : Expr V) (n : Nat)

noncomputable def Expr.operator : Expr V → A V
  | .unit => 1
  | .atom m => weight m
  | .prod a b => a.operator * b.operator
  | .power a n => a.operator ^ n

def Expr.rename (s : V → W) : Expr V → Expr W
  | .unit => .unit
  | .atom r => .atom (Fragments.rename s r)
  | .prod a b => .prod (a.rename s) (b.rename s)
  | .power a n => .power (a.rename s) n

theorem Expr.natural (s : V → W) (e : Expr V) (f : Obs V) (r : Setoid W) :
    (e.operator : End V) f (Setoid.comap s r) =
      ((e.rename s).operator : End W) (fun t ↦ f (Setoid.comap s t)) r := by
  induction e generalizing r f with
  | unit => rfl
  | atom m => simpa only [operator,Expr.rename,weight_val,← val_eq] using val_rename s m f r
  | prod a b ha hb =>
    change (a.operator : End V) ((b.operator : End V) f) (Setoid.comap s r) =
      ((a.rename s).operator : End W) (((b.rename s).operator : End W) _) r
    rw [ha]; simp_rw [hb]
  | power a n ha =>
    change ((a.operator : End V)^n) f (Setoid.comap s r) =
      (((a.rename s).operator : End W)^n) _ r
    induction n generalizing r f with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ,pow_succ]
      change ((a.operator : End V)^n) ((a.operator : End V) f) (Setoid.comap s r) =
        (((a.rename s).operator : End W)^n) (((a.rename s).operator : End W) _) r
      rw [ih]; simp_rw [ha]

def seq (xs : List (Expr V)) := xs.foldr Expr.prod .unit
theorem op_seq (xs : List (Expr V)) : (seq xs).operator = (xs.map Expr.operator).prod := by
  induction xs <;> simp_all [seq,Expr.operator]

theorem rename_seq (xs : List (Expr V)) (s : V → W) :
    (seq xs).rename s = seq (xs.map (Expr.rename s)) := by
  induction xs <;> simp_all [seq,Expr.rename]

theorem fixed_take (es : List (Nat×Nat)) (f : Obs Nat) (l : Nat → Nat) :
    fixed es f (Setoid.ker l) =
      ((WeightedMenu.take l es).map (fun l' ↦ f (Setoid.ker l'))).getD 0 := by
  induction es generalizing l with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    change insertEdge a b (fixed es f) (Setoid.ker l) = _
    simp only [insertEdge,join_ker,WeightedMenu.take]
    have h : (Setoid.ker l).r a b ↔ l a = l b := Iff.rfl
    by_cases hh : l a=l b
    · simp [hh,h.mpr hh]
    · simp [hh,mt h.mp hh,ih]

theorem read_menus (ms : List WeightedMenu.Menu) (l : Nat → Nat) :
    (((ms.map weight).prod : A Nat) : End Nat) (fun _ ↦ 1) (Setoid.ker l) =
      (WeightedMenu.raw ms l : ℝ) := by
  induction ms generalizing l with
  | nil => simp [WeightedMenu.raw]
  | cons m ms ih =>
    change (weight m : End Nat) ((((ms.map weight).prod : A Nat) : End Nat) (fun _ ↦ 1)) (Setoid.ker l) = _
    rw [weight_val,← val_eq,WeightedMenu.raw,Nat.cast_list_sum]
    unfold val
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rw [fixed_take]
    unfold WeightedMenu.eval
    cases h : WeightedMenu.take l t.2 with
    | none => simp [h]
    | some l' =>
      simp only [h,Option.map_some,Option.getD_some,Function.comp_apply,Nat.cast_mul]
      rw [ih]

end ArborealBunkbed.Expressions
