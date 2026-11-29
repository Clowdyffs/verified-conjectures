import Conjectures.AyyerLinussonRavichandran.Expressions
import Conjectures.AyyerLinussonRavichandran.Bundle
import Conjectures.AyyerLinussonRavichandranAlternate.AlternateWitness

set_option maxRecDepth 8000
namespace ArborealBunkbed.SpokeGraph
open Operators Devices Network PartitionLaw Eliminate Fragments ForestAlgebra Expressions Forcing
open AlternateWitness (occ centre src dst)
abbrev V := Fin 31
abbrev P := V × Bool

def pathBase : Base V (Fin 20) where
  ends i := (occ i.castSucc,occ i.succ)
  distinct := by decide +kernel
  unique := by change ∀ ⦃i j : Fin 20⦄, _ → i=j; decide +kernel

def positions := List.finRange 21
def letters := List.finRange 10
def rung (v : V) : Edge P := ((v,false),(v,true))
def centreEdges := letters.map fun c ↦ rung (centre c)

def horizontal (i : Fin 21) : List (Edge P) :=
  if h : i.val > 0 then
    [((occ ⟨i.val-1,by omega⟩,false),(occ i,false)),
     ((occ ⟨i.val-1,by omega⟩,true),(occ i,true))] else []

def blockEdges (i : Fin 21) := horizontal i ++ [rung (occ i)]
def originalOrder : Order V (Fin 20) where
  atoms := letters.map (fun j ↦ .rung (centre j)) ++ positions.flatMap fun (i : Fin 21) ↦
    (if h : 0 < i.val then [Atom.horizontal (⟨i.val-1,by omega⟩ : Fin 20) false,.horizontal (⟨i.val-1,by omega⟩ : Fin 20) true]
    else []) ++ [.rung (occ i)]
  distinct := by decide +kernel
  complete := by decide +kernel

def identityModel {B I : Type} [Fintype B] (b : Base B I) (o : Order B I) : Realization B :=
  ⟨B,I,inferInstance,b,o,Function.Embedding.refl _⟩

theorem identity_model {B I : Type} [Fintype B] (b : Base B I) (o : Order B I)
    (f : Obs (B × Bool)) : expect (identityModel b o) f =
      (steps (bedList b o) : End (B × Bool)) f (nilR (B × Bool)) := by
  rw [steps_val]
  unfold expect identityModel
  congr 2

def skeleton := identityModel pathBase originalOrder
theorem order_eq : bedList pathBase originalOrder = centreEdges ++ positions.flatMap blockEdges := by decide +kernel

def spokeEnds (i : Fin 21) : Bool ↪ V where
  toFun b := if b then centre Construction.word[i] else occ i
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all [centre,occ,Fin.ext_iff] <;> omega

def twig (i : Fin 21) : Rule P := rename (liftMap (spokeEnds i)) (device twigJS)
def optionalRule {A : Type} (e : Edge A) : Rule A := [(64,[]),(1,[e])]
def edgesExpr {A : Type} (es : List (Edge A)) : Expr A := seq (es.map (Expr.atom ∘ optionalRule))

theorem optional_weight {A : Type} (e : Edge A) :
    weight (optionalRule e) = scalar 64 + atom e.1 e.2 := by
  simp [ForestAlgebra.weight,optionalRule,scalar,map_ofNat]

theorem edges_op {A : Type} (es : List (Edge A)) : (edgesExpr es).operator = steps es := by
  simp [edgesExpr,op_seq,steps,List.map_map,Expr.operator,Function.comp_def,optional_weight]

def cell (i : Fin 21) : Expr P :=
  .prod (edgesExpr (blockEdges i)) (.power (.atom (twig i)) Bundle.copies)

def core : Expr P := .prod (edgesExpr centreEdges) (seq (positions.map cell))

def Realizes (z : A P) : Prop := ∃ m : Realization V,
  ∀ f : Obs P, expect m f = (z : End P) f (nilR P)

theorem skeleton_realizes : Realizes (steps (centreEdges ++ positions.flatMap blockEdges)) := by
  rw [← order_eq]
  exact ⟨identityModel pathBase originalOrder,fun f ↦ by
    simpa only [P,V] using identity_model pathBase originalOrder f⟩

theorem extend_realizes {z : A P} (hz : Realizes z) (i : Fin 21) (n : Nat) :
    Realizes (z * weight (twig i)^n) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨attach m (spokeEnds i) twigJS twigN twigC,fun f ↦ ?_⟩
    rw [attach_expect,hm,show z*weight (twig i)^(n+1) = (z*weight (twig i)^n)*weight (twig i) by rw [pow_succ,mul_assoc]]
    change (↑(z*weight (twig i)^n) : End P) (law (twig i) f) _ =
      (↑(z*weight (twig i)^n) : End P) ((weight (twig i) : End P) f) _
    rw [weight_val]

theorem all_realizes (is_ : List (Fin 21)) {z : A P} (hz : Realizes z) :
    Realizes (z*(is_.map (fun i ↦ weight (twig i)^Bundle.copies)).prod) := by
  induction is_ generalizing z with
  | nil => simpa using hz
  | cons i is_ ih =>
    simpa [mul_assoc] using ih (extend_realizes hz i Bundle.copies)

theorem steps_append {A : Type} (xs ys : List (Edge A)) :
    steps (xs++ys) = steps xs * steps ys := by simp [steps]
theorem steps_flat {A B : Type} (f : B → List (Edge A)) (xs : List B) :
    steps (xs.flatMap f) = (xs.map fun x ↦ steps (f x)).prod := by
  induction xs <;> simp_all [steps_append,steps]

theorem core_realizes : Realizes core.operator := by
  have h := all_realizes positions skeleton_realizes
  rw [steps_append,steps_flat] at h
  simp only [core,Expr.operator,edges_op,op_seq,List.map_map,Function.comp_def,cell]
  simp only [Expr.operator,edges_op,List.prod_map_mul,mul_assoc] at h ⊢
  exact h

end ArborealBunkbed.SpokeGraph
