import Conjectures.AyyerLinussonRavichandran.SpokeGraph

namespace ArborealBunkbed.Compression
open Devices Eliminate Operators PartitionLaw Fragments ForestAlgebra Expressions SpokeGraph
open AlternateWitness (contracted occ centre)
open FullCore (port)

def letter (i : Fin 21) := 42+Construction.word[i].val
def xy (s : Bool) (i : Fin 21) := (port s i 0,port s i 1)
def hEdges (s : Bool) (i : Fin 21) : List (Edge Nat) :=
  if 0 < i.val then [(port s (i.val-1) 0,port s i 0),(port s (i.val-1) 1,port s i 1)] else []
def hMenus (s : Bool) (i : Fin 21) : List WeightedMenu.Menu :=
  if 0 < i.val then [FullCore.path (port s (i.val-1) 0) (port s i 0)
    (port s (i.val-1) 1) (port s i 1)] else []
def menus (s : Bool) (i : Fin 21) :=
  hMenus s i ++ [FullCore.spoke (port s i 0) (port s i 1) (letter i)]

theorem stage_eq (s : Bool) : FullCore.stages s = positions.flatMap (menus s) := rfl

theorem pin_edges : ∀ s i, (horizontal i).map (edgeMap (contracted s)) = hEdges s i := by decide +kernel
theorem pin_rung : ∀ s i, edgeMap (contracted s) (rung (occ i)) = xy s i := by decide +kernel
theorem pin_centre : ∀ s (i : Fin 10), edgeMap (contracted s) (rung (centre i)) =
      (42+i.val,42+i.val) := by decide +kernel
theorem pin_spoke : ∀ s i (p : Bool×Bool),
    contracted s (liftMap (spokeEnds i) p) =
      Bundle.vertex (port s i 0) (port s i 1) (letter i) (Bundle.tag p) := by decide +kernel

theorem rename_twice {X Y Z : Type} (s : X → Y) (t : Y → Z) (m : Rule X) :
    rename t (rename s m) = rename (t ∘ s) m := by
  simp [rename,List.map_map,Function.comp_def,edgeMap]

theorem compress_twig (s : Bool) (i : Fin 21) : rename (contracted s) (twig i) =
    rename (Bundle.vertex (port s i 0) (port s i 1) (letter i)) Bundle.reducedMenu := by
  rw [twig,rename_twice,← Bundle.reduced_eq,rename_twice]
  congr 1
  exact funext (pin_spoke s i)

theorem edges_rename {X Y : Type} (xs : List (Edge X)) (s : X → Y) :
    ((edgesExpr xs).rename s).operator = steps (xs.map (edgeMap s)) := by
  simp [edgesExpr,rename_seq,op_seq,List.map_map,Function.comp_def,Expr.rename,Expr.operator,
    steps,optionalRule,rename,weight,scalar,map_ofNat]

theorem paths (s : Bool) (i : Fin 21) :
    steps (hEdges s i) = ((hMenus s i).map weight).prod := by
  by_cases h : 0 < i.val
  · simp [hEdges,hMenus,h,FullCore.path,steps,weight,scalar,map_ofNat]; ring
  · simp [hEdges,hMenus,h,steps]

theorem cell_op (s : Bool) (i : Fin 21) :
    (((cell i).rename (contracted s)).operator) =
      scalar Bundle.scale * ((menus s i).map weight).prod := by
  simp only [cell,Expr.rename,Expr.operator,edges_rename,blockEdges,List.map_append,List.map_cons,
    List.map_nil,pin_edges,pin_rung,steps_append,compress_twig]
  rw [paths]
  have h := Bundle.normalized (port s i 0) (port s i 1) (letter i)
  simp only [xy,steps,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [show (scalar 64 : A Nat) = 64 from map_ofNat (algebraMap ℝ (A Nat)) 64]
  change ((_ * (64 + atom (port s i 0) (port s i 1))) * _) = _
  rw [mul_assoc,h]
  simp [menus,mul_left_comm]

theorem central (s : Bool) :
    ((edgesExpr centreEdges).rename (contracted s)).operator = scalar ((64:ℝ)^10) := by
  rw [edges_rename]
  simp only [centreEdges,steps,List.map_map,Function.comp_def,pin_centre,atom_loop,add_zero]
  rw [List.map_const',List.prod_replicate]
  change (scalar 64 : A Nat)^10 = _
  exact (map_pow (algebraMap ℝ (A Nat)) 64 10).symm

theorem flat_prod {X : Type} (xs : List X) (f : X → List WeightedMenu.Menu) :
    ((xs.flatMap f).map weight).prod = (xs.map fun x ↦ ((f x).map weight).prod).prod := by
  induction xs <;> simp_all

noncomputable def factor : ℝ := 64^10*Bundle.scale^21
theorem factor_pos : 0 < factor := by unfold factor; positivity [Bundle.scale_pos]

theorem core_op (s : Bool) : (core.rename (contracted s)).operator =
    scalar factor * ((FullCore.stages s).map weight).prod := by
  simp only [core,Expr.rename,Expr.operator,central,rename_seq,op_seq,List.map_map,Function.comp_def,cell_op]
  rw [List.prod_map_mul,List.map_const',List.prod_replicate,stage_eq,flat_prod]
  have len : positions.length=21 := by decide
  rw [len]
  simp only [factor,scalar,map_mul,map_pow,mul_assoc]

end ArborealBunkbed.Compression
