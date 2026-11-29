import Conjectures.AyyerLinussonRavichandran.Devices
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

namespace ArborealBunkbed.ForestAlgebra
open Operators Eliminate Devices PartitionLaw Fragments Classical
variable {V W : Type}

def generators (V : Type) : Set (End V) := Set.range fun e : Edge V ↦ E e.1 e.2
noncomputable def alg (V : Type) : Subalgebra ℝ (End V) := Algebra.adjoin ℝ (generators V)
abbrev A (V : Type) := ↥(alg V)

noncomputable instance : CommRing (A V) := by
  letI : IsMulCommutative (alg V) := Algebra.isMulCommutative_adjoin ℝ (by
    rintro _ ⟨⟨a,b⟩,rfl⟩ _ ⟨⟨c,d⟩,rfl⟩ _
    exact E_comm a b c d)
  exact { (inferInstance : Ring (A V)) with mul_comm := mul_comm' }

noncomputable def atom (a b : V) : A V :=
  ⟨E a b,Algebra.subset_adjoin ⟨(a,b),rfl⟩⟩
noncomputable def scalar {V : Type} (t : ℝ) : A V := algebraMap ℝ (A V) t
noncomputable def weight (m : Rule V) : A V :=
  (m.map fun t ↦ scalar (t.1:ℝ) * (t.2.map fun e ↦ atom e.1 e.2).prod).sum
noncomputable def steps (xs : List (Edge V)) : A V :=
  (xs.map fun e ↦ scalar 64 + atom e.1 e.2).prod

theorem weight_val (m : Rule V) : (weight m : End V) = law m := by
  change (alg V).val (weight m) = _
  simp [weight,law,scalar,wordOp,List.map_map,Function.comp_def,atom,Algebra.algebraMap_eq_smul_one,
    Nat.cast_smul_eq_nsmul,nsmul_eq_mul]

theorem steps_val (xs : List (Edge V)) : (steps xs : End V) = Z xs := by
  change (alg V).val (steps xs) = _
  simp [steps,Z,scalar,List.map_map,Function.comp_def,atom,Algebra.algebraMap_eq_smul_one]

theorem atom_symm (a b : V) : atom a b = atom b a := Subtype.ext (E_symm ..)
@[simp] theorem atom_loop (a : V) : atom a a = 0 := Subtype.ext (E_loop ..)
@[simp] theorem atom_sq (a b : V) : atom a b ^ 2 = 0 := by
  apply Subtype.ext; exact E_square ..
theorem atom_tri (a b c : V) : atom a b * atom a c = atom a b * atom b c :=
  Subtype.ext (E_triangle ..)

end ArborealBunkbed.ForestAlgebra
