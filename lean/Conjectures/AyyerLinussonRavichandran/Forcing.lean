import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Module
import Conjectures.AyyerLinussonRavichandran.Devices
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity

namespace ArborealBunkbed.Forcing
open Devices Network Eliminate Fragments Operators PartitionLaw Classical

variable {C : Type}
def leafJS : List (Option (Unit × Bool)) := [some ((),false),some ((),true),none]
def twigJS : List (Option (Bool × Bool)) :=
  [some (false,false),some (false,true),some (true,false),some (true,true),none]

theorem leafN : leafJS.Nodup := by decide
theorem leafC : ∀ j, j ∈ leafJS := by decide
theorem twigN : twigJS.Nodup := by decide
theorem twigC : ∀ j, j ∈ twigJS := by decide

def singleton (c : C) : Unit ↪ C := ⟨fun _ ↦ c,fun _ _ _ ↦ Subsingleton.elim ..⟩

def leaf (m : Realization C) (c : C) := attach m (singleton c) leafJS leafN leafC

def repLeaf (m : Realization C) (c : C) : Nat → Realization C
  | 0 => m
  | k+1 => leaf (repLeaf m c k) c

def leafInput : Rule (Unit × Bool) :=
  [(262144,[]),(4096,[]),(4096,[]),(64,[]),(4096,[]),(64,[]),(64,[]),
    (1,[(((),false),((),true))])]

theorem leafLaw (c : C) :
    law (rename (liftMap (singleton c)) (device leafJS)) =
      (274624:ℝ) • (1:End (C×Bool)) + E (c,false) (c,true) := by
  have printed : device leafJS = leafInput := by decide +kernel
  rw [printed]
  simp [leafInput,rename,liftMap,singleton,law,wordOp,edgeMap]
  module

theorem leaf_expect (m : Realization C) (c : C) (f : Obs (C×Bool)) :
    expect (leaf m c) f = expect m (((274624:ℝ) • 1 + E (c,false) (c,true)) f) := by
  rw [leaf,attach_expect,leafLaw]

theorem rep_expect (m : Realization C) (c : C) (f : Obs (C×Bool)) (k : Nat) :
    expect (repLeaf m c k) f =
      expect m ((((274624:ℝ) • 1 + E (c,false) (c,true))^k) f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [repLeaf,leaf_expect,ih,pow_succ]; rfl

noncomputable def expectation (m : Realization C) : Obs (C×Bool) →ₗ[ℝ] ℝ where
  toFun := expect m
  map_add' f g := by
    unfold expect
    change Z _ ((fun R ↦ f (Setoid.comap _ R)) + (fun R ↦ g (Setoid.comap _ R))) _ = _
    rw [map_add]; rfl
  map_smul' x f := by
    unfold expect
    change Z _ (x • (fun R ↦ f (Setoid.comap _ R))) _ = _
    rw [map_smul]; rfl

theorem nil_power (e : End C) (he : e*e=0) (k : Nat) :
    ((1:End C) + e)^k = 1 + (k:ℝ) • e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih]
    simp [add_mul,mul_add,smul_mul_assoc,he,add_smul,Nat.cast_succ]
    abel

/-- If every ordinary graph has nonnegative expectation, adjoining arbitrarily
many pendant leaves gives the same inequality conditioned on the specified rung. -/
theorem force (c : C) (f : Obs (C×Bool))
    (h : ∀ m : Realization C, 0 ≤ expect m f) :
    ∀ m : Realization C, 0 ≤ expect m (E (c,false) (c,true) f) := by
  intro m
  let e := E (c,false) (c,true)
  let d := (1 / 274624 : ℝ)
  have hs : (d • e)*(d • e)=0 := by
    simp [smul_mul_assoc,mul_smul_comm,e,E_square]
  have idn : (274624:ℝ) • (1+ d • e) = (274624:ℝ) • 1 + e := by
    simp [smul_add,smul_smul,d]
  have allk (k : Nat) : 0 ≤ expectation m f + (k:ℝ)*(d*expectation m (e f)) := by
    have hh := h (repLeaf m c k)
    rw [rep_expect] at hh
    change 0 ≤ expectation m ((((274624:ℝ) • 1 + e)^k) f) at hh
    rw [← idn,smul_pow,nil_power _ hs] at hh
    simp only [LinearMap.smul_apply,LinearMap.add_apply,Module.End.one_apply,map_smul,map_add,
      smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right hh (by positivity)
  by_contra! hn
  change expectation m (e f) < 0 at hn
  have hd : d * expectation m (e f) < 0 := mul_neg_of_pos_of_neg (by norm_num [d]) hn
  obtain ⟨k,hk⟩ := exists_nat_gt (expectation m f / -(d*expectation m (e f)))
  have hp := (div_lt_iff₀ (neg_pos.mpr hd)).mp hk
  linarith [allk k]

end ArborealBunkbed.Forcing
