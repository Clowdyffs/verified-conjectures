import Conjectures.AyyerLinussonRavichandran.Consequence
import Conjectures.AyyerLinussonRavichandran.Compression
import Conjectures.AyyerLinussonRavichandran.FullCertificate.Cross.S0
import Conjectures.AyyerLinussonRavichandran.FullCertificate.Same.S0

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace ArborealBunkbed
open PartitionLaw Operators Devices ForestAlgebra SpokeGraph Expressions Consequence

theorem natural_one {V W : Type} (e : Expr V) (f : V → W) :
    (e.operator : End V) Consequence.one (Setoid.ker f) =
      ((e.rename f).operator : End W) Consequence.one (nilR W) := by
  have eq : Setoid.comap f (nilR W) = Setoid.ker f := by ext x y; rfl
  have k : (fun t : Setoid W ↦ @Consequence.one V (Setoid.comap f t)) = Consequence.one := rfl
  simpa only [eq,k] using Expr.natural f e Consequence.one (nilR W)

theorem scaled_read (a : ℝ) (ms : List WeightedMenu.Menu) :
    ((scalar a * (ms.map weight).prod : A Nat) : End Nat) Consequence.one (nilR Nat) =
      a*(WeightedMenu.raw ms id : ℝ) := by
  have hr : (((ms.map weight).prod : A Nat) : End Nat) Consequence.one (nilR Nat) =
      (WeightedMenu.raw ms id : ℝ) := by
    have h : (@Consequence.one Nat) = (fun _ : Setoid Nat ↦ (1:ℝ)) := rfl
    rw [h]
    exact read_menus ms id
  exact congrArg (a * ·) hr

theorem model_read {V : Type} (e : Expr V) (t : V → Nat) (a : ℝ) (ms : List WeightedMenu.Menu)
    (h : (e.rename t).operator = scalar a * (ms.map weight).prod) :
    (e.operator : End V) Consequence.one (Setoid.ker t) =
      a*(WeightedMenu.raw ms id : ℝ) :=
  (natural_one e t).trans <|
    (congrArg (fun z : A Nat ↦ (z : End Nat) Consequence.one (nilR Nat)) h).trans (scaled_read a ms)

theorem contracted_value (s : Bool) :
    (core.operator : End P) Consequence.one (Setoid.ker (AlternateWitness.contracted s)) =
      Compression.factor * (WeightedMenu.raw (FullCore.stages s) id : ℝ) :=
  model_read core (AlternateWitness.contracted s) Compression.factor (FullCore.stages s) (Compression.core_op s)

theorem observed (z q : End P) (r : Setoid P) : z (q gap) r =
    z (q ((probe false : End P) Consequence.one)) r -
      z (q ((probe true : End P) Consequence.one)) r := by
  have ep (s : Bool) : (probe s : End P) = E origin (target s) := rfl
  simp only [ep,gap_probe,map_sub,Pi.sub_apply]

theorem forced_order (h : DominatesAt (1/64)) (z : A P) (hz : Realizes z) :
    (z : End P) Consequence.one (Setoid.ker (AlternateWitness.contracted true)) ≤
      (z : End P) Consequence.one (Setoid.ker (AlternateWitness.contracted false)) := by
  obtain ⟨m,hm⟩ := hz
  have hp : (post : End P) = wordOp (AltStatement.posts AlternateWitness.ts) := wordA_val _
  have pos : 0 ≤ expect m ((post : End P) gap) := hp.symm ▸ (forced h AlternateWitness.ts m)
  apply sub_nonneg.mp
  calc
    0 ≤ expect m ((post : End P) gap) := pos
    _ = (z : End P) ((post : End P) gap) (nilR P) := hm _
    _ = _ := (observed (z : End P) (post : End P) (nilR P)).trans
      (congrArg₂ (·-·) (move_probe false z) (move_probe true z))

/-- On some finite simple graph with the common activity 1/64 and all rungs
optional, the same-sheet forest connection has strictly smaller weight. -/
theorem ordinary_false_at_one_over_64 : ¬ DominatesAt (1/64) := by
  intro h
  have ho := forced_order h core.operator core_realizes
  have nonneg := (contracted_value true).symm.le.trans (ho.trans (contracted_value false).le)
  have reversed : WeightedMenu.raw (FullCore.stages false) id <
      WeightedMenu.raw (FullCore.stages true) id := by
    rw [FullCertificate.Cross.count_eq,FullCertificate.Same.count_eq]
    decide +kernel
  exact (not_le_of_gt (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr reversed) Compression.factor_pos)) nonneg

/-- Disproof of ALR v1, Conjecture 1.7, equation (3). -/
theorem ordinary_false : ¬ Conjecture := by
  intro h
  apply ordinary_false_at_one_over_64
  intro V _ _ G u v
  exact h V G (1/64) (by norm_num) u v

end ArborealBunkbed
