import Conjectures.AyyerLinussonRavichandran.SpokeGraph

namespace ArborealBunkbed.Consequence
open Devices Network Eliminate Operators PartitionLaw ForestAlgebra Expressions SpokeGraph Forcing Classical
open AlternateWitness (src dst)
open SimpleGraph

noncomputable def conn {V : Type} (x y : V) : Obs V := fun r ↦ if r.r x y then 1 else 0
def origin : P := (src,false)
def target (s : Bool) : P := (dst,!s)
noncomputable def gap : Obs P := conn origin (target true) - conn origin (target false)
noncomputable def one {V : Type} : Obs V := fun _ ↦ 1

theorem expect_conn (m : Realization SpokeGraph.V) (x y : P) :
    letI := m.finite
    expect m (conn x y) =
      (64:ℝ)^(bedList m.base m.order).length *
        connectedWeight m.base.graph (1/64) (liftMap m.mark x) (liftMap m.mark y) := by
  letI := m.finite
  classical
  unfold expect
  rw [Z_run]
  congr 1
  exact Network.weight m.base m.order (1/64) _ _

theorem good (h : DominatesAt (1/64)) (m : Realization SpokeGraph.V) : 0 ≤ expect m gap := by
  letI := m.finite
  classical
  have eq := h m.V m.base.graph (m.mark src) (m.mark dst)
  change 0 ≤ expectation m (conn origin (target true) - conn origin (target false))
  rw [map_sub,sub_nonneg]
  change expect m (conn _ _) ≤ expect m (conn _ _)
  rw [expect_conn,expect_conn]
  exact mul_le_mul_of_nonneg_left eq (by positivity)

theorem forced (h : DominatesAt (1/64)) (ts : List SpokeGraph.V) :
    ∀ m : Realization SpokeGraph.V, 0 ≤ expect m (wordOp (AltStatement.posts ts) gap) := by
  induction ts with
  | nil => exact good h
  | cons c cs ih => exact force c (wordOp (AltStatement.posts cs) gap) ih

theorem gap_probe : gap = E origin (target false) one - E origin (target true) one := by
  funext r
  simp only [gap,conn,Pi.sub_apply,E_apply,one]
  split_ifs <;> norm_num

noncomputable def wordA {V : Type} (es : List (Edge V)) : A V :=
  (es.map fun e ↦ atom e.1 e.2).prod
theorem wordA_val {V : Type} (es : List (Edge V)) : (wordA es : End V) = wordOp es := by
  change (alg V).val (wordA es) = _
  simp [wordA,wordOp,atom,List.map_map,Function.comp_def]

noncomputable def post := wordA (AltStatement.posts AlternateWitness.ts)
noncomputable def probe (s : Bool) := atom origin (target s)

theorem fixed_labels {V K : Type} [DecidableEq K] (es : List (Edge V))
    (l g : V → K) (f : Obs V) (hm : Choices.merge es l = some g) :
    fixed es f (Setoid.ker l) = f (Setoid.ker g) := by
  induction es generalizing l with
  | nil => simp [Choices.merge] at hm; subst g; rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [Choices.merge] at hm
    split at hm
    · contradiction
    · rename_i h
      have hn : ¬(Setoid.ker l).r a b := h
      change insertEdge _ _ _ _ = _
      simp only [insertEdge,hn,ite_false,join_ker]
      exact ih _ hm

theorem wired (s : Bool) (f : Obs P) :
    ((probe s * post : A P) : End P) f (nilR P) = f (Setoid.ker (AlternateWitness.contracted s)) := by
  have hi : nilR P = Setoid.ker AlternateWitness.initial := by
    ext x y
    exact AlternateWitness.initial_injective.eq_iff.symm
  rw [hi]
  have hw : wordA (AlternateWitness.fixed s) = probe s * post := rfl
  rw [← hw,wordA_val,word_apply]
  exact fixed_labels _ _ _ _ (AlternateWitness.fixed_labels s)

theorem move_probe (s : Bool) (z : A P) :
    (z : End P) ((post : End P) ((probe s : End P) one)) (nilR P) =
      (z : End P) one (Setoid.ker (AlternateWitness.contracted s)) := by
  have hc (a b c : A P) : a*(b*c)=(c*b)*a := by ring
  have rotate (a b c : A P) (f : Obs P) (r : Setoid P) :
      (a : End P) ((b : End P) ((c : End P) f)) r =
      ((c*b : A P) : End P) ((a : End P) f) r :=
    congrArg (fun z : A P ↦ (z : End P) f r) (hc a b c)
  exact (rotate z post (probe s) one (nilR P)).trans (wired s ((z : End P) one))

end ArborealBunkbed.Consequence
