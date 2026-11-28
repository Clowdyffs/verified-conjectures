import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Wulf

/-- Largest initial window retained by the construction, including at
even periods. If the period is 2k, two active fragments would require
at least k inactive slots and two active slots inside a k+1 window. -/
def window (T : ℕ) : ℕ := if T = 0 then 0 else T / 2 + 1

/-- Integer slots for a circular arc starting at s with duration w ≤ T. -/
def OnCircle (T s w t : ℕ) : Prop :=
  (s ≤ t ∧ t < s + w) ∨ t + T < s + w

/-- A long edge covers the whole window. A short edge wraps only if its
    start is outside the window, in which case start it at zero. -/
def start (T s w : ℕ) : ℕ :=
  if window T ≤ w ∨ T < s + w then 0 else s

theorem retain {T s w t : ℕ} (hs : s < T) (ht : t < window T)
    (hon : OnCircle T s (min w T) t) :
    start T s w ≤ t ∧ t < start T s w + w := by
  unfold OnCircle at hon
  unfold start
  simp only [window] at *
  split <;> split_ifs at * <;> omega

/-- The conversion only uses upward closure of the success predicate.
For a graph, success means that the active edges contain a spanning tree. -/
theorem unroll {Edge : Type*} (good : Set Edge → Prop) (mono : Monotone good)
    (T : ℕ) (w phase : Edge → ℕ) (hphase : ∀ e, phase e < T)
    (hcirc : ∀ t < T, good {e | OnCircle T (phase e) (min (w e) T) t}) :
    ∃ activation : Edge → ℕ, ∀ t < window T,
      good {e | activation e ≤ t ∧ t < activation e + w e} := by
  refine ⟨fun e => start T (phase e) (w e), ?_⟩
  intro t ht
  exact mono (fun e he => retain (hphase e) ht he) (hcirc t (by unfold window at ht; split at ht <;> omega))

open Finset in
/-- The rank inequality needed by van den Heuvel–Thomassé, Corollary 2.2.
The input deficit bound counts how many edges any one packed tree must
use in A. No availability beyond the number of packed trees is needed. -/
theorem clipped_capacity {E : Type*} [DecidableEq E] (T : ℕ) (w : E → ℕ)
    (tree : Fin T → Finset E) (A : Finset E) (deficit : ℕ)
    (capacity : ∀ e ∈ A, (univ.filter fun i => e ∈ tree i).card ≤ w e)
    (rankBound : ∀ i, deficit ≤ (A.filter fun e => e ∈ tree i).card) :
    T * deficit ≤ ∑ e ∈ A, min (w e) T := by
  classical
  calc
    T * deficit = ∑ _i : Fin T, deficit := by simp
    _ ≤ ∑ i : Fin T, (A.filter fun e => e ∈ tree i).card :=
      sum_le_sum fun i _ => rankBound i
    _ = ∑ e ∈ A, (univ.filter fun i : Fin T => e ∈ tree i).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ _ := sum_le_sum fun e he => le_min (capacity e he)
      (by simpa using (card_filter_le (s := univ) (p := fun i : Fin T => e ∈ tree i)))

/-- Every base spends at least the complement's rank deficit inside A. -/
theorem base_deficit {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E)
    (B A : Finset E) (hb : M.IsBase (B : Set E)) :
    M.eRank.toNat - (M.eRk (M.E \ (A : Set E))).toNat ≤
      (A.filter fun e => e ∈ B).card := by
  have hI : M.Indep ((B \ A : Finset E) : Set E) :=
    hb.indep.subset (fun _ he => (Finset.mem_sdiff.mp he).1)
  have hsub : ((B \ A : Finset E) : Set E) ⊆ M.E \ (A : Set E) := by
    intro e he
    obtain ⟨heB, heA⟩ := Finset.mem_sdiff.mp he
    exact ⟨hb.subset_ground heB, heA⟩
  have hle := ENat.toNat_le_toNat (M.eRk_mono hsub)
    (M.isRkFinite_of_finite (Set.toFinite _)).eRk_lt_top.ne
  rw [hI.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard] at hle
  rw [← hb.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard,
    Finset.filter_mem_eq_inter, Finset.inter_comm]
  have hcount := Finset.card_sdiff_add_card_inter B A
  simp only [ENat.toNat_natCast] at *
  omega

/-- The sufficiency direction of the published circular scheduling theorem
(van den Heuvel and Thomassé, Corollary 2.2) is an explicit input. -/
def CircularPackingTheorem {E : Type*} [Fintype E] (M : Matroid E) : Prop :=
  ∀ (T : ℕ) (w : E → ℕ), 0 < T → (∀ e, w e ≤ T) →
    (∀ A : Finset E, (A : Set E) ⊆ M.E →
      T * (M.eRank.toNat - (M.eRk (M.E \ (A : Set E))).toNat) ≤ ∑ e ∈ A, w e) →
    ∃ phase : E → ℕ, (∀ e, phase e < T) ∧ ∀ t < T,
      M.Spanning {e | e ∈ M.E ∧ OnCircle T (phase e) (w e) t}

/-- From an actual list of T packed bases to a single activation interval
per element. The only mathematical premise beyond the packing is the
published circular matroid theorem. -/
theorem half_of_packed_bases {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E)
    (hc : CircularPackingTheorem M) (T : ℕ) (w : E → ℕ)
    (B : Fin T → Finset E) (bases : ∀ i, M.IsBase (B i : Set E))
    (cap : ∀ e, (Finset.univ.filter fun i => e ∈ B i).card ≤ w e) :
    ∃ activation : E → ℕ, ∀ t < window T,
      M.Spanning {e | e ∈ M.E ∧ activation e ≤ t ∧ t < activation e + w e} := by
  classical
  by_cases hz : T = 0
  · subst T; exact ⟨fun _ => 0, by simp [window]⟩
  obtain ⟨phase, hphase, hspan⟩ := hc T (fun e => min (w e) T) (by omega)
    (fun e => min_le_right _ _) (fun A _ =>
      clipped_capacity T w B A _ (fun e _ => cap e) (fun i => base_deficit M (B i) A (bases i)))
  refine ⟨fun e => start T (phase e) (w e), ?_⟩
  intro t ht
  apply (hspan t (by simp [window, hz] at ht; omega)).superset
  · exact fun e he => ⟨he.1, retain (hphase e) ht he.2⟩

end Wulf
#print axioms Wulf.half_of_packed_bases
