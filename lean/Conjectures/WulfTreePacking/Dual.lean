import Conjectures.WulfTreePacking.Circular

namespace Wulf

/-- The sufficiency direction of van den Heuvel–Thomassé Theorem 2.1,
allowing loops of weight zero (equivalently, delete them). -/
def IndependentArcs {E : Type*} [Fintype E] (M : Matroid E) : Prop :=
  ∀ (T : ℕ) (w : E → ℕ), 0 < T → (∀ e, w e ≤ T) →
    (∀ A : Finset E, (A : Set E) ⊆ M.E →
      ∑ e ∈ A, w e ≤ T * (M.eRk (A : Set E)).toNat) →
    ∃ phase : E → ℕ, (∀ e, phase e < T) ∧ ∀ t < T,
      M.Indep {e | e ∈ M.E ∧ OnCircle T (phase e) (w e) t}

def after (T a b : ℕ) := if a+b < T then a+b else a+b-T

theorem end_in_period {T a b : ℕ} (ha : a<T) (hb : b≤T) : after T a b < T := by
  unfold after; split <;> omega

theorem complementary {T a b t : ℕ} (ha : a<T) (hb : b≤T) (ht : t<T) :
    OnCircle T (after T a b) (T-b) t ↔ ¬ OnCircle T a b t := by
  unfold after OnCircle; split <;> omega

/-- The density condition in the dual is exactly the coverage condition in
the primal, including all integral clipping/ground-set cases. -/
theorem dual_density {E : Type*} [Fintype E] (M : Matroid E)
    (A : Finset E) (sub : (A : Set E) ⊆ M.E) (w : E → ℕ) (T : ℕ)
    (small : ∀ e, w e ≤ T)
    (primal : T * (M.eRank.toNat - (M.eRk (M.E \ (A : Set E))).toNat) ≤ ∑ e ∈ A, w e) :
    ∑ e ∈ A, (T - w e) ≤ T * (M✶.eRk (A : Set E)).toNat := by
  classical
  have rfin (M' : Matroid E) (S : Set E) : M'.eRk S ≠ ⊤ :=
    (M'.isRkFinite_of_finite (Set.toFinite S)).eRk_lt_top.ne
  have f := (M.eRank_ne_top_iff).mpr (inferInstance : M.RankFinite)
  have h := congrArg ENat.toNat (M.eRk_dual_add_eRank _ sub)
  rw [ENat.toNat_add (rfin _ _) f, Set.encard_coe_eq_coe_finsetCard,
    ENat.toNat_add (rfin _ _) (by simp), ENat.toNat_natCast] at h
  have order := ENat.toNat_le_toNat (M.eRk_le_eRank (M.E \ (A : Set E))) f
  have mult : T*(M.eRank.toNat - (M.eRk (M.E \ (A : Set E))).toNat) +
       T*(M✶.eRk (A : Set E)).toNat = T*A.card := by
    rw [← Nat.mul_add]; congr 1; omega
  have total : (∑ e ∈ A, (T-w e)) + (∑ e ∈ A, w e) = T*A.card := by
    rw [← Finset.sum_add_distrib]
    simp [Nat.sub_add_cancel (small _), Nat.mul_comm]
  omega

/-- The published spanning corollary is fully reduced to the independent
arc theorem on the dual, without introducing any custom axioms. -/
theorem spanning_of_dual_arcs {E : Type*} [Fintype E] (M : Matroid E)
    (ih : IndependentArcs M✶) : CircularPackingTheorem M := by
  classical
  intro T w hp small density
  obtain ⟨s, hs, hc⟩ := ih T (fun e => T-w e) hp (fun _ => Nat.sub_le ..)
    (fun A hA => dual_density M A hA w T small (density A hA))
  refine ⟨fun e => after T (s e) (T-w e), fun e => end_in_period (hs e) (Nat.sub_le ..), ?_⟩
  intro t ht
  apply (M.spanning_iff_compl_coindep (by intro e he; exact he.1)).mpr
  apply (hc t ht).subset
  intro e he
  refine ⟨he.1, ?_⟩
  by_contra h
  apply he.2
  refine ⟨he.1, ?_⟩
  have hcirc := (complementary (hs e) (b := T-w e) (Nat.sub_le ..) ht).mpr h
  simpa [Nat.sub_sub_self (small e)] using hcirc

end Wulf
#print axioms Wulf.spanning_of_dual_arcs
