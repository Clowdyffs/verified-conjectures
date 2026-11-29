module
public import Conjectures.GridBroadcasting.Laws
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace GridBroadcasting
open Filter Topology

/-- An absorbing process with a uniform bound B on its expected number of
    uncertainties goes extinct if, on rows with at most m uncertainties,
    extinction in one step has probability at least q(m)>0.
    The hypothesis below is the Markov-inequality consequence of these facts. -/
theorem survival_tendsto_zero {s : ℕ → ℝ} {B : ℝ} (hs : ∀ n, 0 ≤ s n)
    (hanti : Antitone s) (q : ℕ → ℝ) (hq : ∀ m, 0 < q m)
    (hstep : ∀ (m n : ℕ), q m * (s n - B / (m+1 : ℝ)) ≤ s n - s (n+1)) :
    Tendsto s atTop (𝓝 0) := by
  let L := ⨅ n, s n
  have hb : BddBelow (Set.range s) := ⟨0, by rintro _ ⟨n,rfl⟩; exact hs n⟩
  have hL : Tendsto s atTop (𝓝 L) := tendsto_atTop_ciInf hanti hb
  have hshift : Tendsto (fun n => s (n+1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have h0 : 0 ≤ L := ge_of_tendsto' hL hs
  suffices L = 0 by simpa [this] using hL
  by_contra hn
  have hpos : 0 < L := lt_of_le_of_ne h0 (Ne.symm hn)
  obtain ⟨m,hm⟩ := exists_nat_gt (B/L)
  have hcut : B / ((m:ℝ)+1) < L := by
    apply (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr
    have := (div_lt_iff₀ hpos).mp hm
    linarith
  have hlim : q m * (L-B/((m:ℝ)+1)) ≤ L-L :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hL.sub tendsto_const_nhds))
      (hL.sub hshift) (hstep m)
  have hc := mul_pos (hq m) (sub_pos.mpr hcut)
  linarith

/-- The finite-row version of the survival inequality, stated directly with state masses.
    This applies to concrete kernels by taking d to be their one-step extinction probability. -/
theorem survival_decrement {α : Type*} [Fintype α]
    (mass d : α → ℝ) (n : α → ℕ) (m : ℕ) (B q : ℝ)
    (hmass : ∀ a, 0 ≤ mass a) (hd : ∀ a, 0 ≤ d a) (hq : 0 ≤ q)
    (hkill : ∀ a, 0 < n a → n a ≤ m → q ≤ d a)
    (hmean : ∑ a, mass a * (n a : ℝ) ≤ B) :
    q * ((∑ a, mass a * (if 0 < n a then (1:ℝ) else 0)) - B/((m:ℝ)+1)) ≤
      ∑ a, mass a * d a := by
  classical
  have hden : 0 < (m:ℝ)+1 := by positivity
  have point (a : α) :
      q * ((if 0 < n a then (1:ℝ) else 0) - (n a : ℝ)/((m:ℝ)+1)) ≤ d a := by
    by_cases hn : 0 < n a
    · simp only [hn, ↓reduceIte]
      by_cases hsmall : n a ≤ m
      · have := hkill a hn hsmall
        have hfrac : 0 ≤ (n a : ℝ)/((m:ℝ)+1) := by positivity
        nlinarith [mul_nonneg hq hfrac]
      · have hnm : (m:ℝ)+1 ≤ n a := by exact_mod_cast (by omega : m+1 ≤ n a)
        have hle : 1 ≤ (n a : ℝ)/((m:ℝ)+1) := (one_le_div hden).mpr hnm
        exact (mul_nonpos_of_nonneg_of_nonpos hq (by linarith)).trans (hd a)
    · simp [Nat.eq_zero_of_not_pos hn,hd]
  calc
    _ ≤ q * ((∑ a, mass a * (if 0 < n a then (1:ℝ) else 0)) -
        (∑ a, mass a*(n a : ℝ))/((m:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right hmean hden.le) _) hq
    _ = ∑ a, mass a * (q * ((if 0 < n a then (1:ℝ) else 0) - (n a : ℝ)/((m:ℝ)+1))) := by
      simp only [div_eq_mul_inv,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ _ := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (point a) (hmass a)

end GridBroadcasting
