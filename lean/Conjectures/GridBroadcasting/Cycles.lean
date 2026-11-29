module
public import Conjectures.GridBroadcasting.Potential
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Equiv.TypeTags
@[expose] public section
namespace GridBroadcasting.Local

abbrev Letter := Fin 3

def tripleIndex (a b c : Letter) : ℕ := 9*a.val+3*b.val+c.val

def quadIndex (a b c d : Letter) : ℕ := 3*tripleIndex a b c + d.val

@[simp] theorem quad_prefix (a b c d : Letter) :
    quadIndex a b c d / 3 = tripleIndex a b c := by
  unfold quadIndex
  omega

@[simp] theorem quad_suffix (a b c d : Letter) :
    quadIndex a b c d % 27 = tripleIndex b c d := by
  unfold quadIndex tripleIndex
  omega

@[simp] theorem quad_first (a b c d : Letter) : quadIndex a b c d / 27 = a.val := by
  unfold quadIndex tripleIndex
  omega

theorem quad_lt (a b c d : Letter) : quadIndex a b c d < 81 := by
  unfold quadIndex tripleIndex
  omega

def window3 {n : ℕ} [NeZero n] (x : Fin n → Letter) (i : Fin n) : ℕ :=
  tripleIndex (x i) (x (i+1)) (x ((i+1)+1))

def window4 {n : ℕ} [NeZero n] (x : Fin n → Letter) (i : Fin n) : ℕ :=
  quadIndex (x i) (x (i+1)) (x ((i+1)+1)) (x (((i+1)+1)+1))

theorem sum_vertex_diff {n : ℕ} [NeZero n] (x : Fin n → Letter) (v : ℕ → ℝ) :
    (∑ i, (v (window4 x i % 27) - v (window4 x i / 3))) = 0 := by
  simp only [window4,quad_prefix,quad_suffix,Finset.sum_sub_distrib]
  change (∑ i, v (window3 x (i+1))) - (∑ i, v (window3 x i)) = 0
  have h := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => v (window3 x i))
  exact sub_eq_zero.mpr h

/-- MMP's cyclic domination and superharmonicity inequalities, with real noise
    uniformly quantified and no bound on the length of the cyclic word. -/
theorem cyclic_potential (r : Rule) {p : ℝ} (hp : 0 < p) (hq : p < 1/2) :
    ∃ (W : ℕ → ℝ) (C ε : ℝ), 0 < C ∧ 0 < ε ∧
      (∀ t < 27, KnownTriple t → W t = 0) ∧
      ∀ {n : ℕ} [NeZero n] (x : Fin n → Letter),
        (∑ i, (if (x i).val = 2 then C else 0)) ≤ (∑ i, W (window3 x i)) ∧
        (∑ i, ((List.range 27).map fun t => kernel r p (window4 x i) t * W t).sum)
          + (∑ i, if (x i).val = 2 then ε else 0) ≤ (∑ i, W (window3 x i)) := by
  obtain ⟨W,L,D,C,ε,hC,hε,hknown,hw⟩ := strict_potential_exists r hp hq
  refine ⟨W,C,ε,hC,hε,hknown,?_⟩
  intro n _ x
  have h (i : Fin n) := hw (window4 x i) (quad_lt _ _ _ _)
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).1
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2
  rw [sum_vertex_diff, Finset.sum_sub_distrib] at h₁ h₂
  rw [Finset.sum_sub_distrib] at h₂
  simp only [window4,quad_prefix,quad_first] at h₁ h₂
  refine ⟨sub_nonneg.mp h₁,?_⟩
  unfold window3 window4
  linarith

end GridBroadcasting.Local
