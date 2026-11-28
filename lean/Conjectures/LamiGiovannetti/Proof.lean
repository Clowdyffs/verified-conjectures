module
public import Conjectures.LamiGiovannetti.Expansion
public import Conjectures.LamiGiovannetti.Squares
public import Conjectures.LamiGiovannetti.Checks
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti

/-- Every single unitary, repeated in both gaps, breaks entanglement. -/
theorem fixed_breaks : fixedCutoff noise 2 := by
  rintro g ⟨w,x,y,z,_,rfl⟩
  change 0 ≤ choiDet (chain noise [rot w x y z, rot w x y z]) (-1)
  let u := w/20
  let v := (y-u)/20
  have h := Expansion.determinant_expansion u x v z
  have hw : 20*u = w := by dsimp [u]; ring
  have hy : u+20*v = y := by dsimp [v]; ring
  rw [hw,hy] at h
  rw [h]
  exact expanded_nonneg _ _ _ _

/-- Conjecture 1, arXiv:1411.2517v4, Eq. (73), is false. -/
theorem conjecture_false : ¬ Conjecture := by
  intro h
  exact different_survive ((h noise physical 2).2.mpr fixed_breaks)

end LamiGiovannetti
