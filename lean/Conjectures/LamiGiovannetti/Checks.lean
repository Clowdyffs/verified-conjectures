module
public import Conjectures.LamiGiovannetti.Witness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti

def diagonal (a b c t : ℝ) : Map :=
  ⟨1, ⟨⟨a,0,0⟩,⟨0,b,0⟩,⟨0,0,c⟩⟩,⟨0,0,t⟩⟩

/-- Example 3 specialized to a single qubit, including the exact boundary λ=1/3. -/
theorem depolarizing_det (r : ℝ) :
    choiDet (diagonal r r r 0) (-1) = (1-3*r)*(1+r)^3 := by
  simp only [choiDet,diagonal,M.normSq,M.cof,M.tr,M.act,M.det,V.cross,V.dot]; ring

/-- Example 1 at zero temperature, the pure-output case of Theorem 4.
After k stages replace a by a^k. -/
theorem damping_det (a : ℝ) :
    choiDet (diagonal a a (a^2) (1-a^2)) (-1) = -16*a^4 := by
  simp only [choiDet,diagonal,M.normSq,M.cof,M.tr,M.act,M.det,V.cross,V.dot]; ring

/-- The identity between two uses of the witness noise preserves entanglement. -/
theorem identity_two :
    choiDet (comp noise noise) (-1) / (comp noise noise).s^4 =
      -38990423705/52089208083 := by
  norm_num [choiDet,comp,noise,M.mul,M.act,M.tr,M.cof,M.det,M.normSq,V.plus,V.scale,V.cross,V.dot]

theorem different_value :
    let f := chain noise [rot 15 0 1 0,rot 19 0 1 0]
    choiDet f (-1)/f.s^4 = -1960004025837403447747745901389/97291320336557114527438066558977147 := by
  norm_num [chain,rot,choiDet,comp,noise,M.mul,M.act,M.tr,M.cof,M.det,M.normSq,V.plus,V.scale,V.cross,V.dot]

end LamiGiovannetti
