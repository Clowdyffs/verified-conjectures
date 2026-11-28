module
public import Conjectures.LamiGiovannetti.Statement
import Mathlib.Tactic.NormNum

@[expose] public section
namespace LamiGiovannetti

def noise : Map := ⟨33, ⟨⟨26,0,0⟩,⟨0,19,0⟩,⟨0,0,17⟩⟩, ⟨2,0,9⟩⟩

theorem physical : Channel noise := by
  norm_num [Channel, noise, choiDet, M.det, M.normSq, M.cof, M.tr, M.act, V.cross, V.dot]

theorem different_survive : ¬ cutoff noise Unitary 2 := by
  intro h
  have hu (a : ℝ) : Unitary (rot a 0 1 0) := by
    refine ⟨a,0,1,0,?_,rfl⟩
    simpa [rot, sq] using add_pos_of_nonneg_of_pos (mul_self_nonneg a) zero_lt_one
  have h' := h [rot 15 0 1 0, rot 19 0 1 0] rfl (by simp [hu])
  norm_num [EB, chain, comp, noise, rot, choiDet, M.mul, M.act, M.tr, M.cof, M.det,
    M.normSq, V.plus, V.scale, V.dot, V.cross] at h'

end LamiGiovannetti
