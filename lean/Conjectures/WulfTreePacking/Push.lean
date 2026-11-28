import Conjectures.WulfTreePacking.Dual

namespace Wulf
variable {E : Type*}

def active (M : Matroid E) (T : ℕ) (w phase : E → ℕ) (x : ℕ) : Set E :=
  {e | e ∈ M.E ∧ OnCircle T (phase e) (w e) x}

/-- Moving the phase by one preserves every old point except possibly the
start. This covers arcs crossing the period boundary and singleton arcs. -/
theorem keep_when_pushed {T s d t : ℕ} (hs : s<T) (ht : t<T)
    (hne : t≠s) (on : OnCircle T s d t) : OnCircle T (after T s 1) d t := by
  unfold after OnCircle at *; split <;> omega

/-- First exchange invariant in the proof of Theorem 2.1. An element is
pushable when already in the closure of the other edges at its start.
Shifting its arc one slot forwards cannot shrink a pointwise closure. -/
theorem push_preserves_closure [DecidableEq E] (M : Matroid E) (w phase : E → ℕ)
    (T : ℕ) (e : E) (hs : phase e < T) 
    (pushable : e ∈ M.closure (active M T w phase (phase e) \ {e}))
    (x : ℕ) (hx : x < T) :
    M.closure (active M T w phase x) ⊆
      M.closure (active M T w (Function.update phase e (after T (phase e) 1)) x) := by
  let moved := Function.update phase e (after T (phase e) 1)
  have other (y : ℕ) : active M T w phase y \ {e} ⊆ active M T w moved y := by
    intro f hf
    have hne : f ≠ e := hf.2
    exact ⟨hf.1.1, by simpa [moved, Function.update_of_ne hne] using hf.1.2⟩
  apply M.closure_subset_closure_of_subset_closure
  intro f hf
  by_cases hfe : f = e
  · subst f
    by_cases hxe : x = phase e
    · subst x; exact M.closure_subset_closure (other _) pushable
    · apply M.mem_closure_of_mem' _ hf.1
      exact ⟨hf.1, by
        simpa using keep_when_pushed hs hx hxe hf.2⟩
  · exact M.mem_closure_of_mem' (other x ⟨hf, hfe⟩) hf.1

end Wulf
#print axioms Wulf.push_preserves_closure
