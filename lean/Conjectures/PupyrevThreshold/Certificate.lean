import Conjectures.PupyrevThreshold.Statement

namespace PupyrevThreshold

def graph : Edges 8 :=
  [(0,3),(0,5),(0,7),(1,2),(1,4),(1,7),(2,5),(2,6),(3,4),(3,6),(4,6),(4,7),(5,6),(5,7)]

def colors (packed : Nat) (v : Fin 8) : Fin 512 :=
  Fin.ofNat 512 (packed >>> (9*v.val))

def Covers (lo hi : Nat) : Prop :=
  ∀ m, lo ≤ m → m < hi → ∃ c : Fin 8 → Fin 512, pattern 32 c graph = m

def checkRows : Nat → List Nat → Bool
  | _, [] => true
  | lo, x::xs => (pattern 32 (colors x) graph == lo) && checkRows (lo+1) xs

theorem sound (rows : List Nat) (lo hi : Nat) (size : lo + rows.length = hi)
    (good : checkRows lo rows = true) : Covers lo hi := by
  subst hi
  induction rows generalizing lo with
  | nil => intro m h h'; simp at h'; omega
  | cons x xs ih =>
    obtain ⟨first, remaining⟩ := Bool.and_eq_true_iff.mp good
    intro m hlo hhi
    by_cases h : m = lo
    · exact ⟨colors x, (eq_of_beq first).trans h.symm⟩
    · apply ih (lo+1) remaining m (by omega)
      simp at hhi
      omega

theorem join {lo mid hi : Nat} (a : Covers lo mid) (b : Covers mid hi) : Covers lo hi := by
  intro m l h
  by_cases hm : m < mid
  · exact a m l hm
  · exact b m (by omega) h

end PupyrevThreshold
