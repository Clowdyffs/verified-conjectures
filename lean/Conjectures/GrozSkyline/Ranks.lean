import Std

namespace SkylineAudit.Alphabet

/-- Exactly the order laws for strict comparisons of possibly tied coordinate
values. Two indexed observations may denote equal values in their column. -/
structure Ordered {ι : Type} (lt : ι → ι → Bool) : Prop where
  irrefl : ∀ x, lt x x = false
  trans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true
  cotrans : ∀ x y z, lt x z = true → lt x y = true ∨ lt y z = true

/-- A mathematical representation witness. The algorithm never computes it. -/
def rank (lt : ι → ι → Bool) (points : List ι) (x : ι) :=
  (points.filter (fun z => lt z x)).length

private theorem filter_twice {p q : ι → Bool} (xs : List ι)
    (implies : ∀ z, p z = true → q z = true) :
    (xs.filter q).filter p = xs.filter p := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  cases h : p x with
  | false => simp
  | true => simp [implies x h]

theorem rank_lt_iff (lt : ι → ι → Bool) (order : Ordered lt)
    (xs : List ι) (x y : ι) (resident : x ∈ xs) :
    rank lt xs x < rank lt xs y ↔ lt x y = true := by
  constructor
  · intro hr
    apply Classical.byContradiction
    intro bad
    have subset (z) (hz : lt z y = true) : lt z x = true :=
      (order.cotrans z x y hz).resolve_right bad
    have filt := filter_twice xs subset
    have bound := List.length_filter_le (fun z => lt z y) (xs.filter (fun z => lt z x))
    rw [filt] at bound
    exact (Nat.not_lt_of_ge bound) hr
  · intro xy
    have subset (z) (hz : lt z x = true) := order.trans z x y hz xy
    have filt := filter_twice xs subset
    have hx : x ∈ xs.filter (fun z => lt z y) := List.mem_filter.mpr ⟨resident,xy⟩
    have less : ((xs.filter (fun z => lt z y)).filter (fun z => lt z x)).length <
        (xs.filter (fun z => lt z y)).length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨x,hx,by simp [order.irrefl]⟩
    rwa [filt] at less

/-- IDs outside the finite input are totalized by wrapping to an input ID.
For valid user queries, this is the identity on the input index. -/
def index (n : Nat) (pos : 0 < n) (i : Nat) : Fin n := ⟨i % n,Nat.mod_lt _ pos⟩

@[simp] theorem index_valid (pos : 0 < n) (i : Fin n) : index n pos i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

def raw (pos : 0 < n) (lt : Nat → Fin n → Fin n → Bool) (a i j : Nat) : Bool :=
  lt a (index n pos i) (index n pos j)

/-- Every finite input over arbitrary ordered coordinate alphabets has a natural
rank witness for its raw comparator. Only this existential proof uses the ranks. -/
theorem represent (pos : 0 < n) (lt : Nat → Fin n → Fin n → Bool)
    (ordered : ∀ a, Ordered (lt a)) :
    ∃ v : Nat → Nat → Nat, ∀ a i j, raw pos lt a i j = decide (v i a < v j a) := by
  let ids := List.finRange n
  refine ⟨fun i a => rank (lt a) ids (index n pos i),?_⟩
  intro a i j
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (rank_lt_iff (lt a) (ordered a) ids _ _ (by simp [ids])).symm

#print axioms represent
end SkylineAudit.Alphabet
