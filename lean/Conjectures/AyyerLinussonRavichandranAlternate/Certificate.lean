import Conjectures.AyyerLinussonRavichandranAlternate.Core

namespace ArborealBunkbed.Certificate

/-- The compact key records the first index of each block in four bits per port.
The layout records the old arity, including when its final label is zero. -/
structure Op extends Core.Layout where
  old : Nat
deriving Repr

def withArity : List Core.Layout → Nat → List Op
  | [], _ => []
  | x::xs, n => ⟨x,n⟩ :: withArity xs x.keep.length

def unpack (key width : Nat) : List Nat :=
  (List.range width).map fun i ↦ (key >>> (4*i)) % 16

def pack (p : List Nat) : Nat := p.foldr (fun x y ↦ x + (y <<< 4)) 0

def children (op : Op) (key : Nat) : Nat × Option Nat :=
  let p := unpack key op.old ++ (List.range op.newSlots).map (op.old + ·)
  let a := p[op.u]!
  let b := p[op.v]!
  let skip := pack (Core.project op.keep p)
  let take := if a = b then none else
    some (pack (Core.project op.keep (p.map fun z ↦ if z = b then a else z)))
  (skip,take)

def count : List Op → Nat → Nat
  | [], _ => 1
  | op::ops, key =>
    let (skip,take) := children op key
    op.absent * count ops skip +
      match take with
      | none => 0
      | some t => op.present * count ops t

structure Entry where
  key : Nat
  value : Nat
  skip : Nat
  take : Nat
deriving Repr

abbrev Row := Nat → Entry

def valid (op : Op) (row after : Row) (size i : Nat) : Bool :=
  let e := row i
  let (s,t) := children op e.key
  e.skip < size && (after e.skip).key == s &&
    match t with
    | none => e.value == op.absent * (after e.skip).value
    | some x => e.take < size && (after e.take).key == x &&
        e.value == op.absent*(after e.skip).value + op.present*(after e.take).value

theorem sound_step (op : Op) (ops : List Op) (row after : Row) (n m : Nat)
    (hv : ∀ i < n, valid op row after m i = true)
    (hnext : ∀ i < m, count ops (after i).key = (after i).value) :
    ∀ i < n, count (op::ops) (row i).key = (row i).value := by
  intro i hi
  have h := hv i hi
  generalize hst : children op (row i).key = st
  obtain ⟨s,t⟩ := st
  unfold valid at h
  simp only [hst] at h
  cases t with
  | none =>
    simp at h
    rw [count, hst]
    simp [← h.1.2, hnext _ h.1.1, h.2]
  | some x =>
    simp at h
    rw [count, hst]
    simp [← h.1.2, ← h.2.1.2, hnext _ h.1.1, hnext _ h.2.1.1, h.2.2]

def checks (f : Nat → Bool) (start size : Nat) : Bool :=
  (List.range size).all fun i ↦ f (start+i)

theorem checks_sound {f : Nat → Bool} {a n : Nat} (h : checks f a n = true) :
    ∀ i, a ≤ i → i < a+n → f i = true := by
  intro i ha hi
  have := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le ha] using this

theorem combine {f : Nat → Bool} {a b c : Nat}
    (l : ∀ i, a ≤ i → i < b → f i = true)
    (r : ∀ i, b ≤ i → i < c → f i = true) :
    ∀ i, a ≤ i → i < c → f i = true := by
  intro i ha hc
  by_cases h : i < b
  · exact l i ha h
  · exact r i (by omega) hc

end ArborealBunkbed.Certificate
