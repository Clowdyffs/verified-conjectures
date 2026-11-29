import Conjectures.AyyerLinussonRavichandranAlternate.Certificate

namespace ArborealBunkbed.Alternate
open Certificate

structure Pair where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving Repr, DecidableEq

def group : List Core.Step → List Pair
  | f::g::es => ⟨f.u,f.v,g.u,g.v⟩ :: group es
  | _ => []

structure Op where
  old : Nat
  fresh : Nat
  pair : Pair
  keep : List Nat
deriving Repr, DecidableEq

def plan : List Pair → List Nat → List Op
  | [], _ => []
  | p::ps, old =>
    let all := old ++ ([p.a,p.b,p.c,p.d].eraseDups.filter (!old.contains ·))
    let live := all.filter fun v ↦ ps.any fun e ↦ [e.a,e.b,e.c,e.d].contains v
    ⟨old.length,all.length-old.length,⟨all.idxOf p.a,all.idxOf p.b,all.idxOf p.c,all.idxOf p.d⟩,
      live.map all.idxOf⟩ :: plan ps live

def sched (same : Bool) := plan (group (Core.coreEdges same 1 1)) []

def next (op : Op) (key : Nat) (u v : Nat) : Option Nat :=
  let p := unpack key op.old ++ (List.range op.fresh).map (op.old + ·)
  let a := p[u]!
  let b := p[v]!
  if a = b then none else
    some (pack (Core.project op.keep (p.map fun z ↦ if z = b then a else z)))

def count : List Op → Nat → Nat
  | [], _ => 1
  | op::ops, key =>
    let choice (u v : Nat) := ((next op key u v).map (count ops)).getD 0
    choice op.pair.a op.pair.b + choice op.pair.c op.pair.d

def value (after : Row) (i : Nat) : Nat := if i = 0 then 0 else (after (i-1)).value

def points (after : Row) (size i : Nat) : Option Nat → Bool
  | none => i == 0
  | some k => 0 < i && i ≤ size && (after (i-1)).key == k

def check (op : Op) (row after : Row) (size i : Nat) : Bool :=
  let e := row i
  points after size e.skip (next op e.key op.pair.a op.pair.b) &&
    points after size e.take (next op e.key op.pair.c op.pair.d) &&
    e.value == value after e.skip + value after e.take

theorem points_sound {ops : List Op} {row : Row} {m i : Nat} {p : Option Nat}
    (h : points row m i p = true)
    (hs : ∀ j < m, count ops (row j).key = (row j).value) :
    (p.map (count ops)).getD 0 = value row i := by
  cases p with
  | none =>
    simp [points] at h
    simp [h, value]
  | some k =>
    simp [points] at h
    simp [value, Nat.ne_of_gt h.1.1, ← h.2, hs (i-1) (by omega)]

theorem sound_step (op : Op) (ops : List Op) (row after : Row) (n m : Nat)
    (hv : ∀ i < n, check op row after m i = true)
    (hs : ∀ i < m, count ops (after i).key = (after i).value) :
    ∀ i < n, count (op::ops) (row i).key = (row i).value := by
  intro i hi
  have h := hv i hi
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  simp only [count, points_sound h.1.1 hs, points_sound h.1.2 hs]
  exact h.2.symm

/-- A five-byte key, a five-byte count, and two ten-bit row references suffice
for this certificate. Reference zero denotes an illegal edge. -/
def decode (raw : Nat) : Entry :=
  ⟨raw % 2^40, (raw >>> 40) % 2^40, (raw >>> 80) % 1024, (raw >>> 90) % 1024⟩

end ArborealBunkbed.Alternate
