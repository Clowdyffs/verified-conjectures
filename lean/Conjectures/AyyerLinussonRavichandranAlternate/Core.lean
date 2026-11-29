import Conjectures.AyyerLinussonRavichandranAlternate.Word
import Std.Data.TreeMap

namespace ArborealBunkbed.Core
open Construction

structure Step where
  u : Nat
  v : Nat
  absent : Nat
  present : Nat
deriving Repr

def coreEdges (same : Bool) (spokeNum spokeDen : Nat) : List Step := Id.run do
  let mut es := []
  let port (i s : Nat) := if i = 20 ∧ s = (if same then 0 else 1) then 0 else 2*i+s
  for i in List.range 21 do
    if 0 < i then
      for s in [0,1] do
        es := ⟨port (i-1) s, port i s, 64, 1⟩ :: es
    for s in [0,1] do
      es := ⟨port i s, 42+(word.toList[i]!).val, spokeDen, spokeNum⟩ :: es
  return es.reverse

structure Layout where
  newSlots : Nat
  u : Nat
  v : Nat
  keep : List Nat
  absent : Nat
  present : Nat
deriving Repr

def layouts : List Step → List Nat → List Layout
  | [], _ => []
  | e::es, old => Id.run do
    let all := old ++ ([e.u,e.v].eraseDups.filter (!old.contains ·))
    let live := all.filter fun v ↦ es.any fun f ↦ f.u == v || f.v == v
    let keep := live.map all.idxOf
    return ⟨all.length-old.length, all.idxOf e.u, all.idxOf e.v,
            keep, e.absent, e.present⟩ :: layouts es live

abbrev States := Std.TreeMap (List Nat) Nat

def project (keep labels : List Nat) : List Nat :=
  let p := keep.map fun i ↦ labels[i]!
  p.map p.idxOf

def step (layout : Layout) (st : States) : States := Id.run do
  let mut out : States := ∅
  for (state, w) in st do
    let l := state ++ (List.range layout.newSlots).map (state.length + ·)
    let a := l[layout.u]!
    let b := l[layout.v]!
    let k := project layout.keep l
    out := out.insert k (out.getD k 0 + w * layout.absent)
    if a != b then
      let j := project layout.keep (l.map fun z ↦ if z = b then a else z)
      out := out.insert j (out.getD j 0 + w * layout.present)
  return out

def mass (same : Bool) (spokeNum spokeDen : Nat) : Nat :=
  let sched := layouts (coreEdges same spokeNum spokeDen) []
  let res := sched.foldl (fun st op ↦ step op st) ((∅ : States).insert [] 1)
  res.getD [] 0

end ArborealBunkbed.Core
