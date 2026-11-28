import Conjectures.AmarilliPapermanShuffle.TapeMachine

namespace PairShuffle
variable {α : Type}

/-- A word of pairs can be read using precisely the given list of chains.
Chains may be reordered between pairs. A block either takes two successive
tokens from one chain or one head from each of two distinct chain slots. -/
inductive Run (P : α → α → Bool) : List (List α) → Prop
 | empty {ls} : (∀ w ∈ ls, w = []) → Run P ls
 | same {x y xs ls} : P x y = true → Run P (xs :: ls) → Run P ((x::y::xs)::ls)
 | distinct {x y xs ys ls} : (P x y = true ∨ P y x = true) → Run P (xs::ys::ls) →
     Run P ((x::xs)::(y::ys)::ls)
 | rearrange {ls ms} : ls.Perm ms → Run P ls → Run P ms

def total : List (List α) → Nat
 | [] => 0
 | w::ls => w.length + total ls

/-- Counters in a single sweep over letters and end-of-chain delimiters. -/
structure Registers (α : Type) where
  n : Nat
  peak : Nat
  need : Nat
  pending : Option α
deriving Repr

def tokens (ls : List (List α)) : List (Option α) :=
  ls.flatMap (fun w => w.map some ++ [none])

def init : Registers α := ⟨0,0,0,none⟩

def output (s : Registers α) : Bool := s.n % 2 == 0 && decide (s.peak ≤ s.n / 2)


/-- Every transition uses one of three fixed actions. The transition table
has nine entries, for three input tokens and three pending states. Its
argument types exclude access to the input tail and the numeric counters. -/
inductive Action where
  | closeChain
  | newPending (value : Bool)
  | usePair

def enact (s : Registers Bool) : Action → Registers Bool
  | .closeChain => ⟨s.n, max s.peak s.need, 0, none⟩
  | .newPending y => ⟨s.n+1, s.peak, s.need+1, some y⟩
  | .usePair => ⟨s.n+1, s.peak, s.need, none⟩

abbrev Table := Option Bool → Option Bool → Action

def execute (table : Table) (input : List (Option Bool)) : Registers Bool :=
  input.foldl (fun state token => enact state (table state.pending token)) init

/-- Amarilli and Paperman's companion page, “Ad-hoc cases” (2026-07-23):
“The CSh-problem for (aa+bb+ab)* is in PTIME.”

The formal target supplies a stronger certificate: a finite table deciding
the language in one sweep, with all three counters bounded by the number of
tokens consumed. The table entries select from the fixed actions above.
One sweep takes one transition per encoded token. -/
def CounterCertificate : Prop :=
  ∃ table : Table,
   (∀ ls : List (List Bool), output (execute table (tokens ls)) = true ↔ Run allowed ls) ∧
   (∀ ts, let s := execute table ts
          s.n ≤ ts.length ∧ s.peak ≤ ts.length ∧ s.need ≤ ts.length) ∧
   (∀ ls : List (List Bool), (tokens ls).length = total ls + ls.length)

/-- On the explicit tuple encoding, one fixed deterministic two-tape machine
halts with the correct answer in at most 6m+6 unit transitions. This gives the
polynomial running time asked for in the companion conjecture. -/
def Conjecture : Prop :=
  CounterCertificate ∧ ∀ ls : List (List Bool),
    let ts := tokens ls
    ∃ k ≤ 6*ts.length+6, ∃ answer,
      (Tape.run k ⟨.count false,[],ts,0,fun _ => false⟩).q = .done answer ∧
      (answer = true ↔ Run allowed ls)

end PairShuffle
