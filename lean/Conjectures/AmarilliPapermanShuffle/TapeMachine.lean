import Std

namespace PairShuffle

def allowed (x y : Bool) : Bool := !x || y

namespace Tape

abbrev Token := Option Bool

/-- A read-only input tape with two ends and one semi-infinite work tape.
The latter has a permanent left-end flag and one writable mark. Positions
occur only in the tape semantics. The control reads symbols at its heads. -/
inductive State where
  | count (odd : Bool)
  | backInput
  | backWork (good : Bool)
  | check (pending : Option Bool) (good : Bool)
  | done (answer : Bool)
  deriving DecidableEq, Repr

structure Config where
  q : State
  left : List Token
  right : List Token
  head : Nat
  marked : Nat → Bool

/-- Every branch reads the current symbols or end flags, writes at most one
mark under the head, and moves each head at most one cell. A terminal end
flag denotes the blank just after the last input token. -/
def tick : Config → Config
  | ⟨.count odd,l,[],h,m⟩ =>
      ⟨if odd then .done false else .backInput,l,[],h,fun i => m i || (i == h)⟩
  | ⟨.count odd,l,t::r,h,m⟩ =>
    ⟨.count (if t.isSome then !odd else odd),t::l,r,
       if t.isSome && odd then h+1 else h,m⟩
  | ⟨.backInput,t::l,r,h,m⟩ => ⟨.backInput,l,t::r,h,m⟩
  | ⟨.backInput,[],r,h,m⟩ => ⟨.backWork true,[],r,h,m⟩
  | ⟨.backWork g,l,r,h+1,m⟩ => ⟨.backWork g,l,r,h,m⟩
  | ⟨.backWork g,l,r,0,m⟩ => ⟨.check none g,l,r,0,m⟩
  | ⟨.check _ g,l,[],h,m⟩ => ⟨.done g,l,[],h,m⟩
  | ⟨.check _ g,l,none::r,h,m⟩ => ⟨.backWork g,none::l,r,h,m⟩
  | ⟨.check p g,l,some y::r,h,m⟩ =>
    if p.any (fun x => allowed x y) then ⟨.check none g,some y::l,r,h,m⟩
    else ⟨.check (some y) (g && !(m h)),some y::l,r,h+1,m⟩
  | s@⟨.done _,_,_,_,_⟩ => s

def run : Nat → Config → Config
  | 0,s => s
  | n+1,s => run n (tick s)

end Tape
end PairShuffle
