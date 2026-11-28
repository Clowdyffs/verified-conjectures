import Std
namespace KorenblitLevit

inductive Expr where
  | var (i : Nat)
  | gate (isOr : Bool) (left right : Expr)
  deriving Repr, DecidableEq

namespace Expr

def vars : Expr → List Nat
  | var i => [i]
  | gate _ l r => l.vars ++ r.vars

def plus : Expr → Nat
  | var _ => 0
  | gate o l r => l.plus + r.plus + o.toNat

def op (o a b : Bool) := if o then a || b else a && b

def eval (v : Nat → Bool) : Expr → Bool
  | var i => v i
  | gate o l r => op o (eval v l) (eval v r)

def Eqv (F G : Expr) := ∀ v, F.eval v = G.eval v


/-- Paths in the two-terminal expression. A parallel composition chooses a path
in one operand, and a series composition concatenates one path from each. -/
inductive Path : Expr → List Nat → Prop where
  | edge (i : Nat) : Path (.var i) [i]
  | parallelLeft {l r w} : Path l w → Path (.gate true l r) w
  | parallelRight {l r w} : Path r w → Path (.gate true l r) w
  | series {l r a b} : Path l a → Path r b → Path (.gate false l r) (a ++ b)

/-- October 2014 IWOCA problem sheet, p. 2, graph conjecture. The distinct
labels of an LRSP are the leaves of its series/parallel construction tree.
The source conjectures that “the LRSP has a minimum number of plus operators”.
Equal path languages even permit an alternative expression with duplicate
derivations of a path. -/
def GraphConjecture : Prop := ∀ F H : Expr,
  F.vars.Nodup → (∀ w, Path F w ↔ Path H w) → F.plus ≤ H.plus

/-- The second problem on p. 2 under the positive AND/OR formula convention
of the displayed examples. Both gates have fan-in two. -/
def BooleanConjecture : Prop := ∀ F H : Expr,
  F.vars.Nodup → Eqv F H → F.plus ≤ H.plus

end Expr
end KorenblitLevit
