import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Basic

/-! Dinh et al., ISIT 2022, arXiv:2205.11015v1, §IV above Prop. 1.
The authors observe that every best scheme they found on the subfield list ties
or improves the corresponding ISA-L bandwidth. They write:
“Showing that this is true in general for Reed-Solomon codes over F₂₅₆
(or finding a counterexample) is an interesting open problem.”
Definition 2 minimizes per component. Tables II–IV report feasible maxima.
Here the universal proposition compares the maxima of the component minima.
-/

namespace DinhRepair

abbrev Byte := BitVec 8
abbrev Row (k : Nat) := Fin k → Byte

/-- Left shift reduced modulo X⁸+X⁴+X³+X²+1. -/
def xtime (a : Byte) : Byte := (a <<< 1) ^^^ (if a.getLsbD 7 then 29 else 0)

def mulAux : Nat → Byte → Byte → Byte
  | 0, _, _ => 0
  | n+1, x, y => (if y.getLsbD 0 then x else 0) ^^^ mulAux n (xtime x) (y >>> 1)

def mul (x y : Byte) : Byte := mulAux 8 x y

def pow (x : Byte) : Nat → Byte
  | 0 => 1
  | n+1 => mul x (pow x n)

/-- The first n byte encodings, beginning with 0. -/
def isal (n : Nat) : List Byte := (List.range n).map (BitVec.ofNat 8)

/-- 0 followed by successive powers of z^17, a root of X⁴+X+1. -/
def subfield (n : Nat) : List Byte :=
  ([0, 1, 152, 78, 10, 153, 214, 68, 147, 79, 146, 215, 220, 221, 69, 11] : List Byte).take n

/-- Coefficients of the linear functional Tr(u f(x)) on the k message symbols. -/
def row (k : Nat) (x u : Byte) : Row k := fun i =>
  match i.val with
  | 0 => u
  | 1 => mul x u
  | j+2 => mul (pow x (j+2)) u

def rowAdd {k : Nat} (v w : Row k) : Row k := fun i => v i ^^^ w i

/-- All binary linear combinations of the listed transmissions. -/
inductive Span {α : Type} (zero : α) (add : α → α → α) : List α → α → Prop
  | nil : Span zero add [] zero
  | skip {xs x v} : Span zero add xs v → Span zero add (x :: xs) v
  | take {xs x v} : Span zero add xs v → Span zero add (x :: xs) (add x v)

/-- A plan lists one trace weight and its helper per transmitted bit.
All target traces must be obtained by binary linear combinations. -/
def Valid (A : List Byte) (k : Nat) (a : Byte) (p : List (Byte × Byte)) : Prop :=
  (∀ xu ∈ p, xu.1 ∈ A ∧ xu.1 ≠ a) ∧
  ∀ c : Byte, Span (fun _ => 0) rowAdd (p.map (fun xu => row k xu.1 xu.2)) (row k a c)

/-- A minimum over feasible plans. The fallback is unused for admissible RS
parameters, where any k surviving symbols permit interpolation. -/
noncomputable def cost (A : List Byte) (k : Nat) (a : Byte) : Nat := by
  classical
  exact if h : ∃ b, ∃ p, Valid A k a p ∧ p.length = b then Nat.find h else 8 * A.length

noncomputable def B (A : List Byte) (k : Nat) : Nat := A.toFinset.sup (cost A k)

/-- Worst-erasure interpretation of the unnamed question above Proposition 1. -/
def Conjecture : Prop :=
  ∀ n k : Nat, 1 ≤ k → k < n → n ≤ 16 → B (subfield n) k ≤ B (isal n) k

end DinhRepair
