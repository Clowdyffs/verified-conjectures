module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Reflection

/-- Nested ascending coefficient lists. No truncation of any power is used. -/
@[reducible] def Coeff : Nat → Type
  | 0 => Int
  | n+1 => List (Coeff n)

def liftInt : (n : Nat) → Int → Coeff n
  | 0, k => k
  | n+1, k => [liftInt n k]

def zipAdd {α : Type} (plus : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a::p, b::q => plus a b :: zipAdd plus p q

def add : (n : Nat) → Coeff n → Coeff n → Coeff n
  | 0 => Int.add
  | n+1 => zipAdd (add n)

def conv {α : Type} (zero : α) (plus times : α → α → α) (q : List α) : List α → List α
  | [] => []
  | a::p => zipAdd plus (q.map (times a)) (zero :: conv zero plus times q p)

def mul : (n : Nat) → Coeff n → Coeff n → Coeff n
  | 0 => Int.mul
  | n+1 => fun p q => conv (liftInt n 0) (add n) (mul n) q p

def horner {α : Type} (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a::p => f a + x*horner f x p

def eval (xs : Nat → ℝ) : (n : Nat) → Coeff n → ℝ
  | 0 => fun k => Int.cast (R := ℝ) (show Int from k)
  | n+1 => horner (eval xs n) (xs n)

theorem eval_liftInt (xs : Nat → ℝ) (n : Nat) (k : Int) :
    eval xs n (liftInt n k) = (k:ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eval, liftInt, horner, ih]

theorem horner_add {α : Type} (f : α → ℝ) (x : ℝ) (plus : α → α → α)
    (h : ∀ a b, f (plus a b) = f a + f b) (p q : List α) :
    horner f x (zipAdd plus p q) = horner f x p + horner f x q := by
  induction p generalizing q with
  | nil => simp [zipAdd,horner]
  | cons a p ih => cases q with
    | nil => simp [zipAdd,horner]
    | cons b q => simp only [zipAdd,horner,h,ih]; ring

theorem eval_add (xs : Nat → ℝ) (n : Nat) (p q : Coeff n) :
    eval xs n (add n p q) = eval xs n p + eval xs n q := by
  induction n with
  | zero => exact Int.cast_add (R := ℝ) _ _
  | succ n ih => exact horner_add _ _ _ ih _ _

theorem horner_scale {α : Type} (f : α → ℝ) (x : ℝ) (times : α → α → α)
    (h : ∀ a b, f (times a b) = f a * f b) (a : α) (q : List α) :
    horner f x (q.map (times a)) = f a * horner f x q := by
  induction q with
  | nil => simp [horner]
  | cons b q ih => simp only [List.map_cons, horner,h,ih]; ring

theorem horner_conv {α : Type} (f : α → ℝ) (x : ℝ) (z : α) (plus times : α → α → α)
    (hz : f z = 0) (hp : ∀ a b, f (plus a b) = f a + f b)
    (ht : ∀ a b, f (times a b) = f a * f b) (p q : List α) :
    horner f x (conv z plus times q p) = horner f x p * horner f x q := by
  induction p with
  | nil => simp [conv,horner]
  | cons a p ih => simp only [conv, horner_add f x plus hp, horner_scale f x times ht,
                              horner,hz,ih]; ring

theorem eval_mul (xs : Nat → ℝ) (n : Nat) (p q : Coeff n) :
    eval xs n (mul n p q) = eval xs n p * eval xs n q := by
  induction n with
  | zero => exact Int.cast_mul (α := ℝ) _ _
  | succ n ih =>
    apply horner_conv _ _ _ _ _ _ (eval_add xs n) ih
    simpa using eval_liftInt xs n 0


def isZero : (n : Nat) → Coeff n → Bool
  | 0 => fun k => (show Int from k) == (0:Int)
  | _+1 => List.isEmpty

def trim {α : Type} (z : α → Bool) : List α → List α
  | [] => []
  | a::p =>
    let tail := trim z p
    if tail.isEmpty && z a then [] else a::tail

def norm : (n : Nat) → Coeff n → Coeff n
  | 0 => id
  | n+1 => fun p => trim (isZero n) (p.map (norm n))

theorem eval_zero_of (xs : Nat → ℝ) (n : Nat) (p : Coeff n) (h : isZero n p = true) :
    eval xs n p = 0 := by
  cases n with
  | zero =>
    change ((show Int from p) == 0) = true at h
    have he : (show Int from p) = 0 := eq_of_beq h
    change ((show Int from p) : ℝ) = 0
    rw [he,Int.cast_zero]
  | succ n =>
    change (p : List (Coeff n)).isEmpty = true at h
    cases p <;> simp_all [eval,horner]

theorem horner_trim {α : Type} (f : α → ℝ) (x : ℝ) (z : α → Bool)
    (h : ∀ a, z a = true → f a = 0) (p : List α) :
    horner f x (trim z p) = horner f x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim]
    split
    · rename_i hh
      have hf : (trim z p).isEmpty = true ∧ z a = true := by simpa using hh
      have ht : trim z p = [] := List.isEmpty_iff.mp hf.1
      rw [ht] at ih
      simp [horner, h a hf.2, ← ih]
    · simp [horner, ih]

theorem eval_norm (xs : Nat → ℝ) (n : Nat) (p : Coeff n) :
    eval xs n (norm n p) = eval xs n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold norm eval
    rw [horner_trim _ _ _ (eval_zero_of xs n)]
    induction p with
    | nil => rfl
    | cons a p hp => simp [horner,ih,hp]

def sub (n : Nat) (p q : Coeff n) := add n p (mul n (liftInt n (-1)) q)
theorem eval_sub (xs : Nat → ℝ) (n : Nat) (p q : Coeff n) :
    eval xs n (sub n p q) = eval xs n p - eval xs n q := by
  simp [sub, eval_add, eval_mul, eval_liftInt, sub_eq_add_neg]

def coeffSub (p q : Coeff 4) := norm 4 (sub 4 p q)
def coeffAdd (p q : Coeff 4) := norm 4 (add 4 p q)
def coeffMul (p q : Coeff 4) := norm 4 (mul 4 p q)

end LamiGiovannetti.Reflection
