module
public import Conjectures.LamiGiovannetti.HighDegree5
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n378 (xs : Nat → ℝ) : ℝ := n372 xs * n377 xs
theorem e378 (xs : Nat → ℝ) : eval xs 4 p259 = n378 xs := by
  have h : p259 = coeffMul p253 p258 := by rfl
  calc
    _ = eval xs 4 (coeffMul p253 p258) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e372, ← e377, n378]
def n379 (xs : Nat → ℝ) : ℝ := n369 xs - n378 xs
theorem e379 (xs : Nat → ℝ) : eval xs 4 p260 = n379 xs := by
  have h : p260 = coeffSub p250 p259 := by rfl
  calc
    _ = eval xs 4 (coeffSub p250 p259) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e369, ← e378, n379]
def n380 (xs : Nat → ℝ) : ℝ := (4:ℝ)
theorem e380 (xs : Nat → ℝ) : eval xs 4 p261 = n380 xs := by
  simp [p261,powerTerm,eval,horner] <;> simp [n380]
def n381 (xs : Nat → ℝ) : ℝ := n380 xs * n379 xs
theorem e381 (xs : Nat → ℝ) : eval xs 4 p262 = n381 xs := by
  have h : p262 = coeffMul p261 p260 := by rfl
  calc
    _ = eval xs 4 (coeffMul p261 p260) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e380, ← e379, n381]
def n382 (xs : Nat → ℝ) : ℝ := n346 xs - n381 xs
theorem e382 (xs : Nat → ℝ) : eval xs 4 p263 = n382 xs := by
  have h : p263 = coeffSub p227 p262 := by rfl
  calc
    _ = eval xs 4 (coeffSub p227 p262) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e346, ← e381, n382]
end LamiGiovannetti.Expansion
