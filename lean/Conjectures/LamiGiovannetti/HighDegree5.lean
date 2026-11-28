module
public import Conjectures.LamiGiovannetti.HighDegree4
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n370 (xs : Nat → ℝ) : ℝ := (-1:ℝ)
theorem e370 (xs : Nat → ℝ) : eval xs 4 p251 = n370 xs := by
  simp [p251,powerTerm,eval,horner] <;> simp [n370]
def n371 (xs : Nat → ℝ) : ℝ := n16 xs * n370 xs
theorem e371 (xs : Nat → ℝ) : eval xs 4 p252 = n371 xs := by
  have h : p252 = coeffMul p16 p251 := by rfl
  calc
    _ = eval xs 4 (coeffMul p16 p251) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e16, ← e370, n371]
def n372 (xs : Nat → ℝ) : ℝ := n371 xs * n224 xs
theorem e372 (xs : Nat → ℝ) : eval xs 4 p253 = n372 xs := by
  have h : p253 = coeffMul p252 p143 := by rfl
  calc
    _ = eval xs 4 (coeffMul p252 p143) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e371, ← e224, n372]
def n373 (xs : Nat → ℝ) : ℝ := n229 xs * n281 xs
theorem e373 (xs : Nat → ℝ) : eval xs 4 p254 = n373 xs := by
  have h : p254 = coeffMul p144 p162 := by rfl
  calc
    _ = eval xs 4 (coeffMul p144 p162) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e229, ← e281, n373]
def n374 (xs : Nat → ℝ) : ℝ := n234 xs * n284 xs
theorem e374 (xs : Nat → ℝ) : eval xs 4 p255 = n374 xs := by
  have h : p255 = coeffMul p145 p165 := by rfl
  calc
    _ = eval xs 4 (coeffMul p145 p165) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e234, ← e284, n374]
def n375 (xs : Nat → ℝ) : ℝ := n373 xs + n374 xs
theorem e375 (xs : Nat → ℝ) : eval xs 4 p256 = n375 xs := by
  have h : p256 = coeffAdd p254 p255 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p254 p255) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e373, ← e374, n375]
def n376 (xs : Nat → ℝ) : ℝ := n239 xs * n287 xs
theorem e376 (xs : Nat → ℝ) : eval xs 4 p257 = n376 xs := by
  have h : p257 = coeffMul p146 p168 := by rfl
  calc
    _ = eval xs 4 (coeffMul p146 p168) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e239, ← e287, n376]
def n377 (xs : Nat → ℝ) : ℝ := n375 xs + n376 xs
theorem e377 (xs : Nat → ℝ) : eval xs 4 p258 = n377 xs := by
  have h : p258 = coeffAdd p256 p257 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p256 p257) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e375, ← e376, n377]
end LamiGiovannetti.Expansion
