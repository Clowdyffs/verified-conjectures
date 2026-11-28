module
public import Conjectures.LamiGiovannetti.HighDegree1
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n346 (xs : Nat → ℝ) : ℝ := n345 xs ^ 2
theorem e346 (xs : Nat → ℝ) : eval xs 4 p227 = n346 xs := by
  have h : p227 = coeffMul p226 p226 := by rfl
  calc
    _ = eval xs 4 (coeffMul p226 p226) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e345, ← e345, n346, sq]
def n347 (xs : Nat → ℝ) : ℝ := n281 xs * n281 xs
theorem e347 (xs : Nat → ℝ) : eval xs 4 p228 = n347 xs := by
  have h : p228 = coeffMul p162 p162 := by rfl
  calc
    _ = eval xs 4 (coeffMul p162 p162) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e281, ← e281, n347]
def n348 (xs : Nat → ℝ) : ℝ := n284 xs * n284 xs
theorem e348 (xs : Nat → ℝ) : eval xs 4 p229 = n348 xs := by
  have h : p229 = coeffMul p165 p165 := by rfl
  calc
    _ = eval xs 4 (coeffMul p165 p165) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e284, ← e284, n348]
def n349 (xs : Nat → ℝ) : ℝ := n347 xs + n348 xs
theorem e349 (xs : Nat → ℝ) : eval xs 4 p230 = n349 xs := by
  have h : p230 = coeffAdd p228 p229 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p228 p229) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e347, ← e348, n349]
def n350 (xs : Nat → ℝ) : ℝ := n287 xs * n287 xs
theorem e350 (xs : Nat → ℝ) : eval xs 4 p231 = n350 xs := by
  have h : p231 = coeffMul p168 p168 := by rfl
  calc
    _ = eval xs 4 (coeffMul p168 p168) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e287, ← e287, n350]
def n351 (xs : Nat → ℝ) : ℝ := n349 xs + n350 xs
theorem e351 (xs : Nat → ℝ) : eval xs 4 p232 = n351 xs := by
  have h : p232 = coeffAdd p230 p231 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p230 p231) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e349, ← e350, n351]
def n352 (xs : Nat → ℝ) : ℝ := n290 xs * n290 xs
theorem e352 (xs : Nat → ℝ) : eval xs 4 p233 = n352 xs := by
  have h : p233 = coeffMul p171 p171 := by rfl
  calc
    _ = eval xs 4 (coeffMul p171 p171) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e290, ← e290, n352]
def n353 (xs : Nat → ℝ) : ℝ := n293 xs * n293 xs
theorem e353 (xs : Nat → ℝ) : eval xs 4 p234 = n353 xs := by
  have h : p234 = coeffMul p174 p174 := by rfl
  calc
    _ = eval xs 4 (coeffMul p174 p174) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e293, ← e293, n353]
end LamiGiovannetti.Expansion
