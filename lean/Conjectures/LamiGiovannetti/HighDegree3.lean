module
public import Conjectures.LamiGiovannetti.HighDegree2
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n354 (xs : Nat → ℝ) : ℝ := n352 xs + n353 xs
theorem e354 (xs : Nat → ℝ) : eval xs 4 p235 = n354 xs := by
  have h : p235 = coeffAdd p233 p234 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p233 p234) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e352, ← e353, n354]
def n355 (xs : Nat → ℝ) : ℝ := n296 xs * n296 xs
theorem e355 (xs : Nat → ℝ) : eval xs 4 p236 = n355 xs := by
  have h : p236 = coeffMul p177 p177 := by rfl
  calc
    _ = eval xs 4 (coeffMul p177 p177) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e296, ← e296, n355]
def n356 (xs : Nat → ℝ) : ℝ := n354 xs + n355 xs
theorem e356 (xs : Nat → ℝ) : eval xs 4 p237 = n356 xs := by
  have h : p237 = coeffAdd p235 p236 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p235 p236) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e354, ← e355, n356]
def n357 (xs : Nat → ℝ) : ℝ := n351 xs + n356 xs
theorem e357 (xs : Nat → ℝ) : eval xs 4 p238 = n357 xs := by
  have h : p238 = coeffAdd p232 p237 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p232 p237) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e351, ← e356, n357]
def n358 (xs : Nat → ℝ) : ℝ := n299 xs * n299 xs
theorem e358 (xs : Nat → ℝ) : eval xs 4 p239 = n358 xs := by
  have h : p239 = coeffMul p180 p180 := by rfl
  calc
    _ = eval xs 4 (coeffMul p180 p180) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e299, ← e299, n358]
def n359 (xs : Nat → ℝ) : ℝ := n302 xs * n302 xs
theorem e359 (xs : Nat → ℝ) : eval xs 4 p240 = n359 xs := by
  have h : p240 = coeffMul p183 p183 := by rfl
  calc
    _ = eval xs 4 (coeffMul p183 p183) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e302, ← e302, n359]
def n360 (xs : Nat → ℝ) : ℝ := n358 xs + n359 xs
theorem e360 (xs : Nat → ℝ) : eval xs 4 p241 = n360 xs := by
  have h : p241 = coeffAdd p239 p240 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p239 p240) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e358, ← e359, n360]
def n361 (xs : Nat → ℝ) : ℝ := n305 xs * n305 xs
theorem e361 (xs : Nat → ℝ) : eval xs 4 p242 = n361 xs := by
  have h : p242 = coeffMul p186 p186 := by rfl
  calc
    _ = eval xs 4 (coeffMul p186 p186) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e305, ← e305, n361]
end LamiGiovannetti.Expansion
