module
public import Conjectures.LamiGiovannetti.Steps5
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n330 (xs : Nat → ℝ) : ℝ := n328 xs + n329 xs
theorem e330 (xs : Nat → ℝ) : eval xs 4 p211 = n330 xs := by
  have h : p211 = coeffAdd p209 p210 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p209 p210) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e328, ← e329, n330]
def n331 (xs : Nat → ℝ) : ℝ := n239 xs * n239 xs
theorem e331 (xs : Nat → ℝ) : eval xs 4 p212 = n331 xs := by
  have h : p212 = coeffMul p146 p146 := by rfl
  calc
    _ = eval xs 4 (coeffMul p146 p146) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e239, ← e239, n331]
def n332 (xs : Nat → ℝ) : ℝ := n330 xs + n331 xs
theorem e332 (xs : Nat → ℝ) : eval xs 4 p213 = n332 xs := by
  have h : p213 = coeffAdd p211 p212 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p211 p212) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e330, ← e331, n332]
def n333 (xs : Nat → ℝ) : ℝ := n243 xs * n243 xs
theorem e333 (xs : Nat → ℝ) : eval xs 4 p214 = n333 xs := by
  have h : p214 = coeffMul p147 p147 := by rfl
  calc
    _ = eval xs 4 (coeffMul p147 p147) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e243, ← e243, n333]
def n334 (xs : Nat → ℝ) : ℝ := n247 xs * n247 xs
theorem e334 (xs : Nat → ℝ) : eval xs 4 p215 = n334 xs := by
  have h : p215 = coeffMul p148 p148 := by rfl
  calc
    _ = eval xs 4 (coeffMul p148 p148) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e247, ← e247, n334]
def n335 (xs : Nat → ℝ) : ℝ := n333 xs + n334 xs
theorem e335 (xs : Nat → ℝ) : eval xs 4 p216 = n335 xs := by
  have h : p216 = coeffAdd p214 p215 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p214 p215) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e333, ← e334, n335]
def n336 (xs : Nat → ℝ) : ℝ := n251 xs * n251 xs
theorem e336 (xs : Nat → ℝ) : eval xs 4 p217 = n336 xs := by
  have h : p217 = coeffMul p149 p149 := by rfl
  calc
    _ = eval xs 4 (coeffMul p149 p149) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e251, ← e251, n336]
def n337 (xs : Nat → ℝ) : ℝ := n335 xs + n336 xs
theorem e337 (xs : Nat → ℝ) : eval xs 4 p218 = n337 xs := by
  have h : p218 = coeffAdd p216 p217 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p216 p217) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e335, ← e336, n337]
end LamiGiovannetti.Expansion
