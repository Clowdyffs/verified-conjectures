module
public import Conjectures.LamiGiovannetti.HighDegree0
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n338 (xs : Nat → ℝ) : ℝ := n332 xs + n337 xs
theorem e338 (xs : Nat → ℝ) : eval xs 4 p219 = n338 xs := by
  have h : p219 = coeffAdd p213 p218 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p213 p218) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e332, ← e337, n338]
def n339 (xs : Nat → ℝ) : ℝ := n254 xs * n254 xs
theorem e339 (xs : Nat → ℝ) : eval xs 4 p220 = n339 xs := by
  have h : p220 = coeffMul p150 p150 := by rfl
  calc
    _ = eval xs 4 (coeffMul p150 p150) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e254, ← e254, n339]
def n340 (xs : Nat → ℝ) : ℝ := n257 xs * n257 xs
theorem e340 (xs : Nat → ℝ) : eval xs 4 p221 = n340 xs := by
  have h : p221 = coeffMul p151 p151 := by rfl
  calc
    _ = eval xs 4 (coeffMul p151 p151) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e257, ← e257, n340]
def n341 (xs : Nat → ℝ) : ℝ := n339 xs + n340 xs
theorem e341 (xs : Nat → ℝ) : eval xs 4 p222 = n341 xs := by
  have h : p222 = coeffAdd p220 p221 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p220 p221) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e339, ← e340, n341]
def n342 (xs : Nat → ℝ) : ℝ := n260 xs * n260 xs
theorem e342 (xs : Nat → ℝ) : eval xs 4 p223 = n342 xs := by
  have h : p223 = coeffMul p152 p152 := by rfl
  calc
    _ = eval xs 4 (coeffMul p152 p152) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e260, ← e260, n342]
def n343 (xs : Nat → ℝ) : ℝ := n341 xs + n342 xs
theorem e343 (xs : Nat → ℝ) : eval xs 4 p224 = n343 xs := by
  have h : p224 = coeffAdd p222 p223 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p222 p223) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e341, ← e342, n343]
def n344 (xs : Nat → ℝ) : ℝ := n338 xs + n343 xs
theorem e344 (xs : Nat → ℝ) : eval xs 4 p225 = n344 xs := by
  have h : p225 = coeffAdd p219 p224 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p219 p224) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e338, ← e343, n344]
def n345 (xs : Nat → ℝ) : ℝ := n327 xs - n344 xs
theorem e345 (xs : Nat → ℝ) : eval xs 4 p226 = n345 xs := by
  have h : p226 = coeffSub p208 p225 := by rfl
  calc
    _ = eval xs 4 (coeffSub p208 p225) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e327, ← e344, n345]
end LamiGiovannetti.Expansion
