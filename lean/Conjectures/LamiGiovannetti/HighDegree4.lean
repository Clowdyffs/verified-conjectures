module
public import Conjectures.LamiGiovannetti.HighDegree3
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n362 (xs : Nat → ℝ) : ℝ := n360 xs + n361 xs
theorem e362 (xs : Nat → ℝ) : eval xs 4 p243 = n362 xs := by
  have h : p243 = coeffAdd p241 p242 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p241 p242) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e360, ← e361, n362]
def n363 (xs : Nat → ℝ) : ℝ := n357 xs + n362 xs
theorem e363 (xs : Nat → ℝ) : eval xs 4 p244 = n363 xs := by
  have h : p244 = coeffAdd p238 p243 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p238 p243) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e357, ← e362, n363]
def n364 (xs : Nat → ℝ) : ℝ := n310 xs * n310 xs
theorem e364 (xs : Nat → ℝ) : eval xs 4 p245 = n364 xs := by
  have h : p245 = coeffMul p191 p191 := by rfl
  calc
    _ = eval xs 4 (coeffMul p191 p191) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e310, ← e310, n364]
def n365 (xs : Nat → ℝ) : ℝ := n315 xs * n315 xs
theorem e365 (xs : Nat → ℝ) : eval xs 4 p246 = n365 xs := by
  have h : p246 = coeffMul p196 p196 := by rfl
  calc
    _ = eval xs 4 (coeffMul p196 p196) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e315, ← e315, n365]
def n366 (xs : Nat → ℝ) : ℝ := n364 xs + n365 xs
theorem e366 (xs : Nat → ℝ) : eval xs 4 p247 = n366 xs := by
  have h : p247 = coeffAdd p245 p246 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p245 p246) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e364, ← e365, n366]
def n367 (xs : Nat → ℝ) : ℝ := n320 xs * n320 xs
theorem e367 (xs : Nat → ℝ) : eval xs 4 p248 = n367 xs := by
  have h : p248 = coeffMul p201 p201 := by rfl
  calc
    _ = eval xs 4 (coeffMul p201 p201) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e320, ← e320, n367]
def n368 (xs : Nat → ℝ) : ℝ := n366 xs + n367 xs
theorem e368 (xs : Nat → ℝ) : eval xs 4 p249 = n368 xs := by
  have h : p249 = coeffAdd p247 p248 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p247 p248) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e366, ← e367, n368]
def n369 (xs : Nat → ℝ) : ℝ := n363 xs + n368 xs
theorem e369 (xs : Nat → ℝ) : eval xs 4 p250 = n369 xs := by
  have h : p250 = coeffAdd p244 p249 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p244 p249) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e363, ← e368, n369]
end LamiGiovannetti.Expansion
