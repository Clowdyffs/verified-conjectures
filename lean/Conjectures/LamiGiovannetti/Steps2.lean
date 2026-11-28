module
public import Conjectures.LamiGiovannetti.Steps1
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n110 (xs : Nat → ℝ) : ℝ := n56 xs * n45 xs
theorem e110 (xs : Nat → ℝ) : eval xs 4 p70 = n110 xs := by
  have h : p70 = coeffMul p49 p45 := by rfl
  calc
    _ = eval xs 4 (coeffMul p49 p45) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e56, ← e45, n110]
def n111 (xs : Nat → ℝ) : ℝ := n69 xs * n47 xs
theorem e111 (xs : Nat → ℝ) : eval xs 4 p47 = n111 xs := by
  have h : p47 = coeffMul p53 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p53 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e69, ← e47, n111]
def n112 (xs : Nat → ℝ) : ℝ := n110 xs + n111 xs
theorem e112 (xs : Nat → ℝ) : eval xs 4 p70 = n112 xs := by
  have h : p70 = coeffAdd p70 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p70 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e110, ← e111, n112]
def n113 (xs : Nat → ℝ) : ℝ := n81 xs * n47 xs
theorem e113 (xs : Nat → ℝ) : eval xs 4 p47 = n113 xs := by
  have h : p47 = coeffMul p56 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p56 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e81, ← e47, n113]
def n114 (xs : Nat → ℝ) : ℝ := n112 xs + n113 xs
theorem e114 (xs : Nat → ℝ) : eval xs 4 p70 = n114 xs := by
  have h : p70 = coeffAdd p70 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p70 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e112, ← e113, n114]
def n115 (xs : Nat → ℝ) : ℝ := n60 xs * n45 xs
theorem e115 (xs : Nat → ℝ) : eval xs 4 p71 = n115 xs := by
  have h : p71 = coeffMul p51 p45 := by rfl
  calc
    _ = eval xs 4 (coeffMul p51 p45) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e60, ← e45, n115]
def n116 (xs : Nat → ℝ) : ℝ := n72 xs * n47 xs
theorem e116 (xs : Nat → ℝ) : eval xs 4 p47 = n116 xs := by
  have h : p47 = coeffMul p54 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p54 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e72, ← e47, n116]
def n117 (xs : Nat → ℝ) : ℝ := n115 xs + n116 xs
theorem e117 (xs : Nat → ℝ) : eval xs 4 p71 = n117 xs := by
  have h : p71 = coeffAdd p71 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p71 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e115, ← e116, n117]
def n118 (xs : Nat → ℝ) : ℝ := n84 xs * n47 xs
theorem e118 (xs : Nat → ℝ) : eval xs 4 p47 = n118 xs := by
  have h : p47 = coeffMul p57 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p57 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e84, ← e47, n118]
def n119 (xs : Nat → ℝ) : ℝ := n117 xs + n118 xs
theorem e119 (xs : Nat → ℝ) : eval xs 4 p71 = n119 xs := by
  have h : p71 = coeffAdd p71 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p71 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e117, ← e118, n119]
def n120 (xs : Nat → ℝ) : ℝ := n51 xs * n47 xs
theorem e120 (xs : Nat → ℝ) : eval xs 4 p47 = n120 xs := by
  have h : p47 = coeffMul p46 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p46 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e51, ← e47, n120]
def n121 (xs : Nat → ℝ) : ℝ := n65 xs * n53 xs
theorem e121 (xs : Nat → ℝ) : eval xs 4 p72 = n121 xs := by
  have h : p72 = coeffMul p52 p48 := by rfl
  calc
    _ = eval xs 4 (coeffMul p52 p48) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e65, ← e53, n121]
def n122 (xs : Nat → ℝ) : ℝ := n120 xs + n121 xs
theorem e122 (xs : Nat → ℝ) : eval xs 4 p72 = n122 xs := by
  have h : p72 = coeffAdd p47 p72 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p72) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e120, ← e121, n122]
def n123 (xs : Nat → ℝ) : ℝ := n122 xs + n108 xs
theorem e123 (xs : Nat → ℝ) : eval xs 4 p72 = n123 xs := by
  have h : p72 = coeffAdd p72 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p72 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e122, ← e108, n123]
def n124 (xs : Nat → ℝ) : ℝ := n56 xs * n47 xs
theorem e124 (xs : Nat → ℝ) : eval xs 4 p47 = n124 xs := by
  have h : p47 = coeffMul p49 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p49 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e56, ← e47, n124]
def n125 (xs : Nat → ℝ) : ℝ := n69 xs * n53 xs
theorem e125 (xs : Nat → ℝ) : eval xs 4 p73 = n125 xs := by
  have h : p73 = coeffMul p53 p48 := by rfl
  calc
    _ = eval xs 4 (coeffMul p53 p48) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e69, ← e53, n125]
def n126 (xs : Nat → ℝ) : ℝ := n124 xs + n125 xs
theorem e126 (xs : Nat → ℝ) : eval xs 4 p73 = n126 xs := by
  have h : p73 = coeffAdd p47 p73 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p73) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e124, ← e125, n126]
def n127 (xs : Nat → ℝ) : ℝ := n126 xs + n113 xs
theorem e127 (xs : Nat → ℝ) : eval xs 4 p73 = n127 xs := by
  have h : p73 = coeffAdd p73 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p73 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e126, ← e113, n127]
def n128 (xs : Nat → ℝ) : ℝ := n60 xs * n47 xs
theorem e128 (xs : Nat → ℝ) : eval xs 4 p47 = n128 xs := by
  have h : p47 = coeffMul p51 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p51 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e60, ← e47, n128]
def n129 (xs : Nat → ℝ) : ℝ := n72 xs * n53 xs
theorem e129 (xs : Nat → ℝ) : eval xs 4 p74 = n129 xs := by
  have h : p74 = coeffMul p54 p48 := by rfl
  calc
    _ = eval xs 4 (coeffMul p54 p48) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e72, ← e53, n129]
def n130 (xs : Nat → ℝ) : ℝ := n128 xs + n129 xs
theorem e130 (xs : Nat → ℝ) : eval xs 4 p74 = n130 xs := by
  have h : p74 = coeffAdd p47 p74 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p74) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e128, ← e129, n130]
def n131 (xs : Nat → ℝ) : ℝ := n130 xs + n118 xs
theorem e131 (xs : Nat → ℝ) : eval xs 4 p74 = n131 xs := by
  have h : p74 = coeffAdd p74 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p74 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e130, ← e118, n131]
def n132 (xs : Nat → ℝ) : ℝ := n120 xs + n106 xs
theorem e132 (xs : Nat → ℝ) : eval xs 4 p47 = n132 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e120, ← e106, n132]
def n133 (xs : Nat → ℝ) : ℝ := n77 xs * n58 xs
theorem e133 (xs : Nat → ℝ) : eval xs 4 p75 = n133 xs := by
  have h : p75 = coeffMul p55 p50 := by rfl
  calc
    _ = eval xs 4 (coeffMul p55 p50) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e77, ← e58, n133]
def n134 (xs : Nat → ℝ) : ℝ := n132 xs + n133 xs
theorem e134 (xs : Nat → ℝ) : eval xs 4 p75 = n134 xs := by
  have h : p75 = coeffAdd p47 p75 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p75) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e132, ← e133, n134]
def n135 (xs : Nat → ℝ) : ℝ := n124 xs + n111 xs
theorem e135 (xs : Nat → ℝ) : eval xs 4 p47 = n135 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e124, ← e111, n135]
def n136 (xs : Nat → ℝ) : ℝ := n81 xs * n58 xs
theorem e136 (xs : Nat → ℝ) : eval xs 4 p76 = n136 xs := by
  have h : p76 = coeffMul p56 p50 := by rfl
  calc
    _ = eval xs 4 (coeffMul p56 p50) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e81, ← e58, n136]
def n137 (xs : Nat → ℝ) : ℝ := n135 xs + n136 xs
theorem e137 (xs : Nat → ℝ) : eval xs 4 p76 = n137 xs := by
  have h : p76 = coeffAdd p47 p76 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p76) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e135, ← e136, n137]
def n138 (xs : Nat → ℝ) : ℝ := n128 xs + n116 xs
theorem e138 (xs : Nat → ℝ) : eval xs 4 p47 = n138 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e128, ← e116, n138]
def n139 (xs : Nat → ℝ) : ℝ := n84 xs * n58 xs
theorem e139 (xs : Nat → ℝ) : eval xs 4 p77 = n139 xs := by
  have h : p77 = coeffMul p57 p50 := by rfl
  calc
    _ = eval xs 4 (coeffMul p57 p50) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e84, ← e58, n139]
def n140 (xs : Nat → ℝ) : ℝ := n138 xs + n139 xs
theorem e140 (xs : Nat → ℝ) : eval xs 4 p77 = n140 xs := by
  have h : p77 = coeffAdd p47 p77 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p77) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e138, ← e139, n140]
def n141 (xs : Nat → ℝ) : ℝ := n45 xs * n91 xs
theorem e141 (xs : Nat → ℝ) : eval xs 4 p78 = n141 xs := by
  have h : p78 = coeffMul p45 p61 := by rfl
  calc
    _ = eval xs 4 (coeffMul p45 p61) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e45, ← e91, n141]
def n142 (xs : Nat → ℝ) : ℝ := n47 xs * n97 xs
theorem e142 (xs : Nat → ℝ) : eval xs 4 p47 = n142 xs := by
  have h : p47 = coeffMul p47 p64 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p64) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e97, n142]
def n143 (xs : Nat → ℝ) : ℝ := n141 xs + n142 xs
theorem e143 (xs : Nat → ℝ) : eval xs 4 p78 = n143 xs := by
  have h : p78 = coeffAdd p78 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p78 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e141, ← e142, n143]
def n144 (xs : Nat → ℝ) : ℝ := n47 xs * n103 xs
theorem e144 (xs : Nat → ℝ) : eval xs 4 p47 = n144 xs := by
  have h : p47 = coeffMul p47 p67 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p67) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e103, n144]
def n145 (xs : Nat → ℝ) : ℝ := n143 xs + n144 xs
theorem e145 (xs : Nat → ℝ) : eval xs 4 p78 = n145 xs := by
  have h : p78 = coeffAdd p78 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p78 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e143, ← e144, n145]
def n146 (xs : Nat → ℝ) : ℝ := n44 xs * n16 xs
theorem e146 (xs : Nat → ℝ) : eval xs 4 p79 = n146 xs := by
  have h : p79 = coeffMul p44 p16 := by rfl
  calc
    _ = eval xs 4 (coeffMul p44 p16) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e44, ← e16, n146]
def n147 (xs : Nat → ℝ) : ℝ := n145 xs + n146 xs
theorem e147 (xs : Nat → ℝ) : eval xs 4 p80 = n147 xs := by
  have h : p80 = coeffAdd p78 p79 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p78 p79) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e145, ← e146, n147]
def n148 (xs : Nat → ℝ) : ℝ := n47 xs * n91 xs
theorem e148 (xs : Nat → ℝ) : eval xs 4 p47 = n148 xs := by
  have h : p47 = coeffMul p47 p61 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p61) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e91, n148]
def n149 (xs : Nat → ℝ) : ℝ := n53 xs * n97 xs
theorem e149 (xs : Nat → ℝ) : eval xs 4 p81 = n149 xs := by
  have h : p81 = coeffMul p48 p64 := by rfl
  calc
    _ = eval xs 4 (coeffMul p48 p64) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e53, ← e97, n149]
def n150 (xs : Nat → ℝ) : ℝ := n148 xs + n149 xs
theorem e150 (xs : Nat → ℝ) : eval xs 4 p81 = n150 xs := by
  have h : p81 = coeffAdd p47 p81 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p81) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e148, ← e149, n150]
def n151 (xs : Nat → ℝ) : ℝ := n150 xs + n144 xs
theorem e151 (xs : Nat → ℝ) : eval xs 4 p81 = n151 xs := by
  have h : p81 = coeffAdd p81 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p81 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e150, ← e144, n151]
def n152 (xs : Nat → ℝ) : ℝ := n44 xs * n47 xs
theorem e152 (xs : Nat → ℝ) : eval xs 4 p47 = n152 xs := by
  have h : p47 = coeffMul p44 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p44 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e44, ← e47, n152]
def n153 (xs : Nat → ℝ) : ℝ := n151 xs + n152 xs
theorem e153 (xs : Nat → ℝ) : eval xs 4 p81 = n153 xs := by
  have h : p81 = coeffAdd p81 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p81 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e151, ← e152, n153]
def n154 (xs : Nat → ℝ) : ℝ := n148 xs + n142 xs
theorem e154 (xs : Nat → ℝ) : eval xs 4 p47 = n154 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e148, ← e142, n154]
def n155 (xs : Nat → ℝ) : ℝ := n58 xs * n103 xs
theorem e155 (xs : Nat → ℝ) : eval xs 4 p82 = n155 xs := by
  have h : p82 = coeffMul p50 p67 := by rfl
  calc
    _ = eval xs 4 (coeffMul p50 p67) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e58, ← e103, n155]
def n156 (xs : Nat → ℝ) : ℝ := n154 xs + n155 xs
theorem e156 (xs : Nat → ℝ) : eval xs 4 p82 = n156 xs := by
  have h : p82 = coeffAdd p47 p82 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p82) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e154, ← e155, n156]
def n157 (xs : Nat → ℝ) : ℝ := n44 xs * n88 xs
theorem e157 (xs : Nat → ℝ) : eval xs 4 p83 = n157 xs := by
  have h : p83 = coeffMul p44 p59 := by rfl
  calc
    _ = eval xs 4 (coeffMul p44 p59) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e44, ← e88, n157]
def n158 (xs : Nat → ℝ) : ℝ := n156 xs + n157 xs
theorem e158 (xs : Nat → ℝ) : eval xs 4 p84 = n158 xs := by
  have h : p84 = coeffAdd p82 p83 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p82 p83) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e156, ← e157, n158]
def n159 (xs : Nat → ℝ) : ℝ := n14 xs * n104 xs
theorem e159 (xs : Nat → ℝ) : eval xs 4 p85 = n159 xs := by
  have h : p85 = coeffMul p14 p68 := by rfl
  calc
    _ = eval xs 4 (coeffMul p14 p68) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e14, ← e104, n159]
def n160 (xs : Nat → ℝ) : ℝ := n109 xs * n18 xs
theorem e160 (xs : Nat → ℝ) : eval xs 4 p86 = n160 xs := by
  have h : p86 = coeffMul p69 p18 := by rfl
  calc
    _ = eval xs 4 (coeffMul p69 p18) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e109, ← e18, n160]
def n161 (xs : Nat → ℝ) : ℝ := n123 xs * n22 xs
theorem e161 (xs : Nat → ℝ) : eval xs 4 p87 = n161 xs := by
  have h : p87 = coeffMul p72 p22 := by rfl
  calc
    _ = eval xs 4 (coeffMul p72 p22) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e123, ← e22, n161]
def n162 (xs : Nat → ℝ) : ℝ := n160 xs + n161 xs
theorem e162 (xs : Nat → ℝ) : eval xs 4 p88 = n162 xs := by
  have h : p88 = coeffAdd p86 p87 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p86 p87) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e160, ← e161, n162]
def n163 (xs : Nat → ℝ) : ℝ := n134 xs * n26 xs
theorem e163 (xs : Nat → ℝ) : eval xs 4 p89 = n163 xs := by
  have h : p89 = coeffMul p75 p26 := by rfl
  calc
    _ = eval xs 4 (coeffMul p75 p26) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e134, ← e26, n163]
def n164 (xs : Nat → ℝ) : ℝ := n162 xs + n163 xs
theorem e164 (xs : Nat → ℝ) : eval xs 4 p90 = n164 xs := by
  have h : p90 = coeffAdd p88 p89 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p88 p89) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e162, ← e163, n164]
end LamiGiovannetti.Expansion
