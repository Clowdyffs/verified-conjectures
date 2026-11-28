module
public import Conjectures.LamiGiovannetti.Steps2
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n165 (xs : Nat → ℝ) : ℝ := n114 xs * n18 xs
theorem e165 (xs : Nat → ℝ) : eval xs 4 p91 = n165 xs := by
  have h : p91 = coeffMul p70 p18 := by rfl
  calc
    _ = eval xs 4 (coeffMul p70 p18) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e114, ← e18, n165]
def n166 (xs : Nat → ℝ) : ℝ := n127 xs * n22 xs
theorem e166 (xs : Nat → ℝ) : eval xs 4 p92 = n166 xs := by
  have h : p92 = coeffMul p73 p22 := by rfl
  calc
    _ = eval xs 4 (coeffMul p73 p22) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e127, ← e22, n166]
def n167 (xs : Nat → ℝ) : ℝ := n165 xs + n166 xs
theorem e167 (xs : Nat → ℝ) : eval xs 4 p93 = n167 xs := by
  have h : p93 = coeffAdd p91 p92 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p91 p92) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e165, ← e166, n167]
def n168 (xs : Nat → ℝ) : ℝ := n137 xs * n26 xs
theorem e168 (xs : Nat → ℝ) : eval xs 4 p94 = n168 xs := by
  have h : p94 = coeffMul p76 p26 := by rfl
  calc
    _ = eval xs 4 (coeffMul p76 p26) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e137, ← e26, n168]
def n169 (xs : Nat → ℝ) : ℝ := n167 xs + n168 xs
theorem e169 (xs : Nat → ℝ) : eval xs 4 p95 = n169 xs := by
  have h : p95 = coeffAdd p93 p94 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p93 p94) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e167, ← e168, n169]
def n170 (xs : Nat → ℝ) : ℝ := n119 xs * n18 xs
theorem e170 (xs : Nat → ℝ) : eval xs 4 p96 = n170 xs := by
  have h : p96 = coeffMul p71 p18 := by rfl
  calc
    _ = eval xs 4 (coeffMul p71 p18) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e119, ← e18, n170]
def n171 (xs : Nat → ℝ) : ℝ := n131 xs * n22 xs
theorem e171 (xs : Nat → ℝ) : eval xs 4 p97 = n171 xs := by
  have h : p97 = coeffMul p74 p22 := by rfl
  calc
    _ = eval xs 4 (coeffMul p74 p22) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e131, ← e22, n171]
def n172 (xs : Nat → ℝ) : ℝ := n170 xs + n171 xs
theorem e172 (xs : Nat → ℝ) : eval xs 4 p98 = n172 xs := by
  have h : p98 = coeffAdd p96 p97 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p96 p97) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e170, ← e171, n172]
def n173 (xs : Nat → ℝ) : ℝ := n140 xs * n26 xs
theorem e173 (xs : Nat → ℝ) : eval xs 4 p99 = n173 xs := by
  have h : p99 = coeffMul p77 p26 := by rfl
  calc
    _ = eval xs 4 (coeffMul p77 p26) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e140, ← e26, n173]
def n174 (xs : Nat → ℝ) : ℝ := n172 xs + n173 xs
theorem e174 (xs : Nat → ℝ) : eval xs 4 p100 = n174 xs := by
  have h : p100 = coeffAdd p98 p99 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p98 p99) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e172, ← e173, n174]
def n175 (xs : Nat → ℝ) : ℝ := n109 xs * n28 xs
theorem e175 (xs : Nat → ℝ) : eval xs 4 p101 = n175 xs := by
  have h : p101 = coeffMul p69 p28 := by rfl
  calc
    _ = eval xs 4 (coeffMul p69 p28) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e109, ← e28, n175]
def n176 (xs : Nat → ℝ) : ℝ := n123 xs * n31 xs
theorem e176 (xs : Nat → ℝ) : eval xs 4 p102 = n176 xs := by
  have h : p102 = coeffMul p72 p31 := by rfl
  calc
    _ = eval xs 4 (coeffMul p72 p31) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e123, ← e31, n176]
def n177 (xs : Nat → ℝ) : ℝ := n175 xs + n176 xs
theorem e177 (xs : Nat → ℝ) : eval xs 4 p103 = n177 xs := by
  have h : p103 = coeffAdd p101 p102 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p101 p102) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e175, ← e176, n177]
def n178 (xs : Nat → ℝ) : ℝ := n134 xs * n35 xs
theorem e178 (xs : Nat → ℝ) : eval xs 4 p104 = n178 xs := by
  have h : p104 = coeffMul p75 p35 := by rfl
  calc
    _ = eval xs 4 (coeffMul p75 p35) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e134, ← e35, n178]
def n179 (xs : Nat → ℝ) : ℝ := n177 xs + n178 xs
theorem e179 (xs : Nat → ℝ) : eval xs 4 p105 = n179 xs := by
  have h : p105 = coeffAdd p103 p104 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p103 p104) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e177, ← e178, n179]
def n180 (xs : Nat → ℝ) : ℝ := n114 xs * n28 xs
theorem e180 (xs : Nat → ℝ) : eval xs 4 p87 = n180 xs := by
  have h : p87 = coeffMul p70 p28 := by rfl
  calc
    _ = eval xs 4 (coeffMul p70 p28) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e114, ← e28, n180]
def n181 (xs : Nat → ℝ) : ℝ := n127 xs * n31 xs
theorem e181 (xs : Nat → ℝ) : eval xs 4 p106 = n181 xs := by
  have h : p106 = coeffMul p73 p31 := by rfl
  calc
    _ = eval xs 4 (coeffMul p73 p31) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e127, ← e31, n181]
def n182 (xs : Nat → ℝ) : ℝ := n180 xs + n181 xs
theorem e182 (xs : Nat → ℝ) : eval xs 4 p107 = n182 xs := by
  have h : p107 = coeffAdd p87 p106 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p87 p106) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e180, ← e181, n182]
def n183 (xs : Nat → ℝ) : ℝ := n137 xs * n35 xs
theorem e183 (xs : Nat → ℝ) : eval xs 4 p108 = n183 xs := by
  have h : p108 = coeffMul p76 p35 := by rfl
  calc
    _ = eval xs 4 (coeffMul p76 p35) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e137, ← e35, n183]
def n184 (xs : Nat → ℝ) : ℝ := n182 xs + n183 xs
theorem e184 (xs : Nat → ℝ) : eval xs 4 p109 = n184 xs := by
  have h : p109 = coeffAdd p107 p108 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p107 p108) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e182, ← e183, n184]
def n185 (xs : Nat → ℝ) : ℝ := n119 xs * n28 xs
theorem e185 (xs : Nat → ℝ) : eval xs 4 p110 = n185 xs := by
  have h : p110 = coeffMul p71 p28 := by rfl
  calc
    _ = eval xs 4 (coeffMul p71 p28) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e119, ← e28, n185]
def n186 (xs : Nat → ℝ) : ℝ := n131 xs * n31 xs
theorem e186 (xs : Nat → ℝ) : eval xs 4 p111 = n186 xs := by
  have h : p111 = coeffMul p74 p31 := by rfl
  calc
    _ = eval xs 4 (coeffMul p74 p31) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e131, ← e31, n186]
def n187 (xs : Nat → ℝ) : ℝ := n185 xs + n186 xs
theorem e187 (xs : Nat → ℝ) : eval xs 4 p112 = n187 xs := by
  have h : p112 = coeffAdd p110 p111 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p110 p111) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e185, ← e186, n187]
def n188 (xs : Nat → ℝ) : ℝ := n140 xs * n35 xs
theorem e188 (xs : Nat → ℝ) : eval xs 4 p113 = n188 xs := by
  have h : p113 = coeffMul p77 p35 := by rfl
  calc
    _ = eval xs 4 (coeffMul p77 p35) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e140, ← e35, n188]
def n189 (xs : Nat → ℝ) : ℝ := n187 xs + n188 xs
theorem e189 (xs : Nat → ℝ) : eval xs 4 p114 = n189 xs := by
  have h : p114 = coeffAdd p112 p113 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p112 p113) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e187, ← e188, n189]
def n190 (xs : Nat → ℝ) : ℝ := n109 xs * n37 xs
theorem e190 (xs : Nat → ℝ) : eval xs 4 p115 = n190 xs := by
  have h : p115 = coeffMul p69 p37 := by rfl
  calc
    _ = eval xs 4 (coeffMul p69 p37) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e109, ← e37, n190]
def n191 (xs : Nat → ℝ) : ℝ := n123 xs * n39 xs
theorem e191 (xs : Nat → ℝ) : eval xs 4 p116 = n191 xs := by
  have h : p116 = coeffMul p72 p39 := by rfl
  calc
    _ = eval xs 4 (coeffMul p72 p39) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e123, ← e39, n191]
def n192 (xs : Nat → ℝ) : ℝ := n190 xs + n191 xs
theorem e192 (xs : Nat → ℝ) : eval xs 4 p117 = n192 xs := by
  have h : p117 = coeffAdd p115 p116 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p115 p116) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e190, ← e191, n192]
def n193 (xs : Nat → ℝ) : ℝ := n134 xs * n42 xs
theorem e193 (xs : Nat → ℝ) : eval xs 4 p118 = n193 xs := by
  have h : p118 = coeffMul p75 p42 := by rfl
  calc
    _ = eval xs 4 (coeffMul p75 p42) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e134, ← e42, n193]
def n194 (xs : Nat → ℝ) : ℝ := n192 xs + n193 xs
theorem e194 (xs : Nat → ℝ) : eval xs 4 p119 = n194 xs := by
  have h : p119 = coeffAdd p117 p118 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p117 p118) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e192, ← e193, n194]
def n195 (xs : Nat → ℝ) : ℝ := n114 xs * n37 xs
theorem e195 (xs : Nat → ℝ) : eval xs 4 p120 = n195 xs := by
  have h : p120 = coeffMul p70 p37 := by rfl
  calc
    _ = eval xs 4 (coeffMul p70 p37) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e114, ← e37, n195]
def n196 (xs : Nat → ℝ) : ℝ := n127 xs * n39 xs
theorem e196 (xs : Nat → ℝ) : eval xs 4 p121 = n196 xs := by
  have h : p121 = coeffMul p73 p39 := by rfl
  calc
    _ = eval xs 4 (coeffMul p73 p39) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e127, ← e39, n196]
def n197 (xs : Nat → ℝ) : ℝ := n195 xs + n196 xs
theorem e197 (xs : Nat → ℝ) : eval xs 4 p122 = n197 xs := by
  have h : p122 = coeffAdd p120 p121 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p120 p121) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e195, ← e196, n197]
def n198 (xs : Nat → ℝ) : ℝ := n137 xs * n42 xs
theorem e198 (xs : Nat → ℝ) : eval xs 4 p123 = n198 xs := by
  have h : p123 = coeffMul p76 p42 := by rfl
  calc
    _ = eval xs 4 (coeffMul p76 p42) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e137, ← e42, n198]
def n199 (xs : Nat → ℝ) : ℝ := n197 xs + n198 xs
theorem e199 (xs : Nat → ℝ) : eval xs 4 p124 = n199 xs := by
  have h : p124 = coeffAdd p122 p123 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p122 p123) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e197, ← e198, n199]
def n200 (xs : Nat → ℝ) : ℝ := n119 xs * n37 xs
theorem e200 (xs : Nat → ℝ) : eval xs 4 p89 = n200 xs := by
  have h : p89 = coeffMul p71 p37 := by rfl
  calc
    _ = eval xs 4 (coeffMul p71 p37) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e119, ← e37, n200]
def n201 (xs : Nat → ℝ) : ℝ := n131 xs * n39 xs
theorem e201 (xs : Nat → ℝ) : eval xs 4 p108 = n201 xs := by
  have h : p108 = coeffMul p74 p39 := by rfl
  calc
    _ = eval xs 4 (coeffMul p74 p39) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e131, ← e39, n201]
def n202 (xs : Nat → ℝ) : ℝ := n200 xs + n201 xs
theorem e202 (xs : Nat → ℝ) : eval xs 4 p125 = n202 xs := by
  have h : p125 = coeffAdd p89 p108 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p89 p108) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e200, ← e201, n202]
def n203 (xs : Nat → ℝ) : ℝ := n140 xs * n42 xs
theorem e203 (xs : Nat → ℝ) : eval xs 4 p126 = n203 xs := by
  have h : p126 = coeffMul p77 p42 := by rfl
  calc
    _ = eval xs 4 (coeffMul p77 p42) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e140, ← e42, n203]
def n204 (xs : Nat → ℝ) : ℝ := n202 xs + n203 xs
theorem e204 (xs : Nat → ℝ) : eval xs 4 p127 = n204 xs := by
  have h : p127 = coeffAdd p125 p126 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p125 p126) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e202, ← e203, n204]
def n205 (xs : Nat → ℝ) : ℝ := n18 xs * n147 xs
theorem e205 (xs : Nat → ℝ) : eval xs 4 p128 = n205 xs := by
  have h : p128 = coeffMul p18 p80 := by rfl
  calc
    _ = eval xs 4 (coeffMul p18 p80) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e18, ← e147, n205]
def n206 (xs : Nat → ℝ) : ℝ := n22 xs * n153 xs
theorem e206 (xs : Nat → ℝ) : eval xs 4 p129 = n206 xs := by
  have h : p129 = coeffMul p22 p81 := by rfl
  calc
    _ = eval xs 4 (coeffMul p22 p81) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e22, ← e153, n206]
def n207 (xs : Nat → ℝ) : ℝ := n205 xs + n206 xs
theorem e207 (xs : Nat → ℝ) : eval xs 4 p130 = n207 xs := by
  have h : p130 = coeffAdd p128 p129 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p128 p129) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e205, ← e206, n207]
def n208 (xs : Nat → ℝ) : ℝ := n26 xs * n158 xs
theorem e208 (xs : Nat → ℝ) : eval xs 4 p131 = n208 xs := by
  have h : p131 = coeffMul p26 p84 := by rfl
  calc
    _ = eval xs 4 (coeffMul p26 p84) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e26, ← e158, n208]
def n209 (xs : Nat → ℝ) : ℝ := n207 xs + n208 xs
theorem e209 (xs : Nat → ℝ) : eval xs 4 p132 = n209 xs := by
  have h : p132 = coeffAdd p130 p131 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p130 p131) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e207, ← e208, n209]
def n210 (xs : Nat → ℝ) : ℝ := n104 xs * n47 xs
theorem e210 (xs : Nat → ℝ) : eval xs 4 p47 = n210 xs := by
  have h : p47 = coeffMul p68 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p68 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e104, ← e47, n210]
def n211 (xs : Nat → ℝ) : ℝ := n209 xs + n210 xs
theorem e211 (xs : Nat → ℝ) : eval xs 4 p132 = n211 xs := by
  have h : p132 = coeffAdd p132 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p132 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e209, ← e210, n211]
def n212 (xs : Nat → ℝ) : ℝ := n28 xs * n147 xs
theorem e212 (xs : Nat → ℝ) : eval xs 4 p133 = n212 xs := by
  have h : p133 = coeffMul p28 p80 := by rfl
  calc
    _ = eval xs 4 (coeffMul p28 p80) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e28, ← e147, n212]
def n213 (xs : Nat → ℝ) : ℝ := n31 xs * n153 xs
theorem e213 (xs : Nat → ℝ) : eval xs 4 p134 = n213 xs := by
  have h : p134 = coeffMul p31 p81 := by rfl
  calc
    _ = eval xs 4 (coeffMul p31 p81) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e31, ← e153, n213]
def n214 (xs : Nat → ℝ) : ℝ := n212 xs + n213 xs
theorem e214 (xs : Nat → ℝ) : eval xs 4 p135 = n214 xs := by
  have h : p135 = coeffAdd p133 p134 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p133 p134) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e212, ← e213, n214]
def n215 (xs : Nat → ℝ) : ℝ := n35 xs * n158 xs
theorem e215 (xs : Nat → ℝ) : eval xs 4 p136 = n215 xs := by
  have h : p136 = coeffMul p35 p84 := by rfl
  calc
    _ = eval xs 4 (coeffMul p35 p84) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e35, ← e158, n215]
def n216 (xs : Nat → ℝ) : ℝ := n214 xs + n215 xs
theorem e216 (xs : Nat → ℝ) : eval xs 4 p137 = n216 xs := by
  have h : p137 = coeffAdd p135 p136 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p135 p136) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e214, ← e215, n216]
def n217 (xs : Nat → ℝ) : ℝ := n216 xs + n210 xs
theorem e217 (xs : Nat → ℝ) : eval xs 4 p137 = n217 xs := by
  have h : p137 = coeffAdd p137 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p137 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e216, ← e210, n217]
def n218 (xs : Nat → ℝ) : ℝ := n37 xs * n147 xs
theorem e218 (xs : Nat → ℝ) : eval xs 4 p138 = n218 xs := by
  have h : p138 = coeffMul p37 p80 := by rfl
  calc
    _ = eval xs 4 (coeffMul p37 p80) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e37, ← e147, n218]
def n219 (xs : Nat → ℝ) : ℝ := n39 xs * n153 xs
theorem e219 (xs : Nat → ℝ) : eval xs 4 p139 = n219 xs := by
  have h : p139 = coeffMul p39 p81 := by rfl
  calc
    _ = eval xs 4 (coeffMul p39 p81) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e39, ← e153, n219]
end LamiGiovannetti.Expansion
