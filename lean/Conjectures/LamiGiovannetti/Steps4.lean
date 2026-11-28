module
public import Conjectures.LamiGiovannetti.Steps3
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n220 (xs : Nat → ℝ) : ℝ := n218 xs + n219 xs
theorem e220 (xs : Nat → ℝ) : eval xs 4 p140 = n220 xs := by
  have h : p140 = coeffAdd p138 p139 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p138 p139) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e218, ← e219, n220]
def n221 (xs : Nat → ℝ) : ℝ := n42 xs * n158 xs
theorem e221 (xs : Nat → ℝ) : eval xs 4 p141 = n221 xs := by
  have h : p141 = coeffMul p42 p84 := by rfl
  calc
    _ = eval xs 4 (coeffMul p42 p84) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e42, ← e158, n221]
def n222 (xs : Nat → ℝ) : ℝ := n220 xs + n221 xs
theorem e222 (xs : Nat → ℝ) : eval xs 4 p142 = n222 xs := by
  have h : p142 = coeffAdd p140 p141 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p140 p141) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e220, ← e221, n222]
def n223 (xs : Nat → ℝ) : ℝ := n222 xs + n210 xs
theorem e223 (xs : Nat → ℝ) : eval xs 4 p142 = n223 xs := by
  have h : p142 = coeffAdd p142 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p142 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e222, ← e210, n223]
def n224 (xs : Nat → ℝ) : ℝ := n43 xs * n159 xs
theorem e224 (xs : Nat → ℝ) : eval xs 4 p143 = n224 xs := by
  have h : p143 = coeffMul p43 p85 := by rfl
  calc
    _ = eval xs 4 (coeffMul p43 p85) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e43, ← e159, n224]
def n225 (xs : Nat → ℝ) : ℝ := n164 xs * n45 xs
theorem e225 (xs : Nat → ℝ) : eval xs 4 p144 = n225 xs := by
  have h : p144 = coeffMul p90 p45 := by rfl
  calc
    _ = eval xs 4 (coeffMul p90 p45) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e164, ← e45, n225]
def n226 (xs : Nat → ℝ) : ℝ := n179 xs * n47 xs
theorem e226 (xs : Nat → ℝ) : eval xs 4 p47 = n226 xs := by
  have h : p47 = coeffMul p105 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p105 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e179, ← e47, n226]
def n227 (xs : Nat → ℝ) : ℝ := n225 xs + n226 xs
theorem e227 (xs : Nat → ℝ) : eval xs 4 p144 = n227 xs := by
  have h : p144 = coeffAdd p144 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p144 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e225, ← e226, n227]
def n228 (xs : Nat → ℝ) : ℝ := n194 xs * n47 xs
theorem e228 (xs : Nat → ℝ) : eval xs 4 p47 = n228 xs := by
  have h : p47 = coeffMul p119 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p119 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e194, ← e47, n228]
def n229 (xs : Nat → ℝ) : ℝ := n227 xs + n228 xs
theorem e229 (xs : Nat → ℝ) : eval xs 4 p144 = n229 xs := by
  have h : p144 = coeffAdd p144 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p144 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e227, ← e228, n229]
def n230 (xs : Nat → ℝ) : ℝ := n169 xs * n45 xs
theorem e230 (xs : Nat → ℝ) : eval xs 4 p145 = n230 xs := by
  have h : p145 = coeffMul p95 p45 := by rfl
  calc
    _ = eval xs 4 (coeffMul p95 p45) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e169, ← e45, n230]
def n231 (xs : Nat → ℝ) : ℝ := n184 xs * n47 xs
theorem e231 (xs : Nat → ℝ) : eval xs 4 p47 = n231 xs := by
  have h : p47 = coeffMul p109 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p109 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e184, ← e47, n231]
def n232 (xs : Nat → ℝ) : ℝ := n230 xs + n231 xs
theorem e232 (xs : Nat → ℝ) : eval xs 4 p145 = n232 xs := by
  have h : p145 = coeffAdd p145 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p145 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e230, ← e231, n232]
def n233 (xs : Nat → ℝ) : ℝ := n199 xs * n47 xs
theorem e233 (xs : Nat → ℝ) : eval xs 4 p47 = n233 xs := by
  have h : p47 = coeffMul p124 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p124 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e199, ← e47, n233]
def n234 (xs : Nat → ℝ) : ℝ := n232 xs + n233 xs
theorem e234 (xs : Nat → ℝ) : eval xs 4 p145 = n234 xs := by
  have h : p145 = coeffAdd p145 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p145 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e232, ← e233, n234]
def n235 (xs : Nat → ℝ) : ℝ := n174 xs * n45 xs
theorem e235 (xs : Nat → ℝ) : eval xs 4 p146 = n235 xs := by
  have h : p146 = coeffMul p100 p45 := by rfl
  calc
    _ = eval xs 4 (coeffMul p100 p45) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e174, ← e45, n235]
def n236 (xs : Nat → ℝ) : ℝ := n189 xs * n47 xs
theorem e236 (xs : Nat → ℝ) : eval xs 4 p47 = n236 xs := by
  have h : p47 = coeffMul p114 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p114 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e189, ← e47, n236]
def n237 (xs : Nat → ℝ) : ℝ := n235 xs + n236 xs
theorem e237 (xs : Nat → ℝ) : eval xs 4 p146 = n237 xs := by
  have h : p146 = coeffAdd p146 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p146 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e235, ← e236, n237]
def n238 (xs : Nat → ℝ) : ℝ := n204 xs * n47 xs
theorem e238 (xs : Nat → ℝ) : eval xs 4 p47 = n238 xs := by
  have h : p47 = coeffMul p127 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p127 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e204, ← e47, n238]
def n239 (xs : Nat → ℝ) : ℝ := n237 xs + n238 xs
theorem e239 (xs : Nat → ℝ) : eval xs 4 p146 = n239 xs := by
  have h : p146 = coeffAdd p146 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p146 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e237, ← e238, n239]
def n240 (xs : Nat → ℝ) : ℝ := n164 xs * n47 xs
theorem e240 (xs : Nat → ℝ) : eval xs 4 p47 = n240 xs := by
  have h : p47 = coeffMul p90 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p90 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e164, ← e47, n240]
def n241 (xs : Nat → ℝ) : ℝ := n179 xs * n53 xs
theorem e241 (xs : Nat → ℝ) : eval xs 4 p147 = n241 xs := by
  have h : p147 = coeffMul p105 p48 := by rfl
  calc
    _ = eval xs 4 (coeffMul p105 p48) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e179, ← e53, n241]
def n242 (xs : Nat → ℝ) : ℝ := n240 xs + n241 xs
theorem e242 (xs : Nat → ℝ) : eval xs 4 p147 = n242 xs := by
  have h : p147 = coeffAdd p47 p147 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p147) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e240, ← e241, n242]
def n243 (xs : Nat → ℝ) : ℝ := n242 xs + n228 xs
theorem e243 (xs : Nat → ℝ) : eval xs 4 p147 = n243 xs := by
  have h : p147 = coeffAdd p147 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p147 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e242, ← e228, n243]
def n244 (xs : Nat → ℝ) : ℝ := n169 xs * n47 xs
theorem e244 (xs : Nat → ℝ) : eval xs 4 p47 = n244 xs := by
  have h : p47 = coeffMul p95 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p95 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e169, ← e47, n244]
def n245 (xs : Nat → ℝ) : ℝ := n184 xs * n53 xs
theorem e245 (xs : Nat → ℝ) : eval xs 4 p148 = n245 xs := by
  have h : p148 = coeffMul p109 p48 := by rfl
  calc
    _ = eval xs 4 (coeffMul p109 p48) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e184, ← e53, n245]
def n246 (xs : Nat → ℝ) : ℝ := n244 xs + n245 xs
theorem e246 (xs : Nat → ℝ) : eval xs 4 p148 = n246 xs := by
  have h : p148 = coeffAdd p47 p148 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p148) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e244, ← e245, n246]
def n247 (xs : Nat → ℝ) : ℝ := n246 xs + n233 xs
theorem e247 (xs : Nat → ℝ) : eval xs 4 p148 = n247 xs := by
  have h : p148 = coeffAdd p148 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p148 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e246, ← e233, n247]
def n248 (xs : Nat → ℝ) : ℝ := n174 xs * n47 xs
theorem e248 (xs : Nat → ℝ) : eval xs 4 p47 = n248 xs := by
  have h : p47 = coeffMul p100 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p100 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e174, ← e47, n248]
def n249 (xs : Nat → ℝ) : ℝ := n189 xs * n53 xs
theorem e249 (xs : Nat → ℝ) : eval xs 4 p149 = n249 xs := by
  have h : p149 = coeffMul p114 p48 := by rfl
  calc
    _ = eval xs 4 (coeffMul p114 p48) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e189, ← e53, n249]
def n250 (xs : Nat → ℝ) : ℝ := n248 xs + n249 xs
theorem e250 (xs : Nat → ℝ) : eval xs 4 p149 = n250 xs := by
  have h : p149 = coeffAdd p47 p149 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p149) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e248, ← e249, n250]
def n251 (xs : Nat → ℝ) : ℝ := n250 xs + n238 xs
theorem e251 (xs : Nat → ℝ) : eval xs 4 p149 = n251 xs := by
  have h : p149 = coeffAdd p149 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p149 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e250, ← e238, n251]
def n252 (xs : Nat → ℝ) : ℝ := n240 xs + n226 xs
theorem e252 (xs : Nat → ℝ) : eval xs 4 p47 = n252 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e240, ← e226, n252]
def n253 (xs : Nat → ℝ) : ℝ := n194 xs * n58 xs
theorem e253 (xs : Nat → ℝ) : eval xs 4 p150 = n253 xs := by
  have h : p150 = coeffMul p119 p50 := by rfl
  calc
    _ = eval xs 4 (coeffMul p119 p50) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e194, ← e58, n253]
def n254 (xs : Nat → ℝ) : ℝ := n252 xs + n253 xs
theorem e254 (xs : Nat → ℝ) : eval xs 4 p150 = n254 xs := by
  have h : p150 = coeffAdd p47 p150 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p150) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e252, ← e253, n254]
def n255 (xs : Nat → ℝ) : ℝ := n244 xs + n231 xs
theorem e255 (xs : Nat → ℝ) : eval xs 4 p47 = n255 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e244, ← e231, n255]
def n256 (xs : Nat → ℝ) : ℝ := n199 xs * n58 xs
theorem e256 (xs : Nat → ℝ) : eval xs 4 p151 = n256 xs := by
  have h : p151 = coeffMul p124 p50 := by rfl
  calc
    _ = eval xs 4 (coeffMul p124 p50) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e199, ← e58, n256]
def n257 (xs : Nat → ℝ) : ℝ := n255 xs + n256 xs
theorem e257 (xs : Nat → ℝ) : eval xs 4 p151 = n257 xs := by
  have h : p151 = coeffAdd p47 p151 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p151) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e255, ← e256, n257]
def n258 (xs : Nat → ℝ) : ℝ := n248 xs + n236 xs
theorem e258 (xs : Nat → ℝ) : eval xs 4 p47 = n258 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e248, ← e236, n258]
def n259 (xs : Nat → ℝ) : ℝ := n204 xs * n58 xs
theorem e259 (xs : Nat → ℝ) : eval xs 4 p152 = n259 xs := by
  have h : p152 = coeffMul p127 p50 := by rfl
  calc
    _ = eval xs 4 (coeffMul p127 p50) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e204, ← e58, n259]
def n260 (xs : Nat → ℝ) : ℝ := n258 xs + n259 xs
theorem e260 (xs : Nat → ℝ) : eval xs 4 p152 = n260 xs := by
  have h : p152 = coeffAdd p47 p152 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p152) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e258, ← e259, n260]
def n261 (xs : Nat → ℝ) : ℝ := n45 xs * n211 xs
theorem e261 (xs : Nat → ℝ) : eval xs 4 p153 = n261 xs := by
  have h : p153 = coeffMul p45 p132 := by rfl
  calc
    _ = eval xs 4 (coeffMul p45 p132) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e45, ← e211, n261]
def n262 (xs : Nat → ℝ) : ℝ := n47 xs * n217 xs
theorem e262 (xs : Nat → ℝ) : eval xs 4 p47 = n262 xs := by
  have h : p47 = coeffMul p47 p137 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p137) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e217, n262]
def n263 (xs : Nat → ℝ) : ℝ := n261 xs + n262 xs
theorem e263 (xs : Nat → ℝ) : eval xs 4 p153 = n263 xs := by
  have h : p153 = coeffAdd p153 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p153 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e261, ← e262, n263]
def n264 (xs : Nat → ℝ) : ℝ := n47 xs * n223 xs
theorem e264 (xs : Nat → ℝ) : eval xs 4 p47 = n264 xs := by
  have h : p47 = coeffMul p47 p142 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p142) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e223, n264]
def n265 (xs : Nat → ℝ) : ℝ := n263 xs + n264 xs
theorem e265 (xs : Nat → ℝ) : eval xs 4 p153 = n265 xs := by
  have h : p153 = coeffAdd p153 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p153 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e263, ← e264, n265]
def n266 (xs : Nat → ℝ) : ℝ := n159 xs * n16 xs
theorem e266 (xs : Nat → ℝ) : eval xs 4 p154 = n266 xs := by
  have h : p154 = coeffMul p85 p16 := by rfl
  calc
    _ = eval xs 4 (coeffMul p85 p16) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e159, ← e16, n266]
def n267 (xs : Nat → ℝ) : ℝ := n265 xs + n266 xs
theorem e267 (xs : Nat → ℝ) : eval xs 4 p155 = n267 xs := by
  have h : p155 = coeffAdd p153 p154 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p153 p154) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e265, ← e266, n267]
def n268 (xs : Nat → ℝ) : ℝ := n47 xs * n211 xs
theorem e268 (xs : Nat → ℝ) : eval xs 4 p47 = n268 xs := by
  have h : p47 = coeffMul p47 p132 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p132) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e211, n268]
def n269 (xs : Nat → ℝ) : ℝ := n53 xs * n217 xs
theorem e269 (xs : Nat → ℝ) : eval xs 4 p156 = n269 xs := by
  have h : p156 = coeffMul p48 p137 := by rfl
  calc
    _ = eval xs 4 (coeffMul p48 p137) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e53, ← e217, n269]
def n270 (xs : Nat → ℝ) : ℝ := n268 xs + n269 xs
theorem e270 (xs : Nat → ℝ) : eval xs 4 p156 = n270 xs := by
  have h : p156 = coeffAdd p47 p156 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p156) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e268, ← e269, n270]
def n271 (xs : Nat → ℝ) : ℝ := n270 xs + n264 xs
theorem e271 (xs : Nat → ℝ) : eval xs 4 p156 = n271 xs := by
  have h : p156 = coeffAdd p156 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p156 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e270, ← e264, n271]
def n272 (xs : Nat → ℝ) : ℝ := n159 xs * n47 xs
theorem e272 (xs : Nat → ℝ) : eval xs 4 p47 = n272 xs := by
  have h : p47 = coeffMul p85 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p85 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e159, ← e47, n272]
def n273 (xs : Nat → ℝ) : ℝ := n271 xs + n272 xs
theorem e273 (xs : Nat → ℝ) : eval xs 4 p156 = n273 xs := by
  have h : p156 = coeffAdd p156 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p156 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e271, ← e272, n273]
def n274 (xs : Nat → ℝ) : ℝ := n268 xs + n262 xs
theorem e274 (xs : Nat → ℝ) : eval xs 4 p47 = n274 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e268, ← e262, n274]
end LamiGiovannetti.Expansion
