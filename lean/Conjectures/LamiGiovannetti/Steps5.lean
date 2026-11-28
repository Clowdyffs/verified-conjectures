module
public import Conjectures.LamiGiovannetti.Steps4
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n275 (xs : Nat → ℝ) : ℝ := n58 xs * n223 xs
theorem e275 (xs : Nat → ℝ) : eval xs 4 p157 = n275 xs := by
  have h : p157 = coeffMul p50 p142 := by rfl
  calc
    _ = eval xs 4 (coeffMul p50 p142) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e58, ← e223, n275]
def n276 (xs : Nat → ℝ) : ℝ := n274 xs + n275 xs
theorem e276 (xs : Nat → ℝ) : eval xs 4 p157 = n276 xs := by
  have h : p157 = coeffAdd p47 p157 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p157) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e274, ← e275, n276]
def n277 (xs : Nat → ℝ) : ℝ := n159 xs * n88 xs
theorem e277 (xs : Nat → ℝ) : eval xs 4 p158 = n277 xs := by
  have h : p158 = coeffMul p85 p59 := by rfl
  calc
    _ = eval xs 4 (coeffMul p85 p59) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e159, ← e88, n277]
def n278 (xs : Nat → ℝ) : ℝ := n276 xs + n277 xs
theorem e278 (xs : Nat → ℝ) : eval xs 4 p159 = n278 xs := by
  have h : p159 = coeffAdd p157 p158 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p157 p158) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e276, ← e277, n278]
def n279 (xs : Nat → ℝ) : ℝ := n247 xs * n260 xs
theorem e279 (xs : Nat → ℝ) : eval xs 4 p160 = n279 xs := by
  have h : p160 = coeffMul p148 p152 := by rfl
  calc
    _ = eval xs 4 (coeffMul p148 p152) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e247, ← e260, n279]
def n280 (xs : Nat → ℝ) : ℝ := n251 xs * n257 xs
theorem e280 (xs : Nat → ℝ) : eval xs 4 p161 = n280 xs := by
  have h : p161 = coeffMul p149 p151 := by rfl
  calc
    _ = eval xs 4 (coeffMul p149 p151) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e251, ← e257, n280]
def n281 (xs : Nat → ℝ) : ℝ := n279 xs - n280 xs
theorem e281 (xs : Nat → ℝ) : eval xs 4 p162 = n281 xs := by
  have h : p162 = coeffSub p160 p161 := by rfl
  calc
    _ = eval xs 4 (coeffSub p160 p161) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e279, ← e280, n281]
def n282 (xs : Nat → ℝ) : ℝ := n251 xs * n254 xs
theorem e282 (xs : Nat → ℝ) : eval xs 4 p163 = n282 xs := by
  have h : p163 = coeffMul p149 p150 := by rfl
  calc
    _ = eval xs 4 (coeffMul p149 p150) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e251, ← e254, n282]
def n283 (xs : Nat → ℝ) : ℝ := n243 xs * n260 xs
theorem e283 (xs : Nat → ℝ) : eval xs 4 p164 = n283 xs := by
  have h : p164 = coeffMul p147 p152 := by rfl
  calc
    _ = eval xs 4 (coeffMul p147 p152) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e243, ← e260, n283]
def n284 (xs : Nat → ℝ) : ℝ := n282 xs - n283 xs
theorem e284 (xs : Nat → ℝ) : eval xs 4 p165 = n284 xs := by
  have h : p165 = coeffSub p163 p164 := by rfl
  calc
    _ = eval xs 4 (coeffSub p163 p164) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e282, ← e283, n284]
def n285 (xs : Nat → ℝ) : ℝ := n243 xs * n257 xs
theorem e285 (xs : Nat → ℝ) : eval xs 4 p166 = n285 xs := by
  have h : p166 = coeffMul p147 p151 := by rfl
  calc
    _ = eval xs 4 (coeffMul p147 p151) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e243, ← e257, n285]
def n286 (xs : Nat → ℝ) : ℝ := n247 xs * n254 xs
theorem e286 (xs : Nat → ℝ) : eval xs 4 p167 = n286 xs := by
  have h : p167 = coeffMul p148 p150 := by rfl
  calc
    _ = eval xs 4 (coeffMul p148 p150) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e247, ← e254, n286]
def n287 (xs : Nat → ℝ) : ℝ := n285 xs - n286 xs
theorem e287 (xs : Nat → ℝ) : eval xs 4 p168 = n287 xs := by
  have h : p168 = coeffSub p166 p167 := by rfl
  calc
    _ = eval xs 4 (coeffSub p166 p167) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e285, ← e286, n287]
def n288 (xs : Nat → ℝ) : ℝ := n257 xs * n239 xs
theorem e288 (xs : Nat → ℝ) : eval xs 4 p169 = n288 xs := by
  have h : p169 = coeffMul p151 p146 := by rfl
  calc
    _ = eval xs 4 (coeffMul p151 p146) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e257, ← e239, n288]
def n289 (xs : Nat → ℝ) : ℝ := n260 xs * n234 xs
theorem e289 (xs : Nat → ℝ) : eval xs 4 p170 = n289 xs := by
  have h : p170 = coeffMul p152 p145 := by rfl
  calc
    _ = eval xs 4 (coeffMul p152 p145) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e260, ← e234, n289]
def n290 (xs : Nat → ℝ) : ℝ := n288 xs - n289 xs
theorem e290 (xs : Nat → ℝ) : eval xs 4 p171 = n290 xs := by
  have h : p171 = coeffSub p169 p170 := by rfl
  calc
    _ = eval xs 4 (coeffSub p169 p170) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e288, ← e289, n290]
def n291 (xs : Nat → ℝ) : ℝ := n260 xs * n229 xs
theorem e291 (xs : Nat → ℝ) : eval xs 4 p172 = n291 xs := by
  have h : p172 = coeffMul p152 p144 := by rfl
  calc
    _ = eval xs 4 (coeffMul p152 p144) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e260, ← e229, n291]
def n292 (xs : Nat → ℝ) : ℝ := n254 xs * n239 xs
theorem e292 (xs : Nat → ℝ) : eval xs 4 p173 = n292 xs := by
  have h : p173 = coeffMul p150 p146 := by rfl
  calc
    _ = eval xs 4 (coeffMul p150 p146) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e254, ← e239, n292]
def n293 (xs : Nat → ℝ) : ℝ := n291 xs - n292 xs
theorem e293 (xs : Nat → ℝ) : eval xs 4 p174 = n293 xs := by
  have h : p174 = coeffSub p172 p173 := by rfl
  calc
    _ = eval xs 4 (coeffSub p172 p173) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e291, ← e292, n293]
def n294 (xs : Nat → ℝ) : ℝ := n254 xs * n234 xs
theorem e294 (xs : Nat → ℝ) : eval xs 4 p175 = n294 xs := by
  have h : p175 = coeffMul p150 p145 := by rfl
  calc
    _ = eval xs 4 (coeffMul p150 p145) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e254, ← e234, n294]
def n295 (xs : Nat → ℝ) : ℝ := n257 xs * n229 xs
theorem e295 (xs : Nat → ℝ) : eval xs 4 p176 = n295 xs := by
  have h : p176 = coeffMul p151 p144 := by rfl
  calc
    _ = eval xs 4 (coeffMul p151 p144) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e257, ← e229, n295]
def n296 (xs : Nat → ℝ) : ℝ := n294 xs - n295 xs
theorem e296 (xs : Nat → ℝ) : eval xs 4 p177 = n296 xs := by
  have h : p177 = coeffSub p175 p176 := by rfl
  calc
    _ = eval xs 4 (coeffSub p175 p176) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e294, ← e295, n296]
def n297 (xs : Nat → ℝ) : ℝ := n234 xs * n251 xs
theorem e297 (xs : Nat → ℝ) : eval xs 4 p178 = n297 xs := by
  have h : p178 = coeffMul p145 p149 := by rfl
  calc
    _ = eval xs 4 (coeffMul p145 p149) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e234, ← e251, n297]
def n298 (xs : Nat → ℝ) : ℝ := n239 xs * n247 xs
theorem e298 (xs : Nat → ℝ) : eval xs 4 p179 = n298 xs := by
  have h : p179 = coeffMul p146 p148 := by rfl
  calc
    _ = eval xs 4 (coeffMul p146 p148) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e239, ← e247, n298]
def n299 (xs : Nat → ℝ) : ℝ := n297 xs - n298 xs
theorem e299 (xs : Nat → ℝ) : eval xs 4 p180 = n299 xs := by
  have h : p180 = coeffSub p178 p179 := by rfl
  calc
    _ = eval xs 4 (coeffSub p178 p179) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e297, ← e298, n299]
def n300 (xs : Nat → ℝ) : ℝ := n239 xs * n243 xs
theorem e300 (xs : Nat → ℝ) : eval xs 4 p181 = n300 xs := by
  have h : p181 = coeffMul p146 p147 := by rfl
  calc
    _ = eval xs 4 (coeffMul p146 p147) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e239, ← e243, n300]
def n301 (xs : Nat → ℝ) : ℝ := n229 xs * n251 xs
theorem e301 (xs : Nat → ℝ) : eval xs 4 p182 = n301 xs := by
  have h : p182 = coeffMul p144 p149 := by rfl
  calc
    _ = eval xs 4 (coeffMul p144 p149) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e229, ← e251, n301]
def n302 (xs : Nat → ℝ) : ℝ := n300 xs - n301 xs
theorem e302 (xs : Nat → ℝ) : eval xs 4 p183 = n302 xs := by
  have h : p183 = coeffSub p181 p182 := by rfl
  calc
    _ = eval xs 4 (coeffSub p181 p182) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e300, ← e301, n302]
def n303 (xs : Nat → ℝ) : ℝ := n229 xs * n247 xs
theorem e303 (xs : Nat → ℝ) : eval xs 4 p184 = n303 xs := by
  have h : p184 = coeffMul p144 p148 := by rfl
  calc
    _ = eval xs 4 (coeffMul p144 p148) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e229, ← e247, n303]
def n304 (xs : Nat → ℝ) : ℝ := n234 xs * n243 xs
theorem e304 (xs : Nat → ℝ) : eval xs 4 p185 = n304 xs := by
  have h : p185 = coeffMul p145 p147 := by rfl
  calc
    _ = eval xs 4 (coeffMul p145 p147) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e234, ← e243, n304]
def n305 (xs : Nat → ℝ) : ℝ := n303 xs - n304 xs
theorem e305 (xs : Nat → ℝ) : eval xs 4 p186 = n305 xs := by
  have h : p186 = coeffSub p184 p185 := by rfl
  calc
    _ = eval xs 4 (coeffSub p184 p185) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e303, ← e304, n305]
def n306 (xs : Nat → ℝ) : ℝ := n229 xs * n267 xs
theorem e306 (xs : Nat → ℝ) : eval xs 4 p187 = n306 xs := by
  have h : p187 = coeffMul p144 p155 := by rfl
  calc
    _ = eval xs 4 (coeffMul p144 p155) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e229, ← e267, n306]
def n307 (xs : Nat → ℝ) : ℝ := n243 xs * n273 xs
theorem e307 (xs : Nat → ℝ) : eval xs 4 p188 = n307 xs := by
  have h : p188 = coeffMul p147 p156 := by rfl
  calc
    _ = eval xs 4 (coeffMul p147 p156) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e243, ← e273, n307]
def n308 (xs : Nat → ℝ) : ℝ := n306 xs + n307 xs
theorem e308 (xs : Nat → ℝ) : eval xs 4 p189 = n308 xs := by
  have h : p189 = coeffAdd p187 p188 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p187 p188) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e306, ← e307, n308]
def n309 (xs : Nat → ℝ) : ℝ := n254 xs * n278 xs
theorem e309 (xs : Nat → ℝ) : eval xs 4 p190 = n309 xs := by
  have h : p190 = coeffMul p150 p159 := by rfl
  calc
    _ = eval xs 4 (coeffMul p150 p159) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e254, ← e278, n309]
def n310 (xs : Nat → ℝ) : ℝ := n308 xs + n309 xs
theorem e310 (xs : Nat → ℝ) : eval xs 4 p191 = n310 xs := by
  have h : p191 = coeffAdd p189 p190 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p189 p190) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e308, ← e309, n310]
def n311 (xs : Nat → ℝ) : ℝ := n234 xs * n267 xs
theorem e311 (xs : Nat → ℝ) : eval xs 4 p192 = n311 xs := by
  have h : p192 = coeffMul p145 p155 := by rfl
  calc
    _ = eval xs 4 (coeffMul p145 p155) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e234, ← e267, n311]
def n312 (xs : Nat → ℝ) : ℝ := n247 xs * n273 xs
theorem e312 (xs : Nat → ℝ) : eval xs 4 p193 = n312 xs := by
  have h : p193 = coeffMul p148 p156 := by rfl
  calc
    _ = eval xs 4 (coeffMul p148 p156) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e247, ← e273, n312]
def n313 (xs : Nat → ℝ) : ℝ := n311 xs + n312 xs
theorem e313 (xs : Nat → ℝ) : eval xs 4 p194 = n313 xs := by
  have h : p194 = coeffAdd p192 p193 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p192 p193) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e311, ← e312, n313]
def n314 (xs : Nat → ℝ) : ℝ := n257 xs * n278 xs
theorem e314 (xs : Nat → ℝ) : eval xs 4 p195 = n314 xs := by
  have h : p195 = coeffMul p151 p159 := by rfl
  calc
    _ = eval xs 4 (coeffMul p151 p159) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e257, ← e278, n314]
def n315 (xs : Nat → ℝ) : ℝ := n313 xs + n314 xs
theorem e315 (xs : Nat → ℝ) : eval xs 4 p196 = n315 xs := by
  have h : p196 = coeffAdd p194 p195 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p194 p195) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e313, ← e314, n315]
def n316 (xs : Nat → ℝ) : ℝ := n239 xs * n267 xs
theorem e316 (xs : Nat → ℝ) : eval xs 4 p197 = n316 xs := by
  have h : p197 = coeffMul p146 p155 := by rfl
  calc
    _ = eval xs 4 (coeffMul p146 p155) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e239, ← e267, n316]
def n317 (xs : Nat → ℝ) : ℝ := n251 xs * n273 xs
theorem e317 (xs : Nat → ℝ) : eval xs 4 p198 = n317 xs := by
  have h : p198 = coeffMul p149 p156 := by rfl
  calc
    _ = eval xs 4 (coeffMul p149 p156) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e251, ← e273, n317]
def n318 (xs : Nat → ℝ) : ℝ := n316 xs + n317 xs
theorem e318 (xs : Nat → ℝ) : eval xs 4 p199 = n318 xs := by
  have h : p199 = coeffAdd p197 p198 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p197 p198) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e316, ← e317, n318]
def n319 (xs : Nat → ℝ) : ℝ := n260 xs * n278 xs
theorem e319 (xs : Nat → ℝ) : eval xs 4 p200 = n319 xs := by
  have h : p200 = coeffMul p152 p159 := by rfl
  calc
    _ = eval xs 4 (coeffMul p152 p159) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e260, ← e278, n319]
def n320 (xs : Nat → ℝ) : ℝ := n318 xs + n319 xs
theorem e320 (xs : Nat → ℝ) : eval xs 4 p201 = n320 xs := by
  have h : p201 = coeffAdd p199 p200 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p199 p200) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e318, ← e319, n320]
def n321 (xs : Nat → ℝ) : ℝ := n224 xs ^ 2
theorem e321 (xs : Nat → ℝ) : eval xs 4 p202 = n321 xs := by
  have h : p202 = coeffMul p143 p143 := by rfl
  calc
    _ = eval xs 4 (coeffMul p143 p143) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e224, ← e224, n321, sq]
def n322 (xs : Nat → ℝ) : ℝ := n267 xs * n267 xs
theorem e322 (xs : Nat → ℝ) : eval xs 4 p203 = n322 xs := by
  have h : p203 = coeffMul p155 p155 := by rfl
  calc
    _ = eval xs 4 (coeffMul p155 p155) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e267, ← e267, n322]
def n323 (xs : Nat → ℝ) : ℝ := n273 xs * n273 xs
theorem e323 (xs : Nat → ℝ) : eval xs 4 p204 = n323 xs := by
  have h : p204 = coeffMul p156 p156 := by rfl
  calc
    _ = eval xs 4 (coeffMul p156 p156) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e273, ← e273, n323]
def n324 (xs : Nat → ℝ) : ℝ := n322 xs + n323 xs
theorem e324 (xs : Nat → ℝ) : eval xs 4 p205 = n324 xs := by
  have h : p205 = coeffAdd p203 p204 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p203 p204) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e322, ← e323, n324]
def n325 (xs : Nat → ℝ) : ℝ := n278 xs * n278 xs
theorem e325 (xs : Nat → ℝ) : eval xs 4 p206 = n325 xs := by
  have h : p206 = coeffMul p159 p159 := by rfl
  calc
    _ = eval xs 4 (coeffMul p159 p159) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e278, ← e278, n325]
def n326 (xs : Nat → ℝ) : ℝ := n324 xs + n325 xs
theorem e326 (xs : Nat → ℝ) : eval xs 4 p207 = n326 xs := by
  have h : p207 = coeffAdd p205 p206 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p205 p206) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e324, ← e325, n326]
def n327 (xs : Nat → ℝ) : ℝ := n321 xs - n326 xs
theorem e327 (xs : Nat → ℝ) : eval xs 4 p208 = n327 xs := by
  have h : p208 = coeffSub p202 p207 := by rfl
  calc
    _ = eval xs 4 (coeffSub p202 p207) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e321, ← e326, n327]
def n328 (xs : Nat → ℝ) : ℝ := n229 xs * n229 xs
theorem e328 (xs : Nat → ℝ) : eval xs 4 p209 = n328 xs := by
  have h : p209 = coeffMul p144 p144 := by rfl
  calc
    _ = eval xs 4 (coeffMul p144 p144) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e229, ← e229, n328]
def n329 (xs : Nat → ℝ) : ℝ := n234 xs * n234 xs
theorem e329 (xs : Nat → ℝ) : eval xs 4 p210 = n329 xs := by
  have h : p210 = coeffMul p145 p145 := by rfl
  calc
    _ = eval xs 4 (coeffMul p145 p145) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e234, ← e234, n329]
end LamiGiovannetti.Expansion
