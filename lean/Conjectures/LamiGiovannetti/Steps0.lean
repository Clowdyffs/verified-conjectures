module
public import Conjectures.LamiGiovannetti.Tables
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n0 (xs : Nat → ℝ) : ℝ := xs 0
theorem e0 (xs : Nat → ℝ) : eval xs 4 p0 = n0 xs := by
  simp [p0,powerTerm,eval,horner] <;> simp [n0]
def n1 (xs : Nat → ℝ) : ℝ := xs 1
theorem e1 (xs : Nat → ℝ) : eval xs 4 p1 = n1 xs := by
  simp [p1,powerTerm,eval,horner] <;> simp [n1]
def n2 (xs : Nat → ℝ) : ℝ := xs 2
theorem e2 (xs : Nat → ℝ) : eval xs 4 p2 = n2 xs := by
  simp [p2,powerTerm,eval,horner] <;> simp [n2]
def n3 (xs : Nat → ℝ) : ℝ := xs 3
theorem e3 (xs : Nat → ℝ) : eval xs 4 p3 = n3 xs := by
  simp [p3,powerTerm,eval,horner] <;> simp [n3]
def n4 (xs : Nat → ℝ) : ℝ := (20:ℝ)
theorem e4 (xs : Nat → ℝ) : eval xs 4 p4 = n4 xs := by
  simp [p4,powerTerm,eval,horner] <;> simp [n4]
def n5 (xs : Nat → ℝ) : ℝ := n4 xs * n0 xs
theorem e5 (xs : Nat → ℝ) : eval xs 4 p5 = n5 xs := by
  have h : p5 = coeffMul p4 p0 := by rfl
  calc
    _ = eval xs 4 (coeffMul p4 p0) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e4, ← e0, n5]
def n6 (xs : Nat → ℝ) : ℝ := n4 xs * n2 xs
theorem e6 (xs : Nat → ℝ) : eval xs 4 p6 = n6 xs := by
  have h : p6 = coeffMul p4 p2 := by rfl
  calc
    _ = eval xs 4 (coeffMul p4 p2) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e4, ← e2, n6]
def n7 (xs : Nat → ℝ) : ℝ := n0 xs + n6 xs
theorem e7 (xs : Nat → ℝ) : eval xs 4 p7 = n7 xs := by
  have h : p7 = coeffAdd p0 p6 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p0 p6) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e0, ← e6, n7]
def n8 (xs : Nat → ℝ) : ℝ := n5 xs * n5 xs
theorem e8 (xs : Nat → ℝ) : eval xs 4 p8 = n8 xs := by
  have h : p8 = coeffMul p5 p5 := by rfl
  calc
    _ = eval xs 4 (coeffMul p5 p5) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e5, ← e5, n8]
def n9 (xs : Nat → ℝ) : ℝ := n1 xs * n1 xs
theorem e9 (xs : Nat → ℝ) : eval xs 4 p9 = n9 xs := by
  have h : p9 = coeffMul p1 p1 := by rfl
  calc
    _ = eval xs 4 (coeffMul p1 p1) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e1, ← e1, n9]
def n10 (xs : Nat → ℝ) : ℝ := n8 xs + n9 xs
theorem e10 (xs : Nat → ℝ) : eval xs 4 p10 = n10 xs := by
  have h : p10 = coeffAdd p8 p9 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p8 p9) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e8, ← e9, n10]
def n11 (xs : Nat → ℝ) : ℝ := n7 xs * n7 xs
theorem e11 (xs : Nat → ℝ) : eval xs 4 p11 = n11 xs := by
  have h : p11 = coeffMul p7 p7 := by rfl
  calc
    _ = eval xs 4 (coeffMul p7 p7) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e7, ← e7, n11]
def n12 (xs : Nat → ℝ) : ℝ := n10 xs + n11 xs
theorem e12 (xs : Nat → ℝ) : eval xs 4 p12 = n12 xs := by
  have h : p12 = coeffAdd p10 p11 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p10 p11) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e10, ← e11, n12]
def n13 (xs : Nat → ℝ) : ℝ := n3 xs * n3 xs
theorem e13 (xs : Nat → ℝ) : eval xs 4 p13 = n13 xs := by
  have h : p13 = coeffMul p3 p3 := by rfl
  calc
    _ = eval xs 4 (coeffMul p3 p3) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e3, ← e3, n13]
def n14 (xs : Nat → ℝ) : ℝ := n12 xs + n13 xs
theorem e14 (xs : Nat → ℝ) : eval xs 4 p14 = n14 xs := by
  have h : p14 = coeffAdd p12 p13 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p12 p13) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e12, ← e13, n14]
def n15 (xs : Nat → ℝ) : ℝ := n11 xs + n13 xs
theorem e15 (xs : Nat → ℝ) : eval xs 4 p15 = n15 xs := by
  have h : p15 = coeffAdd p11 p13 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p11 p13) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e11, ← e13, n15]
def n16 (xs : Nat → ℝ) : ℝ := (2:ℝ)
theorem e16 (xs : Nat → ℝ) : eval xs 4 p16 = n16 xs := by
  simp [p16,powerTerm,eval,horner] <;> simp [n16]
def n17 (xs : Nat → ℝ) : ℝ := n16 xs * n15 xs
theorem e17 (xs : Nat → ℝ) : eval xs 4 p17 = n17 xs := by
  have h : p17 = coeffMul p16 p15 := by rfl
  calc
    _ = eval xs 4 (coeffMul p16 p15) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e16, ← e15, n17]
def n18 (xs : Nat → ℝ) : ℝ := n14 xs - n17 xs
theorem e18 (xs : Nat → ℝ) : eval xs 4 p18 = n18 xs := by
  have h : p18 = coeffSub p14 p17 := by rfl
  calc
    _ = eval xs 4 (coeffSub p14 p17) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e14, ← e17, n18]
def n19 (xs : Nat → ℝ) : ℝ := n1 xs * n7 xs
theorem e19 (xs : Nat → ℝ) : eval xs 4 p19 = n19 xs := by
  have h : p19 = coeffMul p1 p7 := by rfl
  calc
    _ = eval xs 4 (coeffMul p1 p7) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e1, ← e7, n19]
def n20 (xs : Nat → ℝ) : ℝ := n5 xs * n3 xs
theorem e20 (xs : Nat → ℝ) : eval xs 4 p20 = n20 xs := by
  have h : p20 = coeffMul p5 p3 := by rfl
  calc
    _ = eval xs 4 (coeffMul p5 p3) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e5, ← e3, n20]
def n21 (xs : Nat → ℝ) : ℝ := n19 xs - n20 xs
theorem e21 (xs : Nat → ℝ) : eval xs 4 p21 = n21 xs := by
  have h : p21 = coeffSub p19 p20 := by rfl
  calc
    _ = eval xs 4 (coeffSub p19 p20) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e19, ← e20, n21]
def n22 (xs : Nat → ℝ) : ℝ := n16 xs * n21 xs
theorem e22 (xs : Nat → ℝ) : eval xs 4 p22 = n22 xs := by
  have h : p22 = coeffMul p16 p21 := by rfl
  calc
    _ = eval xs 4 (coeffMul p16 p21) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e16, ← e21, n22]
def n23 (xs : Nat → ℝ) : ℝ := n1 xs * n3 xs
theorem e23 (xs : Nat → ℝ) : eval xs 4 p23 = n23 xs := by
  have h : p23 = coeffMul p1 p3 := by rfl
  calc
    _ = eval xs 4 (coeffMul p1 p3) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e1, ← e3, n23]
def n24 (xs : Nat → ℝ) : ℝ := n5 xs * n7 xs
theorem e24 (xs : Nat → ℝ) : eval xs 4 p24 = n24 xs := by
  have h : p24 = coeffMul p5 p7 := by rfl
  calc
    _ = eval xs 4 (coeffMul p5 p7) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e5, ← e7, n24]
def n25 (xs : Nat → ℝ) : ℝ := n23 xs + n24 xs
theorem e25 (xs : Nat → ℝ) : eval xs 4 p25 = n25 xs := by
  have h : p25 = coeffAdd p23 p24 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p23 p24) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e23, ← e24, n25]
def n26 (xs : Nat → ℝ) : ℝ := n16 xs * n25 xs
theorem e26 (xs : Nat → ℝ) : eval xs 4 p26 = n26 xs := by
  have h : p26 = coeffMul p16 p25 := by rfl
  calc
    _ = eval xs 4 (coeffMul p16 p25) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e16, ← e25, n26]
def n27 (xs : Nat → ℝ) : ℝ := n19 xs + n20 xs
theorem e27 (xs : Nat → ℝ) : eval xs 4 p27 = n27 xs := by
  have h : p27 = coeffAdd p19 p20 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p19 p20) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e19, ← e20, n27]
def n28 (xs : Nat → ℝ) : ℝ := n16 xs * n27 xs
theorem e28 (xs : Nat → ℝ) : eval xs 4 p28 = n28 xs := by
  have h : p28 = coeffMul p16 p27 := by rfl
  calc
    _ = eval xs 4 (coeffMul p16 p27) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e16, ← e27, n28]
def n29 (xs : Nat → ℝ) : ℝ := n9 xs + n13 xs
theorem e29 (xs : Nat → ℝ) : eval xs 4 p29 = n29 xs := by
  have h : p29 = coeffAdd p9 p13 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p9 p13) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e9, ← e13, n29]
def n30 (xs : Nat → ℝ) : ℝ := n16 xs * n29 xs
theorem e30 (xs : Nat → ℝ) : eval xs 4 p30 = n30 xs := by
  have h : p30 = coeffMul p16 p29 := by rfl
  calc
    _ = eval xs 4 (coeffMul p16 p29) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e16, ← e29, n30]
def n31 (xs : Nat → ℝ) : ℝ := n14 xs - n30 xs
theorem e31 (xs : Nat → ℝ) : eval xs 4 p31 = n31 xs := by
  have h : p31 = coeffSub p14 p30 := by rfl
  calc
    _ = eval xs 4 (coeffSub p14 p30) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e14, ← e30, n31]
def n32 (xs : Nat → ℝ) : ℝ := n7 xs * n3 xs
theorem e32 (xs : Nat → ℝ) : eval xs 4 p32 = n32 xs := by
  have h : p32 = coeffMul p7 p3 := by rfl
  calc
    _ = eval xs 4 (coeffMul p7 p3) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e7, ← e3, n32]
def n33 (xs : Nat → ℝ) : ℝ := n5 xs * n1 xs
theorem e33 (xs : Nat → ℝ) : eval xs 4 p33 = n33 xs := by
  have h : p33 = coeffMul p5 p1 := by rfl
  calc
    _ = eval xs 4 (coeffMul p5 p1) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e5, ← e1, n33]
def n34 (xs : Nat → ℝ) : ℝ := n32 xs - n33 xs
theorem e34 (xs : Nat → ℝ) : eval xs 4 p34 = n34 xs := by
  have h : p34 = coeffSub p32 p33 := by rfl
  calc
    _ = eval xs 4 (coeffSub p32 p33) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e32, ← e33, n34]
def n35 (xs : Nat → ℝ) : ℝ := n16 xs * n34 xs
theorem e35 (xs : Nat → ℝ) : eval xs 4 p35 = n35 xs := by
  have h : p35 = coeffMul p16 p34 := by rfl
  calc
    _ = eval xs 4 (coeffMul p16 p34) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e16, ← e34, n35]
def n36 (xs : Nat → ℝ) : ℝ := n23 xs - n24 xs
theorem e36 (xs : Nat → ℝ) : eval xs 4 p36 = n36 xs := by
  have h : p36 = coeffSub p23 p24 := by rfl
  calc
    _ = eval xs 4 (coeffSub p23 p24) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e23, ← e24, n36]
def n37 (xs : Nat → ℝ) : ℝ := n16 xs * n36 xs
theorem e37 (xs : Nat → ℝ) : eval xs 4 p37 = n37 xs := by
  have h : p37 = coeffMul p16 p36 := by rfl
  calc
    _ = eval xs 4 (coeffMul p16 p36) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e16, ← e36, n37]
def n38 (xs : Nat → ℝ) : ℝ := n32 xs + n33 xs
theorem e38 (xs : Nat → ℝ) : eval xs 4 p38 = n38 xs := by
  have h : p38 = coeffAdd p32 p33 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p32 p33) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e32, ← e33, n38]
def n39 (xs : Nat → ℝ) : ℝ := n16 xs * n38 xs
theorem e39 (xs : Nat → ℝ) : eval xs 4 p39 = n39 xs := by
  have h : p39 = coeffMul p16 p38 := by rfl
  calc
    _ = eval xs 4 (coeffMul p16 p38) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e16, ← e38, n39]
def n40 (xs : Nat → ℝ) : ℝ := n9 xs + n11 xs
theorem e40 (xs : Nat → ℝ) : eval xs 4 p40 = n40 xs := by
  have h : p40 = coeffAdd p9 p11 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p9 p11) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e9, ← e11, n40]
def n41 (xs : Nat → ℝ) : ℝ := n16 xs * n40 xs
theorem e41 (xs : Nat → ℝ) : eval xs 4 p41 = n41 xs := by
  have h : p41 = coeffMul p16 p40 := by rfl
  calc
    _ = eval xs 4 (coeffMul p16 p40) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e16, ← e40, n41]
def n42 (xs : Nat → ℝ) : ℝ := n14 xs - n41 xs
theorem e42 (xs : Nat → ℝ) : eval xs 4 p42 = n42 xs := by
  have h : p42 = coeffSub p14 p41 := by rfl
  calc
    _ = eval xs 4 (coeffSub p14 p41) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffSub, eval_norm, eval_sub, ← e14, ← e41, n42]
def n43 (xs : Nat → ℝ) : ℝ := (33:ℝ)
theorem e43 (xs : Nat → ℝ) : eval xs 4 p43 = n43 xs := by
  simp [p43,powerTerm,eval,horner] <;> simp [n43]
def n44 (xs : Nat → ℝ) : ℝ := n14 xs * n43 xs
theorem e44 (xs : Nat → ℝ) : eval xs 4 p44 = n44 xs := by
  have h : p44 = coeffMul p14 p43 := by rfl
  calc
    _ = eval xs 4 (coeffMul p14 p43) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e14, ← e43, n44]
def n45 (xs : Nat → ℝ) : ℝ := (26:ℝ)
theorem e45 (xs : Nat → ℝ) : eval xs 4 p45 = n45 xs := by
  simp [p45,powerTerm,eval,horner] <;> simp [n45]
def n46 (xs : Nat → ℝ) : ℝ := n45 xs * n18 xs
theorem e46 (xs : Nat → ℝ) : eval xs 4 p46 = n46 xs := by
  have h : p46 = coeffMul p45 p18 := by rfl
  calc
    _ = eval xs 4 (coeffMul p45 p18) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e45, ← e18, n46]
def n47 (xs : Nat → ℝ) : ℝ := (0:ℝ)
theorem e47 (xs : Nat → ℝ) : eval xs 4 p47 = n47 xs := by
  simp [p47,powerTerm,eval,horner] <;> simp [n47]
def n48 (xs : Nat → ℝ) : ℝ := n47 xs * n22 xs
theorem e48 (xs : Nat → ℝ) : eval xs 4 p47 = n48 xs := by
  have h : p47 = coeffMul p47 p22 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p22) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e22, n48]
def n49 (xs : Nat → ℝ) : ℝ := n46 xs + n48 xs
theorem e49 (xs : Nat → ℝ) : eval xs 4 p46 = n49 xs := by
  have h : p46 = coeffAdd p46 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p46 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e46, ← e48, n49]
def n50 (xs : Nat → ℝ) : ℝ := n47 xs * n26 xs
theorem e50 (xs : Nat → ℝ) : eval xs 4 p47 = n50 xs := by
  have h : p47 = coeffMul p47 p26 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p26) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e26, n50]
def n51 (xs : Nat → ℝ) : ℝ := n49 xs + n50 xs
theorem e51 (xs : Nat → ℝ) : eval xs 4 p46 = n51 xs := by
  have h : p46 = coeffAdd p46 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p46 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e49, ← e50, n51]
def n52 (xs : Nat → ℝ) : ℝ := n47 xs * n18 xs
theorem e52 (xs : Nat → ℝ) : eval xs 4 p47 = n52 xs := by
  have h : p47 = coeffMul p47 p18 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p18) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e18, n52]
def n53 (xs : Nat → ℝ) : ℝ := (19:ℝ)
theorem e53 (xs : Nat → ℝ) : eval xs 4 p48 = n53 xs := by
  simp [p48,powerTerm,eval,horner] <;> simp [n53]
def n54 (xs : Nat → ℝ) : ℝ := n53 xs * n22 xs
theorem e54 (xs : Nat → ℝ) : eval xs 4 p49 = n54 xs := by
  have h : p49 = coeffMul p48 p22 := by rfl
  calc
    _ = eval xs 4 (coeffMul p48 p22) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e53, ← e22, n54]
end LamiGiovannetti.Expansion
