module
public import Conjectures.LamiGiovannetti.Steps0
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def n55 (xs : Nat → ℝ) : ℝ := n52 xs + n54 xs
theorem e55 (xs : Nat → ℝ) : eval xs 4 p49 = n55 xs := by
  have h : p49 = coeffAdd p47 p49 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p49) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e52, ← e54, n55]
def n56 (xs : Nat → ℝ) : ℝ := n55 xs + n50 xs
theorem e56 (xs : Nat → ℝ) : eval xs 4 p49 = n56 xs := by
  have h : p49 = coeffAdd p49 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p49 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e55, ← e50, n56]
def n57 (xs : Nat → ℝ) : ℝ := n52 xs + n48 xs
theorem e57 (xs : Nat → ℝ) : eval xs 4 p47 = n57 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e52, ← e48, n57]
def n58 (xs : Nat → ℝ) : ℝ := (17:ℝ)
theorem e58 (xs : Nat → ℝ) : eval xs 4 p50 = n58 xs := by
  simp [p50,powerTerm,eval,horner] <;> simp [n58]
def n59 (xs : Nat → ℝ) : ℝ := n58 xs * n26 xs
theorem e59 (xs : Nat → ℝ) : eval xs 4 p51 = n59 xs := by
  have h : p51 = coeffMul p50 p26 := by rfl
  calc
    _ = eval xs 4 (coeffMul p50 p26) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e58, ← e26, n59]
def n60 (xs : Nat → ℝ) : ℝ := n57 xs + n59 xs
theorem e60 (xs : Nat → ℝ) : eval xs 4 p51 = n60 xs := by
  have h : p51 = coeffAdd p47 p51 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p51) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e57, ← e59, n60]
def n61 (xs : Nat → ℝ) : ℝ := n45 xs * n28 xs
theorem e61 (xs : Nat → ℝ) : eval xs 4 p52 = n61 xs := by
  have h : p52 = coeffMul p45 p28 := by rfl
  calc
    _ = eval xs 4 (coeffMul p45 p28) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e45, ← e28, n61]
def n62 (xs : Nat → ℝ) : ℝ := n47 xs * n31 xs
theorem e62 (xs : Nat → ℝ) : eval xs 4 p47 = n62 xs := by
  have h : p47 = coeffMul p47 p31 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p31) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e31, n62]
def n63 (xs : Nat → ℝ) : ℝ := n61 xs + n62 xs
theorem e63 (xs : Nat → ℝ) : eval xs 4 p52 = n63 xs := by
  have h : p52 = coeffAdd p52 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p52 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e61, ← e62, n63]
def n64 (xs : Nat → ℝ) : ℝ := n47 xs * n35 xs
theorem e64 (xs : Nat → ℝ) : eval xs 4 p47 = n64 xs := by
  have h : p47 = coeffMul p47 p35 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p35) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e35, n64]
def n65 (xs : Nat → ℝ) : ℝ := n63 xs + n64 xs
theorem e65 (xs : Nat → ℝ) : eval xs 4 p52 = n65 xs := by
  have h : p52 = coeffAdd p52 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p52 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e63, ← e64, n65]
def n66 (xs : Nat → ℝ) : ℝ := n47 xs * n28 xs
theorem e66 (xs : Nat → ℝ) : eval xs 4 p47 = n66 xs := by
  have h : p47 = coeffMul p47 p28 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p28) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e28, n66]
def n67 (xs : Nat → ℝ) : ℝ := n53 xs * n31 xs
theorem e67 (xs : Nat → ℝ) : eval xs 4 p53 = n67 xs := by
  have h : p53 = coeffMul p48 p31 := by rfl
  calc
    _ = eval xs 4 (coeffMul p48 p31) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e53, ← e31, n67]
def n68 (xs : Nat → ℝ) : ℝ := n66 xs + n67 xs
theorem e68 (xs : Nat → ℝ) : eval xs 4 p53 = n68 xs := by
  have h : p53 = coeffAdd p47 p53 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p53) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e66, ← e67, n68]
def n69 (xs : Nat → ℝ) : ℝ := n68 xs + n64 xs
theorem e69 (xs : Nat → ℝ) : eval xs 4 p53 = n69 xs := by
  have h : p53 = coeffAdd p53 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p53 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e68, ← e64, n69]
def n70 (xs : Nat → ℝ) : ℝ := n66 xs + n62 xs
theorem e70 (xs : Nat → ℝ) : eval xs 4 p47 = n70 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e66, ← e62, n70]
def n71 (xs : Nat → ℝ) : ℝ := n58 xs * n35 xs
theorem e71 (xs : Nat → ℝ) : eval xs 4 p54 = n71 xs := by
  have h : p54 = coeffMul p50 p35 := by rfl
  calc
    _ = eval xs 4 (coeffMul p50 p35) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e58, ← e35, n71]
def n72 (xs : Nat → ℝ) : ℝ := n70 xs + n71 xs
theorem e72 (xs : Nat → ℝ) : eval xs 4 p54 = n72 xs := by
  have h : p54 = coeffAdd p47 p54 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p54) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e70, ← e71, n72]
def n73 (xs : Nat → ℝ) : ℝ := n45 xs * n37 xs
theorem e73 (xs : Nat → ℝ) : eval xs 4 p55 = n73 xs := by
  have h : p55 = coeffMul p45 p37 := by rfl
  calc
    _ = eval xs 4 (coeffMul p45 p37) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e45, ← e37, n73]
def n74 (xs : Nat → ℝ) : ℝ := n47 xs * n39 xs
theorem e74 (xs : Nat → ℝ) : eval xs 4 p47 = n74 xs := by
  have h : p47 = coeffMul p47 p39 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p39) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e39, n74]
def n75 (xs : Nat → ℝ) : ℝ := n73 xs + n74 xs
theorem e75 (xs : Nat → ℝ) : eval xs 4 p55 = n75 xs := by
  have h : p55 = coeffAdd p55 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p55 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e73, ← e74, n75]
def n76 (xs : Nat → ℝ) : ℝ := n47 xs * n42 xs
theorem e76 (xs : Nat → ℝ) : eval xs 4 p47 = n76 xs := by
  have h : p47 = coeffMul p47 p42 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p42) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e42, n76]
def n77 (xs : Nat → ℝ) : ℝ := n75 xs + n76 xs
theorem e77 (xs : Nat → ℝ) : eval xs 4 p55 = n77 xs := by
  have h : p55 = coeffAdd p55 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p55 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e75, ← e76, n77]
def n78 (xs : Nat → ℝ) : ℝ := n47 xs * n37 xs
theorem e78 (xs : Nat → ℝ) : eval xs 4 p47 = n78 xs := by
  have h : p47 = coeffMul p47 p37 := by rfl
  calc
    _ = eval xs 4 (coeffMul p47 p37) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e47, ← e37, n78]
def n79 (xs : Nat → ℝ) : ℝ := n53 xs * n39 xs
theorem e79 (xs : Nat → ℝ) : eval xs 4 p56 = n79 xs := by
  have h : p56 = coeffMul p48 p39 := by rfl
  calc
    _ = eval xs 4 (coeffMul p48 p39) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e53, ← e39, n79]
def n80 (xs : Nat → ℝ) : ℝ := n78 xs + n79 xs
theorem e80 (xs : Nat → ℝ) : eval xs 4 p56 = n80 xs := by
  have h : p56 = coeffAdd p47 p56 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p56) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e78, ← e79, n80]
def n81 (xs : Nat → ℝ) : ℝ := n80 xs + n76 xs
theorem e81 (xs : Nat → ℝ) : eval xs 4 p56 = n81 xs := by
  have h : p56 = coeffAdd p56 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p56 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e80, ← e76, n81]
def n82 (xs : Nat → ℝ) : ℝ := n78 xs + n74 xs
theorem e82 (xs : Nat → ℝ) : eval xs 4 p47 = n82 xs := by
  have h : p47 = coeffAdd p47 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e78, ← e74, n82]
def n83 (xs : Nat → ℝ) : ℝ := n58 xs * n42 xs
theorem e83 (xs : Nat → ℝ) : eval xs 4 p57 = n83 xs := by
  have h : p57 = coeffMul p50 p42 := by rfl
  calc
    _ = eval xs 4 (coeffMul p50 p42) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e58, ← e42, n83]
def n84 (xs : Nat → ℝ) : ℝ := n82 xs + n83 xs
theorem e84 (xs : Nat → ℝ) : eval xs 4 p57 = n84 xs := by
  have h : p57 = coeffAdd p47 p57 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p47 p57) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e82, ← e83, n84]
def n85 (xs : Nat → ℝ) : ℝ := n18 xs * n16 xs
theorem e85 (xs : Nat → ℝ) : eval xs 4 p58 = n85 xs := by
  have h : p58 = coeffMul p18 p16 := by rfl
  calc
    _ = eval xs 4 (coeffMul p18 p16) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e18, ← e16, n85]
def n86 (xs : Nat → ℝ) : ℝ := n22 xs * n47 xs
theorem e86 (xs : Nat → ℝ) : eval xs 4 p47 = n86 xs := by
  have h : p47 = coeffMul p22 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p22 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e22, ← e47, n86]
def n87 (xs : Nat → ℝ) : ℝ := n85 xs + n86 xs
theorem e87 (xs : Nat → ℝ) : eval xs 4 p58 = n87 xs := by
  have h : p58 = coeffAdd p58 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p58 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e85, ← e86, n87]
def n88 (xs : Nat → ℝ) : ℝ := (9:ℝ)
theorem e88 (xs : Nat → ℝ) : eval xs 4 p59 = n88 xs := by
  simp [p59,powerTerm,eval,horner] <;> simp [n88]
def n89 (xs : Nat → ℝ) : ℝ := n26 xs * n88 xs
theorem e89 (xs : Nat → ℝ) : eval xs 4 p60 = n89 xs := by
  have h : p60 = coeffMul p26 p59 := by rfl
  calc
    _ = eval xs 4 (coeffMul p26 p59) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e26, ← e88, n89]
def n90 (xs : Nat → ℝ) : ℝ := n87 xs + n89 xs
theorem e90 (xs : Nat → ℝ) : eval xs 4 p61 = n90 xs := by
  have h : p61 = coeffAdd p58 p60 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p58 p60) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e87, ← e89, n90]
def n91 (xs : Nat → ℝ) : ℝ := n90 xs + n47 xs
theorem e91 (xs : Nat → ℝ) : eval xs 4 p61 = n91 xs := by
  have h : p61 = coeffAdd p61 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p61 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e90, ← e47, n91]
def n92 (xs : Nat → ℝ) : ℝ := n28 xs * n16 xs
theorem e92 (xs : Nat → ℝ) : eval xs 4 p62 = n92 xs := by
  have h : p62 = coeffMul p28 p16 := by rfl
  calc
    _ = eval xs 4 (coeffMul p28 p16) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e28, ← e16, n92]
def n93 (xs : Nat → ℝ) : ℝ := n31 xs * n47 xs
theorem e93 (xs : Nat → ℝ) : eval xs 4 p47 = n93 xs := by
  have h : p47 = coeffMul p31 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p31 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e31, ← e47, n93]
def n94 (xs : Nat → ℝ) : ℝ := n92 xs + n93 xs
theorem e94 (xs : Nat → ℝ) : eval xs 4 p62 = n94 xs := by
  have h : p62 = coeffAdd p62 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p62 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e92, ← e93, n94]
def n95 (xs : Nat → ℝ) : ℝ := n35 xs * n88 xs
theorem e95 (xs : Nat → ℝ) : eval xs 4 p63 = n95 xs := by
  have h : p63 = coeffMul p35 p59 := by rfl
  calc
    _ = eval xs 4 (coeffMul p35 p59) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e35, ← e88, n95]
def n96 (xs : Nat → ℝ) : ℝ := n94 xs + n95 xs
theorem e96 (xs : Nat → ℝ) : eval xs 4 p64 = n96 xs := by
  have h : p64 = coeffAdd p62 p63 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p62 p63) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e94, ← e95, n96]
def n97 (xs : Nat → ℝ) : ℝ := n96 xs + n47 xs
theorem e97 (xs : Nat → ℝ) : eval xs 4 p64 = n97 xs := by
  have h : p64 = coeffAdd p64 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p64 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e96, ← e47, n97]
def n98 (xs : Nat → ℝ) : ℝ := n37 xs * n16 xs
theorem e98 (xs : Nat → ℝ) : eval xs 4 p65 = n98 xs := by
  have h : p65 = coeffMul p37 p16 := by rfl
  calc
    _ = eval xs 4 (coeffMul p37 p16) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e37, ← e16, n98]
def n99 (xs : Nat → ℝ) : ℝ := n39 xs * n47 xs
theorem e99 (xs : Nat → ℝ) : eval xs 4 p47 = n99 xs := by
  have h : p47 = coeffMul p39 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p39 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e39, ← e47, n99]
def n100 (xs : Nat → ℝ) : ℝ := n98 xs + n99 xs
theorem e100 (xs : Nat → ℝ) : eval xs 4 p65 = n100 xs := by
  have h : p65 = coeffAdd p65 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p65 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e98, ← e99, n100]
def n101 (xs : Nat → ℝ) : ℝ := n42 xs * n88 xs
theorem e101 (xs : Nat → ℝ) : eval xs 4 p66 = n101 xs := by
  have h : p66 = coeffMul p42 p59 := by rfl
  calc
    _ = eval xs 4 (coeffMul p42 p59) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e42, ← e88, n101]
def n102 (xs : Nat → ℝ) : ℝ := n100 xs + n101 xs
theorem e102 (xs : Nat → ℝ) : eval xs 4 p67 = n102 xs := by
  have h : p67 = coeffAdd p65 p66 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p65 p66) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e100, ← e101, n102]
def n103 (xs : Nat → ℝ) : ℝ := n102 xs + n47 xs
theorem e103 (xs : Nat → ℝ) : eval xs 4 p67 = n103 xs := by
  have h : p67 = coeffAdd p67 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p67 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e102, ← e47, n103]
def n104 (xs : Nat → ℝ) : ℝ := n43 xs * n44 xs
theorem e104 (xs : Nat → ℝ) : eval xs 4 p68 = n104 xs := by
  have h : p68 = coeffMul p43 p44 := by rfl
  calc
    _ = eval xs 4 (coeffMul p43 p44) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e43, ← e44, n104]
def n105 (xs : Nat → ℝ) : ℝ := n51 xs * n45 xs
theorem e105 (xs : Nat → ℝ) : eval xs 4 p69 = n105 xs := by
  have h : p69 = coeffMul p46 p45 := by rfl
  calc
    _ = eval xs 4 (coeffMul p46 p45) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e51, ← e45, n105]
def n106 (xs : Nat → ℝ) : ℝ := n65 xs * n47 xs
theorem e106 (xs : Nat → ℝ) : eval xs 4 p47 = n106 xs := by
  have h : p47 = coeffMul p52 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p52 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e65, ← e47, n106]
def n107 (xs : Nat → ℝ) : ℝ := n105 xs + n106 xs
theorem e107 (xs : Nat → ℝ) : eval xs 4 p69 = n107 xs := by
  have h : p69 = coeffAdd p69 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p69 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e105, ← e106, n107]
def n108 (xs : Nat → ℝ) : ℝ := n77 xs * n47 xs
theorem e108 (xs : Nat → ℝ) : eval xs 4 p47 = n108 xs := by
  have h : p47 = coeffMul p55 p47 := by rfl
  calc
    _ = eval xs 4 (coeffMul p55 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffMul, eval_norm, eval_mul, ← e77, ← e47, n108]
def n109 (xs : Nat → ℝ) : ℝ := n107 xs + n108 xs
theorem e109 (xs : Nat → ℝ) : eval xs 4 p69 = n109 xs := by
  have h : p69 = coeffAdd p69 p47 := by rfl
  calc
    _ = eval xs 4 (coeffAdd p69 p47) := congrArg (eval xs 4) h
    _ = _ := by simp only [coeffAdd, eval_norm, eval_add, ← e107, ← e108, n109]
end LamiGiovannetti.Expansion
