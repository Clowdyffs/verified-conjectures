import Conjectures.AyyerLinussonRavichandran.Algebra
import Conjectures.AyyerLinussonRavichandran.Forcing
import Conjectures.AyyerLinussonRavichandran.FullCore
import Mathlib.Tactic.LinearCombination

namespace ArborealBunkbed.Bundle
open Eliminate Operators ForestAlgebra Fragments Devices Forcing Classical
variable {V : Type}

def tag (p : Bool × Bool) : Nat := if p.1 then 2 else p.2.toNat
def vertex (x y c : V) : Nat → V | 0 => x | 1 => y | _ => c
def reducedMenu : Rule Nat := [(1073741824, []), (16777216, []), (16777216, []), (262144, []), (16777216, []), (262144, []), (262144, []), (4096, [(2, 2)]), (16777216, []), (262144, []), (262144, [(2, 1)]), (4096, [(2, 1)]), (262144, []), (4096, [(2, 1)]), (4096, [(2, 1)]), (64, [(2, 1), (2, 1)]), (16777216, []), (262144, []), (262144, []), (4096, [(0, 2)]), (262144, [(2, 0)]), (4096, [(2, 0)]), (4096, [(2, 0)]), (64, [(2, 0), (0, 2)]), (262144, []), (4096, [(0, 1)]), (4096, [(2, 1)]), (64, [(2, 1), (0, 1)]), (4096, [(2, 0)]), (64, [(2, 0), (0, 1)]), (64, [(2, 0), (2, 1)]), (1, [(2, 0), (2, 1), (0, 1)])]

theorem reduced_eq : rename tag (device twigJS) = reducedMenu := by decide +kernel

theorem tri_table (x y c : V) :
    let a := atom x y
    let b := atom x c
    let d := atom y c
    a*d = a*b ∧ b*d = a*b ∧ a*b*d = 0 := by
  dsimp only
  have h := (atom_tri x y c).symm
  have hb := atom_tri c x y
  rw [atom_symm c x,atom_symm c y] at hb
  rw [mul_comm (atom x c) (atom x y)] at hb
  refine ⟨h,hb,?_⟩
  rw [mul_assoc,hb,← mul_assoc,← sq,atom_sq,zero_mul]

theorem gram (x y c : V) :
    weight (rename (vertex x y c) reducedMenu) =
      1159725056 + 4096*atom x y + 278528*atom x c + 278528*atom y c +
        192*(atom x y * atom x c) := by
  obtain ⟨had,hbd,habd⟩ := tri_table x y c
  have hbb := atom_sq x c
  have hdd := atom_sq y c
  simp only [reducedMenu,weight,rename,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.prod_cons,List.prod_nil,edgeMap,vertex,scalar, map_natCast,atom_loop]
  rw [atom_symm c x,atom_symm c y]
  linear_combination 64*hbb + 64*hdd + 64*had + 64*hbd + habd

theorem power_two {R : Type} [CommRing R] (z n : R) (hn : n^3=0) (k : Nat) :
    2*(z+n)^(k+2) =
      z^k * (2*z^2 + 2*((k:R)+2)*z*n + ((k:R)+2)*((k:R)+1)*n^2) := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    change 2*(z+n)^((k+2)+1) = _
    rw [pow_succ,← mul_assoc,ih,pow_succ,Nat.cast_succ]
    linear_combination z^k*((k:R)+2)*((k:R)+1)*hn

def k : Nat := 1065922
def copies := k+2
noncomputable def scale : ℝ := (1159725056:ℝ)^k * 962072674304
theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem normalized (x y c : Nat) :
    (64 + atom x y) * (weight (rename (vertex x y c) reducedMenu))^copies =
      scalar scale * weight (FullCore.spoke x y c) := by
  rw [gram]
  let a := atom x y
  let b := atom x c
  let d := atom y c
  let n := 4096*a + 278528*b + 278528*d + 192*(a*b)
  obtain ⟨had,hbd,habd⟩ := tri_table x y c
  change a*d=a*b at had
  change b*d=a*b at hbd
  change a*b*d=0 at habd
  have haa : a^2=0 := atom_sq ..
  have hbb : b^2=0 := atom_sq ..
  have hdd : d^2=0 := atom_sq ..
  have hn : n^3=0 := by
    dsimp [n]
    linear_combination (68719476736*a + 14018773254144*b + 14018773254144*d + 9663676416*a*b + 1314259992576*b^2 + 1314259992576*b*d + 452984832*a*b^2 + 30802968576*b^3 + 30802968576*b^2*d + 7077888*a*b^3)*haa +
      (953276581281792*a + 21607602509053952*b + 64822807527161856*d + 44684839747584*a*b + 89369679495168*a*d)*hbb +
      (953276581281792*a + 64822807527161856*b + 21607602509053952*d + 44684839747584*a*b)*hdd +
      (1906553162563584)*habd
  have hfull : weight (FullCore.spoke x y c) =
      89470976 + 338229968*a + 22904574912*b + 22904574912*d + 6036756379929*(a*b) := by
    simp [FullCore.spoke,weight,scalar,a,b,d,hbd]; abel
  have hscale : (scalar scale : A Nat) = (1159725056:A Nat)^k * 962072674304 := by
    simp only [scalar,scale,map_mul,map_pow,map_ofNat]
  have hp := power_two (1159725056:A Nat) n hn k
  have hk : (k:A Nat) = 1065922 := by rfl
  rw [hk] at hp
  have hsmall : (64+a)*(2*1159725056^2 + 2*(1065922+2)*1159725056*n +
      (1065922+2)*(1065922+1)*n^2) =
      2*962072674304*(89470976 + 338229968*a + 22904574912*b + 22904574912*d + 6036756379929*(a*b)) := by
    dsimp [n]
    linear_combination (1230104621781557968896 + 2707300536891463434240*b + 124201846066193104896*b^2 + 19062153832701100032*a + 2592452921247349604352*d + 1787076921815728128*a*b + 121521230683469512704*b*d + 41884615355056128*a*b^2)*haa +
      (5641177556634232739069952 + 95920758086151935361024*a)*hbb +
      (5641177556634232739069952 + 88143399322409886547968*a)*hdd +
      (184064157408561821908992)*habd +
      (166605607761061129224192)*had +
      (11282355113268465478139904)*hbd
  rw [hscale,hfull]
  change (64+a)*(1159725056+4096*a+278528*b+278528*d+192*(a*b))^copies = _
  have he : (1159725056+4096*a+278528*b+278528*d+192*(a*b)) =
      1159725056+n := by dsimp [n]; ring
  rw [he]
  have distribute (x y z : A Nat) : x * ((2*y)*z) = 2*((x*y)*z) := by ring
  have hh : 2*((64+a)*(1159725056+n)^copies) =
      2*((1159725056^k*962072674304)*(89470976 + 338229968*a + 22904574912*b +
         22904574912*d + 6036756379929*(a*b))) := by
    calc
      _ = (64+a)*(2*(1159725056+n)^(k+2)) := mul_left_comm _ _ _
      _ = _ := by
        rw [hp, mul_left_comm (64+a),hsmall]
        exact distribute ..
  have hhalf : (scalar (1/2) : A Nat)*2 = 1 := by
    change (algebraMap ℝ (A Nat) (1/2))*2 = 1
    simpa only [map_mul,map_ofNat,map_one] using
      congrArg (algebraMap ℝ (A Nat)) (show (1/2:ℝ)*2=1 by norm_num)
  calc
    _ = (scalar (1/2)*2)*((64+a)*(1159725056+n)^copies) := by rw [hhalf,one_mul]
    _ = _ := by rw [mul_assoc,hh,← mul_assoc,hhalf,one_mul]

end ArborealBunkbed.Bundle
