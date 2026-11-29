import Conjectures.AyyerLinussonRavichandran.FullCertificate.Cross.S41

namespace ArborealBunkbed.FullCertificate.Cross
open WeightedMenu Alternate
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def pages40 : Array Nat := #[
0x55538000000000000000010000000000000add6c8d2000000000200200200000000400015bad91a40000004000004004000000004400557e2afc0000000800800000800000000085884ea6936900100100100100100000000210]
def r40 (j : Nat) : WeightedMenu.Entry :=
  let z := pages40[j/8]! >>> (147*(j%8))
  ⟨z%2^44, (z >>> 104)%2^43, (z >>> 44)%2^60⟩
def b40 : List Nat := [0, 50, 40]
def m40 : Menu := [(89470976,[]),(338229968,[(40,0)]),(22904574912,[(40,50)]),(22904574912,[(0,50)]),(6036756379929,[(40,50),(0,50)])]
def ps40 := m40 :: ps41
private theorem v40_0 : ∀ j, 0 ≤ j → j < 5 → (WeightedMenu.check m40 b40 b41 r40 r41 1) j = true :=
  Certificate.checks_sound (a := 0) (n := 5) (by decide +kernel)
theorem g40 : ∀ j < 5, WeightedMenu.raw ps40 (reference b40 (r40 j).key) = (r40 j).value :=
  WeightedMenu.sound_step (by decide +kernel) (by decide +kernel) r40 r41 5 1
    (fun j hj ↦ v40_0 j (Nat.zero_le j) hj) g41
end ArborealBunkbed.FullCertificate.Cross
