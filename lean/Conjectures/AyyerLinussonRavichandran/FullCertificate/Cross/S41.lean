import Conjectures.AyyerLinussonRavichandran.FullCore

namespace ArborealBunkbed.FullCertificate.Cross
open WeightedMenu Alternate
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def pages41 : Array Nat := #[
0x100000000000000000000000000]
def r41 (j : Nat) : WeightedMenu.Entry :=
  let z := pages41[j/8]! >>> (105*(j%8))
  ⟨z%2^44, (z >>> 104)%2^1, (z >>> 44)%2^60⟩
def b41 : List Nat := []
def ps41 : List Menu := []
theorem g41 : ∀ j < 1, WeightedMenu.raw ps41 (reference b41 (r41 j).key) = (r41 j).value := by
  intro j hj
  have e : j=0 := by omega
  subst j
  rfl
end ArborealBunkbed.FullCertificate.Cross
