import Conjectures.AyyerLinussonRavichandran.FullCertificate.Cross.S40

namespace ArborealBunkbed.FullCertificate.Cross
open WeightedMenu Alternate
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def pages39 : Array Nat := #[
0xb3cdfc25b6d48000000000000200200000000421621e596a39c00000000000000800400000000042cf4da59fc54e00000010008010008000000180859e85f2f2354d000000400400100100000001210b10f43935e200000000a0080060020000000222167a17cbc8d534000000c00400c0040000000c442da48e3622d200000001000800800800000011085b4e9a0b26d7e900000100100100100000003210,
0x16219185b20d00000000000000c00400000000442c447906baa6000000028020010008000000080800584711faa4000000000000040040000000020000add9736e000000000000000a00800000000000016121b27770000000140100140100000000c00002cd16270c000000002802002002000000011000059a82e428e9000000400400400400000003200]
def r39 (j : Nat) : WeightedMenu.Entry :=
  let z := pages39[j/8]! >>> (159*(j%8))
  ⟨z%2^44, (z >>> 104)%2^55, (z >>> 44)%2^60⟩
def b39 : List Nat := [0, 50, 38, 39]
def m39 : Menu := [(4096,[]),(64,[(38,40)]),(64,[(39,0)]),(1,[(38,40),(39,0)])]
def ps39 := m39 :: ps40
private theorem v39_0 : ∀ j, 0 ≤ j → j < 8 → (WeightedMenu.check m39 b39 b40 r39 r40 5) j = true :=
  Certificate.checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem v39_8 : ∀ j, 8 ≤ j → j < 15 → (WeightedMenu.check m39 b39 b40 r39 r40 5) j = true :=
  Certificate.checks_sound (a := 8) (n := 7) (by decide +kernel)
theorem g39 : ∀ j < 15, WeightedMenu.raw ps39 (reference b39 (r39 j).key) = (r39 j).value :=
  WeightedMenu.sound_step (by decide +kernel) (by decide +kernel) r39 r40 15 5
    (fun j hj ↦ (Certificate.combine v39_0 v39_8) j (Nat.zero_le j) hj) g40
end ArborealBunkbed.FullCertificate.Cross
