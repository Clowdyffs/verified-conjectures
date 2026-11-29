import Conjectures.AyyerLinussonRavichandran.FullCertificate.Same.S1

namespace ArborealBunkbed.FullCertificate.Same
open WeightedMenu Alternate
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def pages0 : Array Nat := #[
0x1a14ff087e4212f0e4cfc6b14eb0c97c25522edec9333d52d11699481f706e15726f844a96575dd5c280ff28141e970f29cd0863ad1c6174504de681edcc17c860c213ec8f5be87b6bd16387549c3d857dac2ccf62deb6aa0a991f1d94d2fedb721b4e1e1aed69228f18aa53874de463a9c5457afb0000000000000000000000000000000000000000000000000000500400300200100000000000]
def r0 (j : Nat) : WeightedMenu.Entry :=
  let z := pages0[j/8]! >>> (1237*(j%8))
  ⟨z%2^44, (z >>> 104)%2^1133, (z >>> 44)%2^60⟩
def b0 : List Nat := []
def m0 : Menu := [(89470976,[]),(338229968,[(0,1)]),(22904574912,[(0,42)]),(22904574912,[(1,42)]),(6036756379929,[(0,42),(1,42)])]
def ps0 := m0 :: ps1
private theorem v0_0 : ∀ j, 0 ≤ j → j < 1 → (WeightedMenu.check m0 b0 b1 r0 r1 5) j = true :=
  Certificate.checks_sound (a := 0) (n := 1) (by decide +kernel)
theorem g0 : ∀ j < 1, WeightedMenu.raw ps0 (reference b0 (r0 j).key) = (r0 j).value :=
  WeightedMenu.sound_step (by decide +kernel) (by decide +kernel) r0 r1 1 5
    (fun j hj ↦ v0_0 j (Nat.zero_le j) hj) g1
theorem count_eq : WeightedMenu.raw (FullCore.stages true) id = 95099070957633046565773231010483424688603747560773598853352719542365034082678400827855739533574531293101486676819302742466176923199910952300640372666883352075098331951511666543307208912364902096370260414080250738275580837828504648828942574395178196138122491697629953965146724634034361857702311537982827754452985618400437346022337123570417664 := by
  rw [show FullCore.stages true = ps0 by decide +kernel]
  refine (WeightedMenu.raw_congr (g := reference b0 (r0 0).key) ?_).trans (g0 0 (by decide))
  intro x _ y _; simp [b0,reference]
end ArborealBunkbed.FullCertificate.Same
