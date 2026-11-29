import Conjectures.AyyerLinussonRavichandran.FullCertificate.Cross.S1

namespace ArborealBunkbed.FullCertificate.Cross
open WeightedMenu Alternate
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def pages0 : Array Nat := #[
0x1a14ff087e4212f0e4cfc6b14eb0c97c25522edec9333d52d11699481f706e15726f84448443df7699f729a87133fde102664b1896a24fadc1b6ea95d9f91eb810b45db7c9d447bd80a04b45270b0c19c3d8b3755d46735cf955d833ed43abaf6ddbd3cc7c43c0d17667724110fb6dba3fc9be2ada0000000000000000000000000000000000000000000000000000500400300200100000000000]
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
theorem count_eq : WeightedMenu.raw (FullCore.stages false) id = 95099070957633046565773231010483424688603747560773598853352719542365034082678400827844345731985599212771933936473915471578915339987750603367966382930046431666647953601223740910001268565490730508069440873683085845783634047444935786910520265500493658237110582340179303874820181673035364085582381542851965789623000141885221335534606637034635264 := by
  rw [show FullCore.stages false = ps0 by decide +kernel]
  refine (WeightedMenu.raw_congr (g := reference b0 (r0 0).key) ?_).trans (g0 0 (by decide))
  intro x _ y _; simp [b0,reference]
end ArborealBunkbed.FullCertificate.Cross
