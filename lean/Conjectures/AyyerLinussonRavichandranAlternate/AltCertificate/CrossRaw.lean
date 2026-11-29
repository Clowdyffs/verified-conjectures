import Conjectures.AyyerLinussonRavichandranAlternate.AltCertificate.Cross
import Conjectures.AyyerLinussonRavichandranAlternate.RawColourings

namespace ArborealBunkbed.AltCertificate.Cross.Raw
open Certificate Alternate ArborealBunkbed.AltCertificate.Cross
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
private def ps41 : List Pair := []
private def live41 : List Nat := []
private theorem good41 : ∀ i < 1, raw ps41 (reference live41 (row41 i).key) = (row41 i).value := by
  intro i hi
  have h : i = 0 := by omega
  subst i
  rfl
private def p40 : Pair := ⟨40,50,0,50⟩
private def ps40 := p40 :: ps41
private def live40 : List Nat := [0, 50, 40]
private theorem range40_0 : ∀ b, 0 ≤ b → b < 5 → (rawCheck p40 live40 live41 row40 row41 1) b = true :=
  checks_sound (a := 0) (n := 5) (by decide +kernel)
private theorem good40 : ∀ j < 5, raw ps40 (reference live40 (row40 j).key) = (row40 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row40 row41 5 1
    (fun j hi ↦ range40_0 j (Nat.zero_le j) hi) good41
private def p39 : Pair := ⟨38,40,39,0⟩
private def ps39 := p39 :: ps40
private def live39 : List Nat := [0, 50, 38, 39]
private theorem range39_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p39 live39 live40 row39 row40 5) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range39_8 : ∀ b, 8 ≤ b → b < 15 → (rawCheck p39 live39 live40 row39 row40 5) b = true :=
  checks_sound (a := 8) (n := 7) (by decide +kernel)
private theorem good39 : ∀ j < 15, raw ps39 (reference live39 (row39 j).key) = (row39 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row39 row40 15 5
    (fun j hi ↦ (Certificate.combine range39_0 range39_8) j (Nat.zero_le j) hi) good40
private def p38 : Pair := ⟨38,51,39,51⟩
private def ps38 := p38 :: ps39
private def live38 : List Nat := [0, 50, 51, 38, 39]
private theorem range38_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p38 live38 live39 row38 row39 15) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range38_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p38 live38 live39 row38 row39 15) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range38_16 : ∀ b, 16 ≤ b → b < 23 → (rawCheck p38 live38 live39 row38 row39 15) b = true :=
  checks_sound (a := 16) (n := 7) (by decide +kernel)
private theorem good38 : ∀ j < 23, raw ps38 (reference live38 (row38 j).key) = (row38 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row38 row39 23 15
    (fun j hi ↦ (Certificate.combine range38_0 (Certificate.combine range38_8 range38_16)) j (Nat.zero_le j) hi) good39
private def p37 : Pair := ⟨36,38,37,39⟩
private def ps37 := p37 :: ps38
private def live37 : List Nat := [0, 50, 51, 36, 37]
private theorem range37_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p37 live37 live38 row37 row38 23) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range37_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p37 live37 live38 row37 row38 23) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range37_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p37 live37 live38 row37 row38 23) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range37_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p37 live37 live38 row37 row38 23) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range37_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p37 live37 live38 row37 row38 23) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range37_40 : ∀ b, 40 ≤ b → b < 47 → (rawCheck p37 live37 live38 row37 row38 23) b = true :=
  checks_sound (a := 40) (n := 7) (by decide +kernel)
private theorem good37 : ∀ j < 47, raw ps37 (reference live37 (row37 j).key) = (row37 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row37 row38 47 23
    (fun j hi ↦ (Certificate.combine (Certificate.combine range37_0 (Certificate.combine range37_8 range37_16)) (Certificate.combine range37_24 (Certificate.combine range37_32 range37_40))) j (Nat.zero_le j) hi) good38
private def p36 : Pair := ⟨36,44,37,44⟩
private def ps36 := p36 :: ps37
private def live36 : List Nat := [0, 44, 50, 51, 36, 37]
private theorem range36_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p36 live36 live37 row36 row37 47) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range36_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p36 live36 live37 row36 row37 47) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range36_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p36 live36 live37 row36 row37 47) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range36_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p36 live36 live37 row36 row37 47) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range36_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p36 live36 live37 row36 row37 47) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range36_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p36 live36 live37 row36 row37 47) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range36_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p36 live36 live37 row36 row37 47) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range36_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p36 live36 live37 row36 row37 47) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range36_64 : ∀ b, 64 ≤ b → b < 70 → (rawCheck p36 live36 live37 row36 row37 47) b = true :=
  checks_sound (a := 64) (n := 6) (by decide +kernel)
private theorem good36 : ∀ j < 70, raw ps36 (reference live36 (row36 j).key) = (row36 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row36 row37 70 47
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine range36_0 range36_8) (Certificate.combine range36_16 range36_24)) (Certificate.combine (Certificate.combine range36_32 range36_40) (Certificate.combine range36_48 (Certificate.combine range36_56 range36_64)))) j (Nat.zero_le j) hi) good37
private def p35 : Pair := ⟨34,36,35,37⟩
private def ps35 := p35 :: ps36
private def live35 : List Nat := [0, 44, 50, 51, 34, 35]
private theorem range35_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range35_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range35_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range35_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range35_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range35_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range35_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range35_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range35_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range35_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range35_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range35_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range35_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range35_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range35_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range35_120 : ∀ b, 120 ≤ b → b < 127 → (rawCheck p35 live35 live36 row35 row36 70) b = true :=
  checks_sound (a := 120) (n := 7) (by decide +kernel)
private theorem good35 : ∀ j < 127, raw ps35 (reference live35 (row35 j).key) = (row35 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row35 row36 127 70
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range35_0 range35_8) (Certificate.combine range35_16 range35_24)) (Certificate.combine (Certificate.combine range35_32 range35_40) (Certificate.combine range35_48 range35_56))) (Certificate.combine (Certificate.combine (Certificate.combine range35_64 range35_72) (Certificate.combine range35_80 range35_88)) (Certificate.combine (Certificate.combine range35_96 range35_104) (Certificate.combine range35_112 range35_120)))) j (Nat.zero_le j) hi) good36
private def p34 : Pair := ⟨34,49,35,49⟩
private def ps34 := p34 :: ps35
private def live34 : List Nat := [0, 44, 49, 50, 51, 34, 35]
private theorem range34_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range34_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range34_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range34_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range34_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range34_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range34_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range34_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range34_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range34_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range34_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range34_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range34_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range34_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range34_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range34_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range34_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range34_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range34_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range34_152 : ∀ b, 152 ≤ b → b < 157 → (rawCheck p34 live34 live35 row34 row35 127) b = true :=
  checks_sound (a := 152) (n := 5) (by decide +kernel)
private theorem good34 : ∀ j < 157, raw ps34 (reference live34 (row34 j).key) = (row34 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row34 row35 157 127
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range34_0 range34_8) (Certificate.combine range34_16 (Certificate.combine range34_24 range34_32))) (Certificate.combine (Certificate.combine range34_40 range34_48) (Certificate.combine range34_56 (Certificate.combine range34_64 range34_72)))) (Certificate.combine (Certificate.combine (Certificate.combine range34_80 range34_88) (Certificate.combine range34_96 (Certificate.combine range34_104 range34_112))) (Certificate.combine (Certificate.combine range34_120 range34_128) (Certificate.combine range34_136 (Certificate.combine range34_144 range34_152))))) j (Nat.zero_le j) hi) good35
private def p33 : Pair := ⟨32,34,33,35⟩
private def ps33 := p33 :: ps34
private def live33 : List Nat := [0, 44, 49, 50, 32, 33, 51]
private theorem range33_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range33_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range33_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range33_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range33_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range33_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range33_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range33_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range33_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range33_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range33_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range33_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range33_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range33_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range33_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p33 live33 live34 row33 row34 157) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem good33 : ∀ j < 120, raw ps33 (reference live33 (row33 j).key) = (row33 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row33 row34 120 157
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine range33_0 (Certificate.combine range33_8 range33_16)) (Certificate.combine (Certificate.combine range33_24 range33_32) (Certificate.combine range33_40 range33_48))) (Certificate.combine (Certificate.combine (Certificate.combine range33_56 range33_64) (Certificate.combine range33_72 range33_80)) (Certificate.combine (Certificate.combine range33_88 range33_96) (Certificate.combine range33_104 range33_112)))) j (Nat.zero_le j) hi) good34
private def p32 : Pair := ⟨32,51,33,51⟩
private def ps32 := p32 :: ps33
private def live32 : List Nat := [0, 44, 49, 50, 32, 33]
private theorem range32_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p32 live32 live33 row32 row33 120) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range32_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p32 live32 live33 row32 row33 120) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range32_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p32 live32 live33 row32 row33 120) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range32_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p32 live32 live33 row32 row33 120) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range32_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p32 live32 live33 row32 row33 120) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range32_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p32 live32 live33 row32 row33 120) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range32_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p32 live32 live33 row32 row33 120) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range32_56 : ∀ b, 56 ≤ b → b < 60 → (rawCheck p32 live32 live33 row32 row33 120) b = true :=
  checks_sound (a := 56) (n := 4) (by decide +kernel)
private theorem good32 : ∀ j < 60, raw ps32 (reference live32 (row32 j).key) = (row32 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row32 row33 60 120
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine range32_0 range32_8) (Certificate.combine range32_16 range32_24)) (Certificate.combine (Certificate.combine range32_32 range32_40) (Certificate.combine range32_48 range32_56))) j (Nat.zero_le j) hi) good33
private def p31 : Pair := ⟨30,32,31,33⟩
private def ps31 := p31 :: ps32
private def live31 : List Nat := [0, 44, 49, 30, 31, 50]
private theorem range31_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p31 live31 live32 row31 row32 60) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range31_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p31 live31 live32 row31 row32 60) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range31_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p31 live31 live32 row31 row32 60) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range31_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p31 live31 live32 row31 row32 60) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range31_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p31 live31 live32 row31 row32 60) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range31_40 : ∀ b, 40 ≤ b → b < 46 → (rawCheck p31 live31 live32 row31 row32 60) b = true :=
  checks_sound (a := 40) (n := 6) (by decide +kernel)
private theorem good31 : ∀ j < 46, raw ps31 (reference live31 (row31 j).key) = (row31 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row31 row32 46 60
    (fun j hi ↦ (Certificate.combine (Certificate.combine range31_0 (Certificate.combine range31_8 range31_16)) (Certificate.combine range31_24 (Certificate.combine range31_32 range31_40))) j (Nat.zero_le j) hi) good32
private def p30 : Pair := ⟨30,50,31,50⟩
private def ps30 := p30 :: ps31
private def live30 : List Nat := [0, 44, 49, 30, 31]
private theorem range30_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p30 live30 live31 row30 row31 46) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range30_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p30 live30 live31 row30 row31 46) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range30_16 : ∀ b, 16 ≤ b → b < 23 → (rawCheck p30 live30 live31 row30 row31 46) b = true :=
  checks_sound (a := 16) (n := 7) (by decide +kernel)
private theorem good30 : ∀ j < 23, raw ps30 (reference live30 (row30 j).key) = (row30 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row30 row31 23 46
    (fun j hi ↦ (Certificate.combine range30_0 (Certificate.combine range30_8 range30_16)) j (Nat.zero_le j) hi) good31
private def p29 : Pair := ⟨28,30,29,31⟩
private def ps29 := p29 :: ps30
private def live29 : List Nat := [0, 44, 49, 28, 29]
private theorem range29_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p29 live29 live30 row29 row30 23) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range29_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p29 live29 live30 row29 row30 23) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range29_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p29 live29 live30 row29 row30 23) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range29_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p29 live29 live30 row29 row30 23) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range29_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p29 live29 live30 row29 row30 23) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range29_40 : ∀ b, 40 ≤ b → b < 47 → (rawCheck p29 live29 live30 row29 row30 23) b = true :=
  checks_sound (a := 40) (n := 7) (by decide +kernel)
private theorem good29 : ∀ j < 47, raw ps29 (reference live29 (row29 j).key) = (row29 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row29 row30 47 23
    (fun j hi ↦ (Certificate.combine (Certificate.combine range29_0 (Certificate.combine range29_8 range29_16)) (Certificate.combine range29_24 (Certificate.combine range29_32 range29_40))) j (Nat.zero_le j) hi) good30
private def p28 : Pair := ⟨28,46,29,46⟩
private def ps28 := p28 :: ps29
private def live28 : List Nat := [0, 44, 46, 49, 28, 29]
private theorem range28_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p28 live28 live29 row28 row29 47) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range28_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p28 live28 live29 row28 row29 47) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range28_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p28 live28 live29 row28 row29 47) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range28_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p28 live28 live29 row28 row29 47) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range28_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p28 live28 live29 row28 row29 47) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range28_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p28 live28 live29 row28 row29 47) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range28_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p28 live28 live29 row28 row29 47) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range28_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p28 live28 live29 row28 row29 47) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range28_64 : ∀ b, 64 ≤ b → b < 70 → (rawCheck p28 live28 live29 row28 row29 47) b = true :=
  checks_sound (a := 64) (n := 6) (by decide +kernel)
private theorem good28 : ∀ j < 70, raw ps28 (reference live28 (row28 j).key) = (row28 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row28 row29 70 47
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine range28_0 range28_8) (Certificate.combine range28_16 range28_24)) (Certificate.combine (Certificate.combine range28_32 range28_40) (Certificate.combine range28_48 (Certificate.combine range28_56 range28_64)))) j (Nat.zero_le j) hi) good29
private def p27 : Pair := ⟨26,28,27,29⟩
private def ps27 := p27 :: ps28
private def live27 : List Nat := [0, 44, 46, 49, 26, 27]
private theorem range27_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range27_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range27_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range27_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range27_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range27_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range27_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range27_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range27_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range27_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range27_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range27_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range27_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range27_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range27_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range27_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range27_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range27_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range27_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p27 live27 live28 row27 row28 70) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem good27 : ∀ j < 152, raw ps27 (reference live27 (row27 j).key) = (row27 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row27 row28 152 70
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range27_0 range27_8) (Certificate.combine range27_16 range27_24)) (Certificate.combine (Certificate.combine range27_32 range27_40) (Certificate.combine range27_48 (Certificate.combine range27_56 range27_64)))) (Certificate.combine (Certificate.combine (Certificate.combine range27_72 range27_80) (Certificate.combine range27_88 (Certificate.combine range27_96 range27_104))) (Certificate.combine (Certificate.combine range27_112 range27_120) (Certificate.combine range27_128 (Certificate.combine range27_136 range27_144))))) j (Nat.zero_le j) hi) good28
private def p26 : Pair := ⟨26,47,27,47⟩
private def ps26 := p26 :: ps27
private def live26 : List Nat := [0, 44, 46, 47, 49, 26, 27]
private theorem range26_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range26_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range26_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range26_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range26_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range26_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range26_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range26_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range26_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range26_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range26_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range26_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range26_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range26_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range26_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range26_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range26_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range26_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range26_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range26_152 : ∀ b, 152 ≤ b → b < 160 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 152) (n := 8) (by decide +kernel)
private theorem range26_160 : ∀ b, 160 ≤ b → b < 168 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 160) (n := 8) (by decide +kernel)
private theorem range26_168 : ∀ b, 168 ≤ b → b < 176 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 168) (n := 8) (by decide +kernel)
private theorem range26_176 : ∀ b, 176 ≤ b → b < 184 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 176) (n := 8) (by decide +kernel)
private theorem range26_184 : ∀ b, 184 ≤ b → b < 192 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 184) (n := 8) (by decide +kernel)
private theorem range26_192 : ∀ b, 192 ≤ b → b < 200 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 192) (n := 8) (by decide +kernel)
private theorem range26_200 : ∀ b, 200 ≤ b → b < 208 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 200) (n := 8) (by decide +kernel)
private theorem range26_208 : ∀ b, 208 ≤ b → b < 216 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 208) (n := 8) (by decide +kernel)
private theorem range26_216 : ∀ b, 216 ≤ b → b < 222 → (rawCheck p26 live26 live27 row26 row27 152) b = true :=
  checks_sound (a := 216) (n := 6) (by decide +kernel)
private theorem good26 : ∀ j < 222, raw ps26 (reference live26 (row26 j).key) = (row26 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row26 row27 222 152
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range26_0 (Certificate.combine range26_8 range26_16)) (Certificate.combine (Certificate.combine range26_24 range26_32) (Certificate.combine range26_40 range26_48))) (Certificate.combine (Certificate.combine range26_56 (Certificate.combine range26_64 range26_72)) (Certificate.combine (Certificate.combine range26_80 range26_88) (Certificate.combine range26_96 range26_104)))) (Certificate.combine (Certificate.combine (Certificate.combine range26_112 (Certificate.combine range26_120 range26_128)) (Certificate.combine (Certificate.combine range26_136 range26_144) (Certificate.combine range26_152 range26_160))) (Certificate.combine (Certificate.combine range26_168 (Certificate.combine range26_176 range26_184)) (Certificate.combine (Certificate.combine range26_192 range26_200) (Certificate.combine range26_208 range26_216))))) j (Nat.zero_le j) hi) good27
private def p25 : Pair := ⟨24,26,25,27⟩
private def ps25 := p25 :: ps26
private def live25 : List Nat := [0, 44, 46, 47, 49, 24, 25]
private theorem range25_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range25_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range25_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range25_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range25_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range25_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range25_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range25_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range25_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range25_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range25_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range25_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range25_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range25_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range25_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range25_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range25_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range25_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range25_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range25_152 : ∀ b, 152 ≤ b → b < 160 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 152) (n := 8) (by decide +kernel)
private theorem range25_160 : ∀ b, 160 ≤ b → b < 168 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 160) (n := 8) (by decide +kernel)
private theorem range25_168 : ∀ b, 168 ≤ b → b < 176 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 168) (n := 8) (by decide +kernel)
private theorem range25_176 : ∀ b, 176 ≤ b → b < 184 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 176) (n := 8) (by decide +kernel)
private theorem range25_184 : ∀ b, 184 ≤ b → b < 192 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 184) (n := 8) (by decide +kernel)
private theorem range25_192 : ∀ b, 192 ≤ b → b < 200 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 192) (n := 8) (by decide +kernel)
private theorem range25_200 : ∀ b, 200 ≤ b → b < 208 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 200) (n := 8) (by decide +kernel)
private theorem range25_208 : ∀ b, 208 ≤ b → b < 216 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 208) (n := 8) (by decide +kernel)
private theorem range25_216 : ∀ b, 216 ≤ b → b < 224 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 216) (n := 8) (by decide +kernel)
private theorem range25_224 : ∀ b, 224 ≤ b → b < 232 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 224) (n := 8) (by decide +kernel)
private theorem range25_232 : ∀ b, 232 ≤ b → b < 240 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 232) (n := 8) (by decide +kernel)
private theorem range25_240 : ∀ b, 240 ≤ b → b < 248 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 240) (n := 8) (by decide +kernel)
private theorem range25_248 : ∀ b, 248 ≤ b → b < 256 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 248) (n := 8) (by decide +kernel)
private theorem range25_256 : ∀ b, 256 ≤ b → b < 264 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 256) (n := 8) (by decide +kernel)
private theorem range25_264 : ∀ b, 264 ≤ b → b < 272 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 264) (n := 8) (by decide +kernel)
private theorem range25_272 : ∀ b, 272 ≤ b → b < 280 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 272) (n := 8) (by decide +kernel)
private theorem range25_280 : ∀ b, 280 ≤ b → b < 288 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 280) (n := 8) (by decide +kernel)
private theorem range25_288 : ∀ b, 288 ≤ b → b < 296 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 288) (n := 8) (by decide +kernel)
private theorem range25_296 : ∀ b, 296 ≤ b → b < 304 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 296) (n := 8) (by decide +kernel)
private theorem range25_304 : ∀ b, 304 ≤ b → b < 312 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 304) (n := 8) (by decide +kernel)
private theorem range25_312 : ∀ b, 312 ≤ b → b < 320 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 312) (n := 8) (by decide +kernel)
private theorem range25_320 : ∀ b, 320 ≤ b → b < 328 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 320) (n := 8) (by decide +kernel)
private theorem range25_328 : ∀ b, 328 ≤ b → b < 336 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 328) (n := 8) (by decide +kernel)
private theorem range25_336 : ∀ b, 336 ≤ b → b < 344 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 336) (n := 8) (by decide +kernel)
private theorem range25_344 : ∀ b, 344 ≤ b → b < 352 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 344) (n := 8) (by decide +kernel)
private theorem range25_352 : ∀ b, 352 ≤ b → b < 360 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 352) (n := 8) (by decide +kernel)
private theorem range25_360 : ∀ b, 360 ≤ b → b < 368 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 360) (n := 8) (by decide +kernel)
private theorem range25_368 : ∀ b, 368 ≤ b → b < 376 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 368) (n := 8) (by decide +kernel)
private theorem range25_376 : ∀ b, 376 ≤ b → b < 384 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 376) (n := 8) (by decide +kernel)
private theorem range25_384 : ∀ b, 384 ≤ b → b < 392 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 384) (n := 8) (by decide +kernel)
private theorem range25_392 : ∀ b, 392 ≤ b → b < 400 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 392) (n := 8) (by decide +kernel)
private theorem range25_400 : ∀ b, 400 ≤ b → b < 408 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 400) (n := 8) (by decide +kernel)
private theorem range25_408 : ∀ b, 408 ≤ b → b < 416 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 408) (n := 8) (by decide +kernel)
private theorem range25_416 : ∀ b, 416 ≤ b → b < 424 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 416) (n := 8) (by decide +kernel)
private theorem range25_424 : ∀ b, 424 ≤ b → b < 432 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 424) (n := 8) (by decide +kernel)
private theorem range25_432 : ∀ b, 432 ≤ b → b < 440 → (rawCheck p25 live25 live26 row25 row26 222) b = true :=
  checks_sound (a := 432) (n := 8) (by decide +kernel)
private theorem good25 : ∀ j < 440, raw ps25 (reference live25 (row25 j).key) = (row25 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row25 row26 440 222
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range25_0 (Certificate.combine range25_8 range25_16)) (Certificate.combine range25_24 (Certificate.combine range25_32 range25_40))) (Certificate.combine (Certificate.combine range25_48 (Certificate.combine range25_56 range25_64)) (Certificate.combine (Certificate.combine range25_72 range25_80) (Certificate.combine range25_88 range25_96)))) (Certificate.combine (Certificate.combine (Certificate.combine range25_104 (Certificate.combine range25_112 range25_120)) (Certificate.combine (Certificate.combine range25_128 range25_136) (Certificate.combine range25_144 range25_152))) (Certificate.combine (Certificate.combine range25_160 (Certificate.combine range25_168 range25_176)) (Certificate.combine (Certificate.combine range25_184 range25_192) (Certificate.combine range25_200 range25_208))))) (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range25_216 (Certificate.combine range25_224 range25_232)) (Certificate.combine (Certificate.combine range25_240 range25_248) (Certificate.combine range25_256 range25_264))) (Certificate.combine (Certificate.combine range25_272 (Certificate.combine range25_280 range25_288)) (Certificate.combine (Certificate.combine range25_296 range25_304) (Certificate.combine range25_312 range25_320)))) (Certificate.combine (Certificate.combine (Certificate.combine range25_328 (Certificate.combine range25_336 range25_344)) (Certificate.combine (Certificate.combine range25_352 range25_360) (Certificate.combine range25_368 range25_376))) (Certificate.combine (Certificate.combine range25_384 (Certificate.combine range25_392 range25_400)) (Certificate.combine (Certificate.combine range25_408 range25_416) (Certificate.combine range25_424 range25_432)))))) j (Nat.zero_le j) hi) good26
private def p24 : Pair := ⟨24,48,25,48⟩
private def ps24 := p24 :: ps25
private def live24 : List Nat := [0, 44, 46, 47, 48, 49, 24, 25]
private theorem range24_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range24_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range24_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range24_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range24_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range24_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range24_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range24_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range24_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range24_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range24_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range24_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range24_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range24_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range24_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range24_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range24_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range24_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range24_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range24_152 : ∀ b, 152 ≤ b → b < 160 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 152) (n := 8) (by decide +kernel)
private theorem range24_160 : ∀ b, 160 ≤ b → b < 168 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 160) (n := 8) (by decide +kernel)
private theorem range24_168 : ∀ b, 168 ≤ b → b < 176 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 168) (n := 8) (by decide +kernel)
private theorem range24_176 : ∀ b, 176 ≤ b → b < 184 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 176) (n := 8) (by decide +kernel)
private theorem range24_184 : ∀ b, 184 ≤ b → b < 192 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 184) (n := 8) (by decide +kernel)
private theorem range24_192 : ∀ b, 192 ≤ b → b < 200 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 192) (n := 8) (by decide +kernel)
private theorem range24_200 : ∀ b, 200 ≤ b → b < 208 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 200) (n := 8) (by decide +kernel)
private theorem range24_208 : ∀ b, 208 ≤ b → b < 216 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 208) (n := 8) (by decide +kernel)
private theorem range24_216 : ∀ b, 216 ≤ b → b < 224 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 216) (n := 8) (by decide +kernel)
private theorem range24_224 : ∀ b, 224 ≤ b → b < 232 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 224) (n := 8) (by decide +kernel)
private theorem range24_232 : ∀ b, 232 ≤ b → b < 240 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 232) (n := 8) (by decide +kernel)
private theorem range24_240 : ∀ b, 240 ≤ b → b < 248 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 240) (n := 8) (by decide +kernel)
private theorem range24_248 : ∀ b, 248 ≤ b → b < 256 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 248) (n := 8) (by decide +kernel)
private theorem range24_256 : ∀ b, 256 ≤ b → b < 264 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 256) (n := 8) (by decide +kernel)
private theorem range24_264 : ∀ b, 264 ≤ b → b < 272 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 264) (n := 8) (by decide +kernel)
private theorem range24_272 : ∀ b, 272 ≤ b → b < 280 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 272) (n := 8) (by decide +kernel)
private theorem range24_280 : ∀ b, 280 ≤ b → b < 288 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 280) (n := 8) (by decide +kernel)
private theorem range24_288 : ∀ b, 288 ≤ b → b < 296 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 288) (n := 8) (by decide +kernel)
private theorem range24_296 : ∀ b, 296 ≤ b → b < 304 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 296) (n := 8) (by decide +kernel)
private theorem range24_304 : ∀ b, 304 ≤ b → b < 312 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 304) (n := 8) (by decide +kernel)
private theorem range24_312 : ∀ b, 312 ≤ b → b < 320 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 312) (n := 8) (by decide +kernel)
private theorem range24_320 : ∀ b, 320 ≤ b → b < 328 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 320) (n := 8) (by decide +kernel)
private theorem range24_328 : ∀ b, 328 ≤ b → b < 336 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 328) (n := 8) (by decide +kernel)
private theorem range24_336 : ∀ b, 336 ≤ b → b < 344 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 336) (n := 8) (by decide +kernel)
private theorem range24_344 : ∀ b, 344 ≤ b → b < 352 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 344) (n := 8) (by decide +kernel)
private theorem range24_352 : ∀ b, 352 ≤ b → b < 360 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 352) (n := 8) (by decide +kernel)
private theorem range24_360 : ∀ b, 360 ≤ b → b < 368 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 360) (n := 8) (by decide +kernel)
private theorem range24_368 : ∀ b, 368 ≤ b → b < 376 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 368) (n := 8) (by decide +kernel)
private theorem range24_376 : ∀ b, 376 ≤ b → b < 384 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 376) (n := 8) (by decide +kernel)
private theorem range24_384 : ∀ b, 384 ≤ b → b < 392 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 384) (n := 8) (by decide +kernel)
private theorem range24_392 : ∀ b, 392 ≤ b → b < 400 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 392) (n := 8) (by decide +kernel)
private theorem range24_400 : ∀ b, 400 ≤ b → b < 408 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 400) (n := 8) (by decide +kernel)
private theorem range24_408 : ∀ b, 408 ≤ b → b < 416 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 408) (n := 8) (by decide +kernel)
private theorem range24_416 : ∀ b, 416 ≤ b → b < 424 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 416) (n := 8) (by decide +kernel)
private theorem range24_424 : ∀ b, 424 ≤ b → b < 432 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 424) (n := 8) (by decide +kernel)
private theorem range24_432 : ∀ b, 432 ≤ b → b < 440 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 432) (n := 8) (by decide +kernel)
private theorem range24_440 : ∀ b, 440 ≤ b → b < 448 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 440) (n := 8) (by decide +kernel)
private theorem range24_448 : ∀ b, 448 ≤ b → b < 456 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 448) (n := 8) (by decide +kernel)
private theorem range24_456 : ∀ b, 456 ≤ b → b < 464 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 456) (n := 8) (by decide +kernel)
private theorem range24_464 : ∀ b, 464 ≤ b → b < 472 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 464) (n := 8) (by decide +kernel)
private theorem range24_472 : ∀ b, 472 ≤ b → b < 480 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 472) (n := 8) (by decide +kernel)
private theorem range24_480 : ∀ b, 480 ≤ b → b < 488 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 480) (n := 8) (by decide +kernel)
private theorem range24_488 : ∀ b, 488 ≤ b → b < 496 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 488) (n := 8) (by decide +kernel)
private theorem range24_496 : ∀ b, 496 ≤ b → b < 504 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 496) (n := 8) (by decide +kernel)
private theorem range24_504 : ∀ b, 504 ≤ b → b < 512 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 504) (n := 8) (by decide +kernel)
private theorem range24_512 : ∀ b, 512 ≤ b → b < 520 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 512) (n := 8) (by decide +kernel)
private theorem range24_520 : ∀ b, 520 ≤ b → b < 528 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 520) (n := 8) (by decide +kernel)
private theorem range24_528 : ∀ b, 528 ≤ b → b < 536 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 528) (n := 8) (by decide +kernel)
private theorem range24_536 : ∀ b, 536 ≤ b → b < 544 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 536) (n := 8) (by decide +kernel)
private theorem range24_544 : ∀ b, 544 ≤ b → b < 552 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 544) (n := 8) (by decide +kernel)
private theorem range24_552 : ∀ b, 552 ≤ b → b < 560 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 552) (n := 8) (by decide +kernel)
private theorem range24_560 : ∀ b, 560 ≤ b → b < 568 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 560) (n := 8) (by decide +kernel)
private theorem range24_568 : ∀ b, 568 ≤ b → b < 571 → (rawCheck p24 live24 live25 row24 row25 440) b = true :=
  checks_sound (a := 568) (n := 3) (by decide +kernel)
private theorem good24 : ∀ j < 571, raw ps24 (reference live24 (row24 j).key) = (row24 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row24 row25 571 440
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range24_0 range24_8) (Certificate.combine range24_16 range24_24)) (Certificate.combine (Certificate.combine range24_32 range24_40) (Certificate.combine range24_48 (Certificate.combine range24_56 range24_64)))) (Certificate.combine (Certificate.combine (Certificate.combine range24_72 range24_80) (Certificate.combine range24_88 range24_96)) (Certificate.combine (Certificate.combine range24_104 range24_112) (Certificate.combine range24_120 (Certificate.combine range24_128 range24_136))))) (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range24_144 range24_152) (Certificate.combine range24_160 range24_168)) (Certificate.combine (Certificate.combine range24_176 range24_184) (Certificate.combine range24_192 (Certificate.combine range24_200 range24_208)))) (Certificate.combine (Certificate.combine (Certificate.combine range24_216 range24_224) (Certificate.combine range24_232 range24_240)) (Certificate.combine (Certificate.combine range24_248 range24_256) (Certificate.combine range24_264 (Certificate.combine range24_272 range24_280)))))) (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range24_288 range24_296) (Certificate.combine range24_304 range24_312)) (Certificate.combine (Certificate.combine range24_320 range24_328) (Certificate.combine range24_336 (Certificate.combine range24_344 range24_352)))) (Certificate.combine (Certificate.combine (Certificate.combine range24_360 range24_368) (Certificate.combine range24_376 range24_384)) (Certificate.combine (Certificate.combine range24_392 range24_400) (Certificate.combine range24_408 (Certificate.combine range24_416 range24_424))))) (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range24_432 range24_440) (Certificate.combine range24_448 range24_456)) (Certificate.combine (Certificate.combine range24_464 range24_472) (Certificate.combine range24_480 (Certificate.combine range24_488 range24_496)))) (Certificate.combine (Certificate.combine (Certificate.combine range24_504 range24_512) (Certificate.combine range24_520 range24_528)) (Certificate.combine (Certificate.combine range24_536 range24_544) (Certificate.combine range24_552 (Certificate.combine range24_560 range24_568))))))) j (Nat.zero_le j) hi) good25
private def p23 : Pair := ⟨22,24,23,25⟩
private def ps23 := p23 :: ps24
private def live23 : List Nat := [0, 44, 46, 47, 48, 22, 23, 49]
private theorem range23_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range23_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range23_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range23_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range23_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range23_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range23_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range23_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range23_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range23_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range23_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range23_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range23_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range23_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range23_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range23_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range23_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range23_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range23_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range23_152 : ∀ b, 152 ≤ b → b < 160 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 152) (n := 8) (by decide +kernel)
private theorem range23_160 : ∀ b, 160 ≤ b → b < 168 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 160) (n := 8) (by decide +kernel)
private theorem range23_168 : ∀ b, 168 ≤ b → b < 176 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 168) (n := 8) (by decide +kernel)
private theorem range23_176 : ∀ b, 176 ≤ b → b < 184 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 176) (n := 8) (by decide +kernel)
private theorem range23_184 : ∀ b, 184 ≤ b → b < 192 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 184) (n := 8) (by decide +kernel)
private theorem range23_192 : ∀ b, 192 ≤ b → b < 200 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 192) (n := 8) (by decide +kernel)
private theorem range23_200 : ∀ b, 200 ≤ b → b < 208 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 200) (n := 8) (by decide +kernel)
private theorem range23_208 : ∀ b, 208 ≤ b → b < 216 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 208) (n := 8) (by decide +kernel)
private theorem range23_216 : ∀ b, 216 ≤ b → b < 224 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 216) (n := 8) (by decide +kernel)
private theorem range23_224 : ∀ b, 224 ≤ b → b < 232 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 224) (n := 8) (by decide +kernel)
private theorem range23_232 : ∀ b, 232 ≤ b → b < 240 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 232) (n := 8) (by decide +kernel)
private theorem range23_240 : ∀ b, 240 ≤ b → b < 248 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 240) (n := 8) (by decide +kernel)
private theorem range23_248 : ∀ b, 248 ≤ b → b < 256 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 248) (n := 8) (by decide +kernel)
private theorem range23_256 : ∀ b, 256 ≤ b → b < 264 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 256) (n := 8) (by decide +kernel)
private theorem range23_264 : ∀ b, 264 ≤ b → b < 272 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 264) (n := 8) (by decide +kernel)
private theorem range23_272 : ∀ b, 272 ≤ b → b < 280 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 272) (n := 8) (by decide +kernel)
private theorem range23_280 : ∀ b, 280 ≤ b → b < 288 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 280) (n := 8) (by decide +kernel)
private theorem range23_288 : ∀ b, 288 ≤ b → b < 296 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 288) (n := 8) (by decide +kernel)
private theorem range23_296 : ∀ b, 296 ≤ b → b < 304 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 296) (n := 8) (by decide +kernel)
private theorem range23_304 : ∀ b, 304 ≤ b → b < 312 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 304) (n := 8) (by decide +kernel)
private theorem range23_312 : ∀ b, 312 ≤ b → b < 320 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 312) (n := 8) (by decide +kernel)
private theorem range23_320 : ∀ b, 320 ≤ b → b < 328 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 320) (n := 8) (by decide +kernel)
private theorem range23_328 : ∀ b, 328 ≤ b → b < 336 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 328) (n := 8) (by decide +kernel)
private theorem range23_336 : ∀ b, 336 ≤ b → b < 344 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 336) (n := 8) (by decide +kernel)
private theorem range23_344 : ∀ b, 344 ≤ b → b < 352 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 344) (n := 8) (by decide +kernel)
private theorem range23_352 : ∀ b, 352 ≤ b → b < 360 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 352) (n := 8) (by decide +kernel)
private theorem range23_360 : ∀ b, 360 ≤ b → b < 368 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 360) (n := 8) (by decide +kernel)
private theorem range23_368 : ∀ b, 368 ≤ b → b < 376 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 368) (n := 8) (by decide +kernel)
private theorem range23_376 : ∀ b, 376 ≤ b → b < 384 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 376) (n := 8) (by decide +kernel)
private theorem range23_384 : ∀ b, 384 ≤ b → b < 392 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 384) (n := 8) (by decide +kernel)
private theorem range23_392 : ∀ b, 392 ≤ b → b < 400 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 392) (n := 8) (by decide +kernel)
private theorem range23_400 : ∀ b, 400 ≤ b → b < 408 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 400) (n := 8) (by decide +kernel)
private theorem range23_408 : ∀ b, 408 ≤ b → b < 416 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 408) (n := 8) (by decide +kernel)
private theorem range23_416 : ∀ b, 416 ≤ b → b < 424 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 416) (n := 8) (by decide +kernel)
private theorem range23_424 : ∀ b, 424 ≤ b → b < 432 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 424) (n := 8) (by decide +kernel)
private theorem range23_432 : ∀ b, 432 ≤ b → b < 440 → (rawCheck p23 live23 live24 row23 row24 571) b = true :=
  checks_sound (a := 432) (n := 8) (by decide +kernel)
private theorem good23 : ∀ j < 440, raw ps23 (reference live23 (row23 j).key) = (row23 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row23 row24 440 571
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range23_0 (Certificate.combine range23_8 range23_16)) (Certificate.combine range23_24 (Certificate.combine range23_32 range23_40))) (Certificate.combine (Certificate.combine range23_48 (Certificate.combine range23_56 range23_64)) (Certificate.combine (Certificate.combine range23_72 range23_80) (Certificate.combine range23_88 range23_96)))) (Certificate.combine (Certificate.combine (Certificate.combine range23_104 (Certificate.combine range23_112 range23_120)) (Certificate.combine (Certificate.combine range23_128 range23_136) (Certificate.combine range23_144 range23_152))) (Certificate.combine (Certificate.combine range23_160 (Certificate.combine range23_168 range23_176)) (Certificate.combine (Certificate.combine range23_184 range23_192) (Certificate.combine range23_200 range23_208))))) (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range23_216 (Certificate.combine range23_224 range23_232)) (Certificate.combine (Certificate.combine range23_240 range23_248) (Certificate.combine range23_256 range23_264))) (Certificate.combine (Certificate.combine range23_272 (Certificate.combine range23_280 range23_288)) (Certificate.combine (Certificate.combine range23_296 range23_304) (Certificate.combine range23_312 range23_320)))) (Certificate.combine (Certificate.combine (Certificate.combine range23_328 (Certificate.combine range23_336 range23_344)) (Certificate.combine (Certificate.combine range23_352 range23_360) (Certificate.combine range23_368 range23_376))) (Certificate.combine (Certificate.combine range23_384 (Certificate.combine range23_392 range23_400)) (Certificate.combine (Certificate.combine range23_408 range23_416) (Certificate.combine range23_424 range23_432)))))) j (Nat.zero_le j) hi) good24
private def p22 : Pair := ⟨22,49,23,49⟩
private def ps22 := p22 :: ps23
private def live22 : List Nat := [0, 44, 46, 47, 48, 22, 23]
private theorem range22_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range22_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range22_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range22_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range22_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range22_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range22_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range22_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range22_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range22_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range22_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range22_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range22_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range22_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range22_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range22_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range22_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range22_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range22_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range22_152 : ∀ b, 152 ≤ b → b < 160 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 152) (n := 8) (by decide +kernel)
private theorem range22_160 : ∀ b, 160 ≤ b → b < 168 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 160) (n := 8) (by decide +kernel)
private theorem range22_168 : ∀ b, 168 ≤ b → b < 176 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 168) (n := 8) (by decide +kernel)
private theorem range22_176 : ∀ b, 176 ≤ b → b < 184 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 176) (n := 8) (by decide +kernel)
private theorem range22_184 : ∀ b, 184 ≤ b → b < 192 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 184) (n := 8) (by decide +kernel)
private theorem range22_192 : ∀ b, 192 ≤ b → b < 200 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 192) (n := 8) (by decide +kernel)
private theorem range22_200 : ∀ b, 200 ≤ b → b < 208 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 200) (n := 8) (by decide +kernel)
private theorem range22_208 : ∀ b, 208 ≤ b → b < 216 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 208) (n := 8) (by decide +kernel)
private theorem range22_216 : ∀ b, 216 ≤ b → b < 220 → (rawCheck p22 live22 live23 row22 row23 440) b = true :=
  checks_sound (a := 216) (n := 4) (by decide +kernel)
private theorem good22 : ∀ j < 220, raw ps22 (reference live22 (row22 j).key) = (row22 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row22 row23 220 440
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range22_0 (Certificate.combine range22_8 range22_16)) (Certificate.combine (Certificate.combine range22_24 range22_32) (Certificate.combine range22_40 range22_48))) (Certificate.combine (Certificate.combine range22_56 (Certificate.combine range22_64 range22_72)) (Certificate.combine (Certificate.combine range22_80 range22_88) (Certificate.combine range22_96 range22_104)))) (Certificate.combine (Certificate.combine (Certificate.combine range22_112 (Certificate.combine range22_120 range22_128)) (Certificate.combine (Certificate.combine range22_136 range22_144) (Certificate.combine range22_152 range22_160))) (Certificate.combine (Certificate.combine range22_168 (Certificate.combine range22_176 range22_184)) (Certificate.combine (Certificate.combine range22_192 range22_200) (Certificate.combine range22_208 range22_216))))) j (Nat.zero_le j) hi) good23
private def p21 : Pair := ⟨20,22,21,23⟩
private def ps21 := p21 :: ps22
private def live21 : List Nat := [0, 44, 46, 47, 48, 20, 21]
private theorem range21_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range21_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range21_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range21_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range21_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range21_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range21_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range21_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range21_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range21_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range21_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range21_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range21_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range21_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range21_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range21_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range21_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range21_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range21_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range21_152 : ∀ b, 152 ≤ b → b < 160 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 152) (n := 8) (by decide +kernel)
private theorem range21_160 : ∀ b, 160 ≤ b → b < 168 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 160) (n := 8) (by decide +kernel)
private theorem range21_168 : ∀ b, 168 ≤ b → b < 176 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 168) (n := 8) (by decide +kernel)
private theorem range21_176 : ∀ b, 176 ≤ b → b < 184 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 176) (n := 8) (by decide +kernel)
private theorem range21_184 : ∀ b, 184 ≤ b → b < 192 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 184) (n := 8) (by decide +kernel)
private theorem range21_192 : ∀ b, 192 ≤ b → b < 200 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 192) (n := 8) (by decide +kernel)
private theorem range21_200 : ∀ b, 200 ≤ b → b < 208 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 200) (n := 8) (by decide +kernel)
private theorem range21_208 : ∀ b, 208 ≤ b → b < 216 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 208) (n := 8) (by decide +kernel)
private theorem range21_216 : ∀ b, 216 ≤ b → b < 219 → (rawCheck p21 live21 live22 row21 row22 220) b = true :=
  checks_sound (a := 216) (n := 3) (by decide +kernel)
private theorem good21 : ∀ j < 219, raw ps21 (reference live21 (row21 j).key) = (row21 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row21 row22 219 220
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range21_0 (Certificate.combine range21_8 range21_16)) (Certificate.combine (Certificate.combine range21_24 range21_32) (Certificate.combine range21_40 range21_48))) (Certificate.combine (Certificate.combine range21_56 (Certificate.combine range21_64 range21_72)) (Certificate.combine (Certificate.combine range21_80 range21_88) (Certificate.combine range21_96 range21_104)))) (Certificate.combine (Certificate.combine (Certificate.combine range21_112 (Certificate.combine range21_120 range21_128)) (Certificate.combine (Certificate.combine range21_136 range21_144) (Certificate.combine range21_152 range21_160))) (Certificate.combine (Certificate.combine range21_168 (Certificate.combine range21_176 range21_184)) (Certificate.combine (Certificate.combine range21_192 range21_200) (Certificate.combine range21_208 range21_216))))) j (Nat.zero_le j) hi) good22
private def p20 : Pair := ⟨20,44,21,44⟩
private def ps20 := p20 :: ps21
private def live20 : List Nat := [0, 44, 46, 47, 48, 20, 21]
private theorem range20_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range20_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range20_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range20_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range20_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range20_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range20_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range20_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range20_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range20_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range20_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range20_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range20_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range20_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range20_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range20_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range20_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range20_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range20_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range20_152 : ∀ b, 152 ≤ b → b < 160 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 152) (n := 8) (by decide +kernel)
private theorem range20_160 : ∀ b, 160 ≤ b → b < 168 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 160) (n := 8) (by decide +kernel)
private theorem range20_168 : ∀ b, 168 ≤ b → b < 176 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 168) (n := 8) (by decide +kernel)
private theorem range20_176 : ∀ b, 176 ≤ b → b < 184 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 176) (n := 8) (by decide +kernel)
private theorem range20_184 : ∀ b, 184 ≤ b → b < 192 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 184) (n := 8) (by decide +kernel)
private theorem range20_192 : ∀ b, 192 ≤ b → b < 200 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 192) (n := 8) (by decide +kernel)
private theorem range20_200 : ∀ b, 200 ≤ b → b < 208 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 200) (n := 8) (by decide +kernel)
private theorem range20_208 : ∀ b, 208 ≤ b → b < 216 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 208) (n := 8) (by decide +kernel)
private theorem range20_216 : ∀ b, 216 ≤ b → b < 218 → (rawCheck p20 live20 live21 row20 row21 219) b = true :=
  checks_sound (a := 216) (n := 2) (by decide +kernel)
private theorem good20 : ∀ j < 218, raw ps20 (reference live20 (row20 j).key) = (row20 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row20 row21 218 219
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range20_0 (Certificate.combine range20_8 range20_16)) (Certificate.combine (Certificate.combine range20_24 range20_32) (Certificate.combine range20_40 range20_48))) (Certificate.combine (Certificate.combine range20_56 (Certificate.combine range20_64 range20_72)) (Certificate.combine (Certificate.combine range20_80 range20_88) (Certificate.combine range20_96 range20_104)))) (Certificate.combine (Certificate.combine (Certificate.combine range20_112 (Certificate.combine range20_120 range20_128)) (Certificate.combine (Certificate.combine range20_136 range20_144) (Certificate.combine range20_152 range20_160))) (Certificate.combine (Certificate.combine range20_168 (Certificate.combine range20_176 range20_184)) (Certificate.combine (Certificate.combine range20_192 range20_200) (Certificate.combine range20_208 range20_216))))) j (Nat.zero_le j) hi) good21
private def p19 : Pair := ⟨18,20,19,21⟩
private def ps19 := p19 :: ps20
private def live19 : List Nat := [0, 44, 46, 47, 48, 18, 19]
private theorem range19_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range19_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range19_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range19_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range19_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range19_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range19_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range19_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range19_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range19_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range19_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range19_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range19_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range19_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range19_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range19_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range19_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range19_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range19_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range19_152 : ∀ b, 152 ≤ b → b < 160 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 152) (n := 8) (by decide +kernel)
private theorem range19_160 : ∀ b, 160 ≤ b → b < 168 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 160) (n := 8) (by decide +kernel)
private theorem range19_168 : ∀ b, 168 ≤ b → b < 176 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 168) (n := 8) (by decide +kernel)
private theorem range19_176 : ∀ b, 176 ≤ b → b < 184 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 176) (n := 8) (by decide +kernel)
private theorem range19_184 : ∀ b, 184 ≤ b → b < 192 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 184) (n := 8) (by decide +kernel)
private theorem range19_192 : ∀ b, 192 ≤ b → b < 200 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 192) (n := 8) (by decide +kernel)
private theorem range19_200 : ∀ b, 200 ≤ b → b < 208 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 200) (n := 8) (by decide +kernel)
private theorem range19_208 : ∀ b, 208 ≤ b → b < 216 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 208) (n := 8) (by decide +kernel)
private theorem range19_216 : ∀ b, 216 ≤ b → b < 224 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 216) (n := 8) (by decide +kernel)
private theorem range19_224 : ∀ b, 224 ≤ b → b < 232 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 224) (n := 8) (by decide +kernel)
private theorem range19_232 : ∀ b, 232 ≤ b → b < 240 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 232) (n := 8) (by decide +kernel)
private theorem range19_240 : ∀ b, 240 ≤ b → b < 248 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 240) (n := 8) (by decide +kernel)
private theorem range19_248 : ∀ b, 248 ≤ b → b < 256 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 248) (n := 8) (by decide +kernel)
private theorem range19_256 : ∀ b, 256 ≤ b → b < 264 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 256) (n := 8) (by decide +kernel)
private theorem range19_264 : ∀ b, 264 ≤ b → b < 272 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 264) (n := 8) (by decide +kernel)
private theorem range19_272 : ∀ b, 272 ≤ b → b < 280 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 272) (n := 8) (by decide +kernel)
private theorem range19_280 : ∀ b, 280 ≤ b → b < 288 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 280) (n := 8) (by decide +kernel)
private theorem range19_288 : ∀ b, 288 ≤ b → b < 296 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 288) (n := 8) (by decide +kernel)
private theorem range19_296 : ∀ b, 296 ≤ b → b < 304 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 296) (n := 8) (by decide +kernel)
private theorem range19_304 : ∀ b, 304 ≤ b → b < 312 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 304) (n := 8) (by decide +kernel)
private theorem range19_312 : ∀ b, 312 ≤ b → b < 320 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 312) (n := 8) (by decide +kernel)
private theorem range19_320 : ∀ b, 320 ≤ b → b < 328 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 320) (n := 8) (by decide +kernel)
private theorem range19_328 : ∀ b, 328 ≤ b → b < 336 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 328) (n := 8) (by decide +kernel)
private theorem range19_336 : ∀ b, 336 ≤ b → b < 344 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 336) (n := 8) (by decide +kernel)
private theorem range19_344 : ∀ b, 344 ≤ b → b < 352 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 344) (n := 8) (by decide +kernel)
private theorem range19_352 : ∀ b, 352 ≤ b → b < 360 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 352) (n := 8) (by decide +kernel)
private theorem range19_360 : ∀ b, 360 ≤ b → b < 368 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 360) (n := 8) (by decide +kernel)
private theorem range19_368 : ∀ b, 368 ≤ b → b < 374 → (rawCheck p19 live19 live20 row19 row20 218) b = true :=
  checks_sound (a := 368) (n := 6) (by decide +kernel)
private theorem good19 : ∀ j < 374, raw ps19 (reference live19 (row19 j).key) = (row19 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row19 row20 374 218
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range19_0 range19_8) (Certificate.combine range19_16 (Certificate.combine range19_24 range19_32))) (Certificate.combine (Certificate.combine range19_40 (Certificate.combine range19_48 range19_56)) (Certificate.combine range19_64 (Certificate.combine range19_72 range19_80)))) (Certificate.combine (Certificate.combine (Certificate.combine range19_88 (Certificate.combine range19_96 range19_104)) (Certificate.combine range19_112 (Certificate.combine range19_120 range19_128))) (Certificate.combine (Certificate.combine range19_136 (Certificate.combine range19_144 range19_152)) (Certificate.combine range19_160 (Certificate.combine range19_168 range19_176))))) (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range19_184 (Certificate.combine range19_192 range19_200)) (Certificate.combine range19_208 (Certificate.combine range19_216 range19_224))) (Certificate.combine (Certificate.combine range19_232 (Certificate.combine range19_240 range19_248)) (Certificate.combine range19_256 (Certificate.combine range19_264 range19_272)))) (Certificate.combine (Certificate.combine (Certificate.combine range19_280 (Certificate.combine range19_288 range19_296)) (Certificate.combine range19_304 (Certificate.combine range19_312 range19_320))) (Certificate.combine (Certificate.combine range19_328 (Certificate.combine range19_336 range19_344)) (Certificate.combine range19_352 (Certificate.combine range19_360 range19_368)))))) j (Nat.zero_le j) hi) good20
private def p18 : Pair := ⟨18,45,19,45⟩
private def ps18 := p18 :: ps19
private def live18 : List Nat := [0, 44, 45, 46, 47, 48, 18, 19]
private theorem range18_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range18_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range18_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range18_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range18_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range18_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range18_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range18_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range18_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range18_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range18_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range18_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range18_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range18_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range18_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range18_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range18_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range18_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range18_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range18_152 : ∀ b, 152 ≤ b → b < 160 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 152) (n := 8) (by decide +kernel)
private theorem range18_160 : ∀ b, 160 ≤ b → b < 168 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 160) (n := 8) (by decide +kernel)
private theorem range18_168 : ∀ b, 168 ≤ b → b < 176 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 168) (n := 8) (by decide +kernel)
private theorem range18_176 : ∀ b, 176 ≤ b → b < 184 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 176) (n := 8) (by decide +kernel)
private theorem range18_184 : ∀ b, 184 ≤ b → b < 192 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 184) (n := 8) (by decide +kernel)
private theorem range18_192 : ∀ b, 192 ≤ b → b < 200 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 192) (n := 8) (by decide +kernel)
private theorem range18_200 : ∀ b, 200 ≤ b → b < 208 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 200) (n := 8) (by decide +kernel)
private theorem range18_208 : ∀ b, 208 ≤ b → b < 216 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 208) (n := 8) (by decide +kernel)
private theorem range18_216 : ∀ b, 216 ≤ b → b < 224 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 216) (n := 8) (by decide +kernel)
private theorem range18_224 : ∀ b, 224 ≤ b → b < 232 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 224) (n := 8) (by decide +kernel)
private theorem range18_232 : ∀ b, 232 ≤ b → b < 240 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 232) (n := 8) (by decide +kernel)
private theorem range18_240 : ∀ b, 240 ≤ b → b < 248 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 240) (n := 8) (by decide +kernel)
private theorem range18_248 : ∀ b, 248 ≤ b → b < 256 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 248) (n := 8) (by decide +kernel)
private theorem range18_256 : ∀ b, 256 ≤ b → b < 264 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 256) (n := 8) (by decide +kernel)
private theorem range18_264 : ∀ b, 264 ≤ b → b < 272 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 264) (n := 8) (by decide +kernel)
private theorem range18_272 : ∀ b, 272 ≤ b → b < 280 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 272) (n := 8) (by decide +kernel)
private theorem range18_280 : ∀ b, 280 ≤ b → b < 288 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 280) (n := 8) (by decide +kernel)
private theorem range18_288 : ∀ b, 288 ≤ b → b < 296 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 288) (n := 8) (by decide +kernel)
private theorem range18_296 : ∀ b, 296 ≤ b → b < 304 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 296) (n := 8) (by decide +kernel)
private theorem range18_304 : ∀ b, 304 ≤ b → b < 312 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 304) (n := 8) (by decide +kernel)
private theorem range18_312 : ∀ b, 312 ≤ b → b < 320 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 312) (n := 8) (by decide +kernel)
private theorem range18_320 : ∀ b, 320 ≤ b → b < 328 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 320) (n := 8) (by decide +kernel)
private theorem range18_328 : ∀ b, 328 ≤ b → b < 336 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 328) (n := 8) (by decide +kernel)
private theorem range18_336 : ∀ b, 336 ≤ b → b < 344 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 336) (n := 8) (by decide +kernel)
private theorem range18_344 : ∀ b, 344 ≤ b → b < 352 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 344) (n := 8) (by decide +kernel)
private theorem range18_352 : ∀ b, 352 ≤ b → b < 360 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 352) (n := 8) (by decide +kernel)
private theorem range18_360 : ∀ b, 360 ≤ b → b < 368 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 360) (n := 8) (by decide +kernel)
private theorem range18_368 : ∀ b, 368 ≤ b → b < 376 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 368) (n := 8) (by decide +kernel)
private theorem range18_376 : ∀ b, 376 ≤ b → b < 384 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 376) (n := 8) (by decide +kernel)
private theorem range18_384 : ∀ b, 384 ≤ b → b < 392 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 384) (n := 8) (by decide +kernel)
private theorem range18_392 : ∀ b, 392 ≤ b → b < 400 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 392) (n := 8) (by decide +kernel)
private theorem range18_400 : ∀ b, 400 ≤ b → b < 408 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 400) (n := 8) (by decide +kernel)
private theorem range18_408 : ∀ b, 408 ≤ b → b < 411 → (rawCheck p18 live18 live19 row18 row19 374) b = true :=
  checks_sound (a := 408) (n := 3) (by decide +kernel)
private theorem good18 : ∀ j < 411, raw ps18 (reference live18 (row18 j).key) = (row18 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row18 row19 411 374
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range18_0 (Certificate.combine range18_8 range18_16)) (Certificate.combine range18_24 (Certificate.combine range18_32 range18_40))) (Certificate.combine (Certificate.combine range18_48 (Certificate.combine range18_56 range18_64)) (Certificate.combine (Certificate.combine range18_72 range18_80) (Certificate.combine range18_88 range18_96)))) (Certificate.combine (Certificate.combine (Certificate.combine range18_104 (Certificate.combine range18_112 range18_120)) (Certificate.combine range18_128 (Certificate.combine range18_136 range18_144))) (Certificate.combine (Certificate.combine range18_152 (Certificate.combine range18_160 range18_168)) (Certificate.combine (Certificate.combine range18_176 range18_184) (Certificate.combine range18_192 range18_200))))) (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range18_208 (Certificate.combine range18_216 range18_224)) (Certificate.combine range18_232 (Certificate.combine range18_240 range18_248))) (Certificate.combine (Certificate.combine range18_256 (Certificate.combine range18_264 range18_272)) (Certificate.combine (Certificate.combine range18_280 range18_288) (Certificate.combine range18_296 range18_304)))) (Certificate.combine (Certificate.combine (Certificate.combine range18_312 (Certificate.combine range18_320 range18_328)) (Certificate.combine range18_336 (Certificate.combine range18_344 range18_352))) (Certificate.combine (Certificate.combine range18_360 (Certificate.combine range18_368 range18_376)) (Certificate.combine (Certificate.combine range18_384 range18_392) (Certificate.combine range18_400 range18_408)))))) j (Nat.zero_le j) hi) good19
private def p17 : Pair := ⟨16,18,17,19⟩
private def ps17 := p17 :: ps18
private def live17 : List Nat := [0, 44, 45, 46, 47, 16, 17, 48]
private theorem range17_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range17_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range17_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range17_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range17_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range17_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range17_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range17_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range17_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range17_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range17_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range17_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range17_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range17_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range17_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range17_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range17_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range17_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range17_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range17_152 : ∀ b, 152 ≤ b → b < 160 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 152) (n := 8) (by decide +kernel)
private theorem range17_160 : ∀ b, 160 ≤ b → b < 168 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 160) (n := 8) (by decide +kernel)
private theorem range17_168 : ∀ b, 168 ≤ b → b < 176 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 168) (n := 8) (by decide +kernel)
private theorem range17_176 : ∀ b, 176 ≤ b → b < 184 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 176) (n := 8) (by decide +kernel)
private theorem range17_184 : ∀ b, 184 ≤ b → b < 192 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 184) (n := 8) (by decide +kernel)
private theorem range17_192 : ∀ b, 192 ≤ b → b < 200 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 192) (n := 8) (by decide +kernel)
private theorem range17_200 : ∀ b, 200 ≤ b → b < 208 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 200) (n := 8) (by decide +kernel)
private theorem range17_208 : ∀ b, 208 ≤ b → b < 216 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 208) (n := 8) (by decide +kernel)
private theorem range17_216 : ∀ b, 216 ≤ b → b < 224 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 216) (n := 8) (by decide +kernel)
private theorem range17_224 : ∀ b, 224 ≤ b → b < 232 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 224) (n := 8) (by decide +kernel)
private theorem range17_232 : ∀ b, 232 ≤ b → b < 240 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 232) (n := 8) (by decide +kernel)
private theorem range17_240 : ∀ b, 240 ≤ b → b < 248 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 240) (n := 8) (by decide +kernel)
private theorem range17_248 : ∀ b, 248 ≤ b → b < 256 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 248) (n := 8) (by decide +kernel)
private theorem range17_256 : ∀ b, 256 ≤ b → b < 264 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 256) (n := 8) (by decide +kernel)
private theorem range17_264 : ∀ b, 264 ≤ b → b < 272 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 264) (n := 8) (by decide +kernel)
private theorem range17_272 : ∀ b, 272 ≤ b → b < 280 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 272) (n := 8) (by decide +kernel)
private theorem range17_280 : ∀ b, 280 ≤ b → b < 288 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 280) (n := 8) (by decide +kernel)
private theorem range17_288 : ∀ b, 288 ≤ b → b < 296 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 288) (n := 8) (by decide +kernel)
private theorem range17_296 : ∀ b, 296 ≤ b → b < 304 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 296) (n := 8) (by decide +kernel)
private theorem range17_304 : ∀ b, 304 ≤ b → b < 312 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 304) (n := 8) (by decide +kernel)
private theorem range17_312 : ∀ b, 312 ≤ b → b < 314 → (rawCheck p17 live17 live18 row17 row18 411) b = true :=
  checks_sound (a := 312) (n := 2) (by decide +kernel)
private theorem good17 : ∀ j < 314, raw ps17 (reference live17 (row17 j).key) = (row17 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row17 row18 314 411
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range17_0 range17_8) (Certificate.combine range17_16 (Certificate.combine range17_24 range17_32))) (Certificate.combine (Certificate.combine range17_40 range17_48) (Certificate.combine range17_56 (Certificate.combine range17_64 range17_72)))) (Certificate.combine (Certificate.combine (Certificate.combine range17_80 range17_88) (Certificate.combine range17_96 (Certificate.combine range17_104 range17_112))) (Certificate.combine (Certificate.combine range17_120 range17_128) (Certificate.combine range17_136 (Certificate.combine range17_144 range17_152))))) (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range17_160 range17_168) (Certificate.combine range17_176 (Certificate.combine range17_184 range17_192))) (Certificate.combine (Certificate.combine range17_200 range17_208) (Certificate.combine range17_216 (Certificate.combine range17_224 range17_232)))) (Certificate.combine (Certificate.combine (Certificate.combine range17_240 range17_248) (Certificate.combine range17_256 (Certificate.combine range17_264 range17_272))) (Certificate.combine (Certificate.combine range17_280 range17_288) (Certificate.combine range17_296 (Certificate.combine range17_304 range17_312)))))) j (Nat.zero_le j) hi) good18
private def p16 : Pair := ⟨16,48,17,48⟩
private def ps16 := p16 :: ps17
private def live16 : List Nat := [0, 44, 45, 46, 47, 16, 17]
private theorem range16_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range16_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range16_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range16_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range16_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range16_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range16_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range16_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range16_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range16_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range16_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range16_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range16_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range16_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range16_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem range16_120 : ∀ b, 120 ≤ b → b < 128 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 120) (n := 8) (by decide +kernel)
private theorem range16_128 : ∀ b, 128 ≤ b → b < 136 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 128) (n := 8) (by decide +kernel)
private theorem range16_136 : ∀ b, 136 ≤ b → b < 144 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 136) (n := 8) (by decide +kernel)
private theorem range16_144 : ∀ b, 144 ≤ b → b < 152 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 144) (n := 8) (by decide +kernel)
private theorem range16_152 : ∀ b, 152 ≤ b → b < 157 → (rawCheck p16 live16 live17 row16 row17 314) b = true :=
  checks_sound (a := 152) (n := 5) (by decide +kernel)
private theorem good16 : ∀ j < 157, raw ps16 (reference live16 (row16 j).key) = (row16 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row16 row17 157 314
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine (Certificate.combine range16_0 range16_8) (Certificate.combine range16_16 (Certificate.combine range16_24 range16_32))) (Certificate.combine (Certificate.combine range16_40 range16_48) (Certificate.combine range16_56 (Certificate.combine range16_64 range16_72)))) (Certificate.combine (Certificate.combine (Certificate.combine range16_80 range16_88) (Certificate.combine range16_96 (Certificate.combine range16_104 range16_112))) (Certificate.combine (Certificate.combine range16_120 range16_128) (Certificate.combine range16_136 (Certificate.combine range16_144 range16_152))))) j (Nat.zero_le j) hi) good17
private def p15 : Pair := ⟨14,16,15,17⟩
private def ps15 := p15 :: ps16
private def live15 : List Nat := [0, 44, 45, 46, 14, 15, 47]
private theorem range15_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range15_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range15_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range15_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range15_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range15_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range15_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range15_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range15_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range15_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range15_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range15_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range15_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range15_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range15_112 : ∀ b, 112 ≤ b → b < 120 → (rawCheck p15 live15 live16 row15 row16 157) b = true :=
  checks_sound (a := 112) (n := 8) (by decide +kernel)
private theorem good15 : ∀ j < 120, raw ps15 (reference live15 (row15 j).key) = (row15 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row15 row16 120 157
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine range15_0 (Certificate.combine range15_8 range15_16)) (Certificate.combine (Certificate.combine range15_24 range15_32) (Certificate.combine range15_40 range15_48))) (Certificate.combine (Certificate.combine (Certificate.combine range15_56 range15_64) (Certificate.combine range15_72 range15_80)) (Certificate.combine (Certificate.combine range15_88 range15_96) (Certificate.combine range15_104 range15_112)))) j (Nat.zero_le j) hi) good16
private def p14 : Pair := ⟨14,47,15,47⟩
private def ps14 := p14 :: ps15
private def live14 : List Nat := [0, 44, 45, 46, 14, 15]
private theorem range14_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p14 live14 live15 row14 row15 120) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range14_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p14 live14 live15 row14 row15 120) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range14_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p14 live14 live15 row14 row15 120) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range14_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p14 live14 live15 row14 row15 120) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range14_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p14 live14 live15 row14 row15 120) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range14_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p14 live14 live15 row14 row15 120) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range14_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p14 live14 live15 row14 row15 120) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range14_56 : ∀ b, 56 ≤ b → b < 60 → (rawCheck p14 live14 live15 row14 row15 120) b = true :=
  checks_sound (a := 56) (n := 4) (by decide +kernel)
private theorem good14 : ∀ j < 60, raw ps14 (reference live14 (row14 j).key) = (row14 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row14 row15 60 120
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine range14_0 range14_8) (Certificate.combine range14_16 range14_24)) (Certificate.combine (Certificate.combine range14_32 range14_40) (Certificate.combine range14_48 range14_56))) j (Nat.zero_le j) hi) good15
private def p13 : Pair := ⟨12,14,13,15⟩
private def ps13 := p13 :: ps14
private def live13 : List Nat := [0, 44, 45, 12, 13, 46]
private theorem range13_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p13 live13 live14 row13 row14 60) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range13_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p13 live13 live14 row13 row14 60) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range13_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p13 live13 live14 row13 row14 60) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range13_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p13 live13 live14 row13 row14 60) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range13_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p13 live13 live14 row13 row14 60) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range13_40 : ∀ b, 40 ≤ b → b < 46 → (rawCheck p13 live13 live14 row13 row14 60) b = true :=
  checks_sound (a := 40) (n := 6) (by decide +kernel)
private theorem good13 : ∀ j < 46, raw ps13 (reference live13 (row13 j).key) = (row13 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row13 row14 46 60
    (fun j hi ↦ (Certificate.combine (Certificate.combine range13_0 (Certificate.combine range13_8 range13_16)) (Certificate.combine range13_24 (Certificate.combine range13_32 range13_40))) j (Nat.zero_le j) hi) good14
private def p12 : Pair := ⟨12,46,13,46⟩
private def ps12 := p12 :: ps13
private def live12 : List Nat := [0, 44, 45, 12, 13]
private theorem range12_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p12 live12 live13 row12 row13 46) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range12_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p12 live12 live13 row12 row13 46) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range12_16 : ∀ b, 16 ≤ b → b < 23 → (rawCheck p12 live12 live13 row12 row13 46) b = true :=
  checks_sound (a := 16) (n := 7) (by decide +kernel)
private theorem good12 : ∀ j < 23, raw ps12 (reference live12 (row12 j).key) = (row12 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row12 row13 23 46
    (fun j hi ↦ (Certificate.combine range12_0 (Certificate.combine range12_8 range12_16)) j (Nat.zero_le j) hi) good13
private def p11 : Pair := ⟨10,12,11,13⟩
private def ps11 := p11 :: ps12
private def live11 : List Nat := [0, 44, 45, 10, 11]
private theorem range11_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p11 live11 live12 row11 row12 23) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range11_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p11 live11 live12 row11 row12 23) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range11_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p11 live11 live12 row11 row12 23) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range11_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p11 live11 live12 row11 row12 23) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range11_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p11 live11 live12 row11 row12 23) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range11_40 : ∀ b, 40 ≤ b → b < 43 → (rawCheck p11 live11 live12 row11 row12 23) b = true :=
  checks_sound (a := 40) (n := 3) (by decide +kernel)
private theorem good11 : ∀ j < 43, raw ps11 (reference live11 (row11 j).key) = (row11 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row11 row12 43 23
    (fun j hi ↦ (Certificate.combine (Certificate.combine range11_0 (Certificate.combine range11_8 range11_16)) (Certificate.combine range11_24 (Certificate.combine range11_32 range11_40))) j (Nat.zero_le j) hi) good12
private def p10 : Pair := ⟨10,42,11,42⟩
private def ps10 := p10 :: ps11
private def live10 : List Nat := [0, 42, 44, 45, 10, 11]
private theorem range10_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p10 live10 live11 row10 row11 43) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range10_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p10 live10 live11 row10 row11 43) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range10_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p10 live10 live11 row10 row11 43) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range10_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p10 live10 live11 row10 row11 43) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range10_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p10 live10 live11 row10 row11 43) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range10_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p10 live10 live11 row10 row11 43) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range10_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p10 live10 live11 row10 row11 43) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range10_56 : ∀ b, 56 ≤ b → b < 61 → (rawCheck p10 live10 live11 row10 row11 43) b = true :=
  checks_sound (a := 56) (n := 5) (by decide +kernel)
private theorem good10 : ∀ j < 61, raw ps10 (reference live10 (row10 j).key) = (row10 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row10 row11 61 43
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine range10_0 range10_8) (Certificate.combine range10_16 range10_24)) (Certificate.combine (Certificate.combine range10_32 range10_40) (Certificate.combine range10_48 range10_56))) j (Nat.zero_le j) hi) good11
private def p9 : Pair := ⟨8,10,9,11⟩
private def ps9 := p9 :: ps10
private def live9 : List Nat := [0, 42, 44, 45, 8, 9]
private theorem range9_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range9_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range9_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range9_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range9_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range9_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range9_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range9_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range9_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range9_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range9_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range9_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range9_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range9_104 : ∀ b, 104 ≤ b → b < 108 → (rawCheck p9 live9 live10 row9 row10 61) b = true :=
  checks_sound (a := 104) (n := 4) (by decide +kernel)
private theorem good9 : ∀ j < 108, raw ps9 (reference live9 (row9 j).key) = (row9 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row9 row10 108 61
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine range9_0 (Certificate.combine range9_8 range9_16)) (Certificate.combine (Certificate.combine range9_24 range9_32) (Certificate.combine range9_40 range9_48))) (Certificate.combine (Certificate.combine range9_56 (Certificate.combine range9_64 range9_72)) (Certificate.combine (Certificate.combine range9_80 range9_88) (Certificate.combine range9_96 range9_104)))) j (Nat.zero_le j) hi) good10
private def p8 : Pair := ⟨8,43,9,43⟩
private def ps8 := p8 :: ps9
private def live8 : List Nat := [0, 42, 43, 44, 45, 8, 9]
private theorem range8_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range8_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range8_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range8_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range8_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range8_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range8_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range8_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range8_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range8_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range8_80 : ∀ b, 80 ≤ b → b < 88 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 80) (n := 8) (by decide +kernel)
private theorem range8_88 : ∀ b, 88 ≤ b → b < 96 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 88) (n := 8) (by decide +kernel)
private theorem range8_96 : ∀ b, 96 ≤ b → b < 104 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 96) (n := 8) (by decide +kernel)
private theorem range8_104 : ∀ b, 104 ≤ b → b < 112 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 104) (n := 8) (by decide +kernel)
private theorem range8_112 : ∀ b, 112 ≤ b → b < 119 → (rawCheck p8 live8 live9 row8 row9 108) b = true :=
  checks_sound (a := 112) (n := 7) (by decide +kernel)
private theorem good8 : ∀ j < 119, raw ps8 (reference live8 (row8 j).key) = (row8 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row8 row9 119 108
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine range8_0 (Certificate.combine range8_8 range8_16)) (Certificate.combine (Certificate.combine range8_24 range8_32) (Certificate.combine range8_40 range8_48))) (Certificate.combine (Certificate.combine (Certificate.combine range8_56 range8_64) (Certificate.combine range8_72 range8_80)) (Certificate.combine (Certificate.combine range8_88 range8_96) (Certificate.combine range8_104 range8_112)))) j (Nat.zero_le j) hi) good9
private def p7 : Pair := ⟨6,8,7,9⟩
private def ps7 := p7 :: ps8
private def live7 : List Nat := [0, 42, 43, 44, 6, 7, 45]
private theorem range7_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range7_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range7_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range7_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range7_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range7_40 : ∀ b, 40 ≤ b → b < 48 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 40) (n := 8) (by decide +kernel)
private theorem range7_48 : ∀ b, 48 ≤ b → b < 56 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 48) (n := 8) (by decide +kernel)
private theorem range7_56 : ∀ b, 56 ≤ b → b < 64 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 56) (n := 8) (by decide +kernel)
private theorem range7_64 : ∀ b, 64 ≤ b → b < 72 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 64) (n := 8) (by decide +kernel)
private theorem range7_72 : ∀ b, 72 ≤ b → b < 80 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 72) (n := 8) (by decide +kernel)
private theorem range7_80 : ∀ b, 80 ≤ b → b < 84 → (rawCheck p7 live7 live8 row7 row8 119) b = true :=
  checks_sound (a := 80) (n := 4) (by decide +kernel)
private theorem good7 : ∀ j < 84, raw ps7 (reference live7 (row7 j).key) = (row7 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row7 row8 84 119
    (fun j hi ↦ (Certificate.combine (Certificate.combine (Certificate.combine range7_0 range7_8) (Certificate.combine range7_16 (Certificate.combine range7_24 range7_32))) (Certificate.combine (Certificate.combine range7_40 (Certificate.combine range7_48 range7_56)) (Certificate.combine range7_64 (Certificate.combine range7_72 range7_80)))) j (Nat.zero_le j) hi) good8
private def p6 : Pair := ⟨6,45,7,45⟩
private def ps6 := p6 :: ps7
private def live6 : List Nat := [0, 42, 43, 44, 6, 7]
private theorem range6_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p6 live6 live7 row6 row7 84) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range6_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p6 live6 live7 row6 row7 84) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range6_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p6 live6 live7 row6 row7 84) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range6_24 : ∀ b, 24 ≤ b → b < 32 → (rawCheck p6 live6 live7 row6 row7 84) b = true :=
  checks_sound (a := 24) (n := 8) (by decide +kernel)
private theorem range6_32 : ∀ b, 32 ≤ b → b < 40 → (rawCheck p6 live6 live7 row6 row7 84) b = true :=
  checks_sound (a := 32) (n := 8) (by decide +kernel)
private theorem range6_40 : ∀ b, 40 ≤ b → b < 42 → (rawCheck p6 live6 live7 row6 row7 84) b = true :=
  checks_sound (a := 40) (n := 2) (by decide +kernel)
private theorem good6 : ∀ j < 42, raw ps6 (reference live6 (row6 j).key) = (row6 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row6 row7 42 84
    (fun j hi ↦ (Certificate.combine (Certificate.combine range6_0 (Certificate.combine range6_8 range6_16)) (Certificate.combine range6_24 (Certificate.combine range6_32 range6_40))) j (Nat.zero_le j) hi) good7
private def p5 : Pair := ⟨4,6,5,7⟩
private def ps5 := p5 :: ps6
private def live5 : List Nat := [0, 42, 43, 4, 5, 44]
private theorem range5_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p5 live5 live6 row5 row6 42) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range5_8 : ∀ b, 8 ≤ b → b < 16 → (rawCheck p5 live5 live6 row5 row6 42) b = true :=
  checks_sound (a := 8) (n := 8) (by decide +kernel)
private theorem range5_16 : ∀ b, 16 ≤ b → b < 24 → (rawCheck p5 live5 live6 row5 row6 42) b = true :=
  checks_sound (a := 16) (n := 8) (by decide +kernel)
private theorem range5_24 : ∀ b, 24 ≤ b → b < 28 → (rawCheck p5 live5 live6 row5 row6 42) b = true :=
  checks_sound (a := 24) (n := 4) (by decide +kernel)
private theorem good5 : ∀ j < 28, raw ps5 (reference live5 (row5 j).key) = (row5 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row5 row6 28 42
    (fun j hi ↦ (Certificate.combine (Certificate.combine range5_0 range5_8) (Certificate.combine range5_16 range5_24)) j (Nat.zero_le j) hi) good6
private def p4 : Pair := ⟨4,44,5,44⟩
private def ps4 := p4 :: ps5
private def live4 : List Nat := [0, 42, 43, 4, 5]
private theorem range4_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p4 live4 live5 row4 row5 28) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem range4_8 : ∀ b, 8 ≤ b → b < 14 → (rawCheck p4 live4 live5 row4 row5 28) b = true :=
  checks_sound (a := 8) (n := 6) (by decide +kernel)
private theorem good4 : ∀ j < 14, raw ps4 (reference live4 (row4 j).key) = (row4 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row4 row5 14 28
    (fun j hi ↦ (Certificate.combine range4_0 range4_8) j (Nat.zero_le j) hi) good5
private def p3 : Pair := ⟨2,4,3,5⟩
private def ps3 := p3 :: ps4
private def live3 : List Nat := [0, 42, 2, 3, 43]
private theorem range3_0 : ∀ b, 0 ≤ b → b < 8 → (rawCheck p3 live3 live4 row3 row4 14) b = true :=
  checks_sound (a := 0) (n := 8) (by decide +kernel)
private theorem good3 : ∀ j < 8, raw ps3 (reference live3 (row3 j).key) = (row3 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row3 row4 8 14
    (fun j hi ↦ range3_0 j (Nat.zero_le j) hi) good4
private def p2 : Pair := ⟨2,43,3,43⟩
private def ps2 := p2 :: ps3
private def live2 : List Nat := [0, 42, 2, 3]
private theorem range2_0 : ∀ b, 0 ≤ b → b < 4 → (rawCheck p2 live2 live3 row2 row3 8) b = true :=
  checks_sound (a := 0) (n := 4) (by decide +kernel)
private theorem good2 : ∀ j < 4, raw ps2 (reference live2 (row2 j).key) = (row2 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row2 row3 4 8
    (fun j hi ↦ range2_0 j (Nat.zero_le j) hi) good3
private def p1 : Pair := ⟨0,2,1,3⟩
private def ps1 := p1 :: ps2
private def live1 : List Nat := [0, 42, 1]
private theorem range1_0 : ∀ b, 0 ≤ b → b < 2 → (rawCheck p1 live1 live2 row1 row2 4) b = true :=
  checks_sound (a := 0) (n := 2) (by decide +kernel)
private theorem good1 : ∀ j < 2, raw ps1 (reference live1 (row1 j).key) = (row1 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row1 row2 2 4
    (fun j hi ↦ range1_0 j (Nat.zero_le j) hi) good2
private def p0 : Pair := ⟨0,42,1,42⟩
private def ps0 := p0 :: ps1
private def live0 : List Nat := []
private theorem range0_0 : ∀ b, 0 ≤ b → b < 1 → (rawCheck p0 live0 live1 row0 row1 2) b = true :=
  checks_sound (a := 0) (n := 1) (by decide +kernel)
private theorem good0 : ∀ j < 1, raw ps0 (reference live0 (row0 j).key) = (row0 j).value :=
  raw_sound_step (by decide +kernel) (by decide +kernel) row0 row1 1 2
    (fun j hi ↦ range0_0 j (Nat.zero_le j) hi) good1
theorem wired_raw : raw (group (Core.coreEdges false 1 1)) id = 948202285212 := by
  have h : group (Core.coreEdges false 1 1) = ps0 := by decide +kernel
  rw [h]
  have hc := good0 0 (by decide)
  refine (raw_congr (g := reference live0 (row0 0).key) ?_).trans hc
  intro x _ y _
  simp [live0, reference]
end ArborealBunkbed.AltCertificate.Cross.Raw
