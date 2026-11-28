import Conjectures.GrozSkyline.Statement

namespace SkylineAudit
open Program Ranks

theorem noiseless_upper_bound : NoiselessUpperBound := by
  intro n d pos lt ord
  obtain ⟨v,faith⟩ := Alphabet.represent pos lt ord
  let axes := List.range d
  let z := fun (i : Fin n) => vector v axes i.val
  let pts := (List.range n).map (vector v axes)
  let F := frontier pts
  have ordID (a : Nat) (i j : Fin n) : lt a i j = decide (v i.val a < v j.val a) := by
    simpa [Alphabet.raw] using faith a i.val j.val
  have weak (i j : Fin n) : AtMost lt d i j ↔ Dom (z i) (z j) := by
    rw [vector_dom]
    simp only [AtMost,ordID,decide_eq_false_iff_not,Nat.not_lt,axes,List.mem_range]
  have eqv (i j : Fin n) : SameVector lt d i j ↔ z i = z j := by
    rw [SameVector,weak,weak]
    constructor
    · intro ⟨ij,ji⟩
      rcases dom_eq_or_earlier ij with eq | h
      · exact eq
      · rcases dom_eq_or_earlier ji with eq | rev
        · exact eq.symm
        · exact False.elim (Std.not_lt_of_ge (Std.le_of_lt (earlier_lt rev)) (earlier_lt h))
    · rintro eq; rw [eq]; exact ⟨dom_refl _,dom_refl _⟩
  have inpts (x) : x ∈ pts ↔ ∃ i, z i = x := by
    simp only [pts,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨k,hk,eq⟩; exact ⟨⟨k,hk⟩,eq⟩
    · rintro ⟨k,eq⟩; exact ⟨k.val,k.isLt,eq⟩
  have isMax (i : Fin n) : IsSkyline lt d i ↔ Maximal Dom (· ∈ pts) (z i) := by
    constructor
    · intro h
      refine ⟨(inpts _).mpr ⟨i,rfl⟩,?_⟩
      intro y hy le
      obtain ⟨j,rfl⟩ := (inpts _).mp hy
      exact (weak j i).mp (h _ ((weak i j).mpr le))
    · intro h j le
      exact (weak _ _).mpr (h.2 _ ((inpts _).mpr ⟨j,rfl⟩) ((weak _ _).mp le))
  have good : Good pts F := frontier_good pts
  have valid (i : Fin n) : IsSkyline lt d i ↔ z i ∈ F := (isMax i).trans (good.2 _).symm
  have faithful : Alphabet.raw pos lt = Mask.oracle v := funext (fun a => funext fun i => funext fun j => faith a i j)
  have raw : skyline lt d = solve v d (List.range n) := by
    simp only [skyline,pos,↓reduceDIte,faithful,solveOracle_eq]
  obtain ⟨out,result,member,bound⟩ := noiseless v d (List.range n)
  rw [raw]
  refine ⟨out,result,?_,?_,?_⟩
  · intro i
    rw [member i]
    constructor
    · rintro ⟨mem,best⟩
      let x : Fin n := ⟨i,List.mem_range.mp mem⟩
      refine ⟨x,rfl,?_⟩
      intro y le
      exact (weak _ _).mpr (best y.val (List.mem_range.mpr y.isLt) ((weak _ _).mp le))
    · rintro ⟨x,rfl,max⟩
      refine ⟨List.mem_range.mpr x.isLt,?_⟩
      intro j jm dom
      let y : Fin n := ⟨j,List.mem_range.mp jm⟩
      exact (weak y x).mp (max y ((weak x y).mpr dom))
  · classical
    have existsRep (x) (hx : x ∈ F) := (inpts x).mp ((good.2 x).mp hx).1
    let rep (x) := if hx : x ∈ F then Classical.choose (existsRep x hx) else (⟨0,pos⟩ : Fin n)
    have rep_ok (x) (hx : x ∈ F) : z (rep x) = x := by
      simp [rep,hx,Classical.choose_spec (existsRep x hx)]
    refine ⟨F.map rep,?_,?_⟩
    · rw [List.pairwise_map]
      exact good.1.imp_of_mem (fun {x y} hx hy ne same => ne <| (rep_ok _ hx).symm.trans <| ((eqv _ _).mp same).trans (rep_ok _ hy))
    · intro x
      rw [valid]
      constructor
      · intro hx
        exact ⟨rep (z x),List.mem_map.mpr ⟨_,hx,rfl⟩,(eqv _ _).mpr (rep_ok _ hx).symm⟩
      · rintro ⟨y,hm,same⟩
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
        rwa [((eqv _ _).mp same).trans (rep_ok _ hf)]
  · intro reps hr
    have nodup : (reps.map z).Nodup := by
      change (reps.map z).Pairwise _; rw [List.pairwise_map]
      exact hr.1.imp (fun {i j} ne eq => ne ((eqv _ _).mpr eq))
    have same : (reps.map z).Perm F := by
      apply (List.perm_ext_iff_of_nodup nodup good.1).mpr
      intro k
      constructor
      · intro hm
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
        exact (valid i).mp ((hr.2 i).mpr ⟨i,hi,(eqv i i).mpr rfl⟩)
      · intro hm
        obtain ⟨i,rfl⟩ := (inpts _).mp ((good.2 _).mp hm).1
        obtain ⟨j,hj,same⟩ := (hr.2 i).mp ((valid i).mpr hm)
        exact List.mem_map.mpr ⟨j,hj,((eqv i j).mp same).symm⟩
    have eq : reps.length = F.length := by simpa using same.length_eq
    rw [eq]
    simpa [F,pts,axes] using bound

#print axioms noiseless_upper_bound
end SkylineAudit
