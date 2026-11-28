import Conjectures.GrozSkyline.Charges
import Conjectures.GrozSkyline.Schedule


namespace SkylineAudit.Program
open SkylineAudit.Ranks SkylineAudit.Cost
abbrev Col (e : Nat) (v : Values) := SkylineAudit.Mask.PrefixColumn e v

theorem vector_dom (v : Values) (axes : List Nat) (x y : Nat) :
    Dom (vector v axes x) (vector v axes y) ↔ ∀ a ∈ axes, v x a ≤ v y a := by
  induction axes with
  | nil => simp [Dom,vector]
  | cons a xs ih => simpa [Dom,vector] using and_congr (Iff.rfl (a := v x a ≤ v y a)) ih

theorem vector_eq (v : Values) (axes : List Nat) (x y : Nat) :
    vector v axes x = vector v axes y ↔ ∀ a ∈ axes, v x a = v y a := by
  induction axes with
  | nil => simp [vector]
  | cons a xs ih => simpa [vector] using and_congr (Iff.rfl (a := v x a = v y a)) ih

structure Block (e : Nat) (v : Values) (axes : List Nat) where
  active : List Nat
  cols : List (Col e v)
  descending : active.Pairwise (fun i j => vector v axes j ≤ vector v axes i)
  covers : cols.map (·.axis) = axes
  resident : ∀ i ∈ active, ∀ c ∈ cols, i ∈ c.ids

def Block.keep (b : Block e v axes) (f : Nat → Bool) : Block e v axes :=
  { b with active := b.active.filter f
           descending := b.descending.filter f
           resident := fun i h => b.resident i (List.mem_filter.mp h).1 }

def activeIds (bs : List (Block e v axes)) := bs.flatMap (·.active)
def heads (bs : List (Block e v axes)) := bs.filterMap (fun b => b.active.head?)
def pick (lt : Oracle) (bs : List (Block e v axes)) := choose lt axes (heads bs)

theorem head_max {l : List Nat} (hs : l.Pairwise (fun i j => vector v axes j ≤ vector v axes i))
    {p : Nat} (hh : l.head? = some p) : p ∈ l ∧ ∀ i ∈ l, vector v axes i ≤ vector v axes p := by
  cases l with
  | nil => simp at hh
  | cons h t =>
    simp at hh; subst p
    exact ⟨by simp, fun i hi => by rcases List.mem_cons.mp hi with rfl | ht; exact Std.le_refl _; exact (List.pairwise_cons.mp hs).1 i ht⟩

theorem pick_spec (faith : Faithful lt v) (bs : List (Block e v axes)) {p : Nat}
    (hp : pick lt bs = some p) : p ∈ activeIds bs ∧
      ∀ i ∈ activeIds bs, vector v axes i ≤ vector v axes p := by
  obtain ⟨inheads,best⟩ := choose_spec faith axes (heads bs) p hp
  obtain ⟨b,hb,top⟩ := List.mem_filterMap.mp inheads
  constructor
  · exact List.mem_flatMap.mpr ⟨b,hb,(head_max b.descending top).1⟩
  · intro i hi
    obtain ⟨c,cm,ic⟩ := List.mem_flatMap.mp hi
    cases hh : c.active.head? with
    | none => rw [List.head?_eq_none_iff.mp hh] at ic; simp at ic
    | some j =>
      have localMax := (head_max c.descending hh).2 i ic
      exact Std.le_trans localMax (best j (List.mem_filterMap.mpr ⟨c,cm,hh⟩))

theorem pick_none (lt : Oracle) (bs : List (Block e v axes)) :
    pick lt bs = none ↔ activeIds bs = [] := by
  rw [pick,choose_none]
  induction bs with
  | nil => simp [heads,activeIds]
  | cons b bs ih =>
    cases h : b.active.head? with
    | none =>
      have nil := List.head?_eq_none_iff.mp h
      simpa [heads,activeIds,h,nil] using ih
    | some head =>
      have nonempty : b.active ≠ [] := by intro z; simp [z] at h
      simp [heads,activeIds,h,nonempty]

structure Changed (e : Nat) (v : Values) (axes : List Nat) where
  rest : List (Block e v axes)
  emit : List Nat
  calls : Nat

def update (lt : Oracle) (p : Nat) : List (Block e v axes) → Changed e v axes
  | [] => ⟨[],[],0⟩
  | b::bs =>
    let m := Mask.classify lt p b.cols
    let s := update lt p bs
    ⟨b.keep (fun i => !Mask.weakAll m.1 i) :: s.rest,
      b.active.filter (Mask.equalAll m.1) ++ s.emit, m.2 + s.calls⟩

theorem update_spec (v : Values) (p : Nat) (bs : List (Block e v axes)) :
    let s := update (Mask.oracle v) p bs
    activeIds s.rest = (activeIds bs).filter (fun i => !below (vector v axes i) (vector v axes p)) ∧
    s.emit = (activeIds bs).filter (fun i => vector v axes i == vector v axes p) ∧
    s.rest.length = bs.length ∧ s.calls ≤ bs.length*axes.length*(2*(e+1)) := by
  induction bs with
  | nil => simp [update,activeIds]
  | cons b bs ih =>
    let m := Mask.classify (Mask.oracle v) p b.cols
    have covered (f : Nat → Prop) : (∀ c ∈ b.cols, f c.axis) ↔ ∀ a ∈ axes, f a := by
      calc (∀ c ∈ b.cols, f c.axis) ↔ ∀ a ∈ b.cols.map (·.axis), f a := by simp
           _ ↔ ∀ a ∈ axes, f a := by rw [b.covers]
    have weak (i) (hi : i ∈ b.active) :
        Mask.weakAll m.1 i = below (vector v axes i) (vector v axes p) := by
      apply Bool.eq_iff_iff.mpr
      rw [Mask.classify_weak _ p i _ (b.resident _ hi), below_iff, vector_dom]
      exact covered (fun a => v i a ≤ v p a)
    have equal (i) (hi : i ∈ b.active) :
        Mask.equalAll m.1 i = (vector v axes i == vector v axes p) := by
      apply Bool.eq_iff_iff.mpr
      rw [Mask.classify_equal _ p i _ (b.resident _ hi), beq_iff_eq, vector_eq]
      exact covered (fun a => v i a = v p a)
    have len : b.cols.length = axes.length := by simpa using congrArg List.length b.covers
    have charge := Mask.classify_cost v p b.cols
    rw [len] at charge
    obtain ⟨r,out,n,c⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · simp only [update,activeIds,List.flatMap_cons,Block.keep,List.filter_append] at r ⊢
      rw [r]
      congr 1
      exact List.filter_congr (fun i hi => congrArg Bool.not (weak i hi))
    · simp only [update,activeIds,List.flatMap_cons,List.filter_append]
      rw [out]
      congr 1
      exact List.filter_congr (fun i hi => equal i hi)
    · simp [update,n]
    · change _ + _ ≤ (bs.length+1)*axes.length*(2*(e+1))
      rw [Nat.succ_mul,Nat.add_mul]
      exact (Nat.add_comm ..) ▸ Nat.add_le_add c charge

end SkylineAudit.Program

namespace SkylineAudit.Program
open SkylineAudit.Ranks SkylineAudit.Cost

def block (v : Values) (axes : List Nat) (e : Nat) (ids : List Nat)
    (small : ids.length ≤ 2^e) : Block e v axes × Nat := by
  let cmp := fun i j => lex (Mask.oracle v) axes j i
  have spec (i j) : cmp i j = true ↔ vector v axes j ≤ vector v axes i := lex_iff (fun _ _ _ => rfl) .. 
  let a := Charges.sortCalls (fun i j => Charges.lexCalls (Mask.oracle v) axes j i) e ids
  have sem : a.1 = (sort cmp e ids).1 := (Charges.lex_sort_calls ..).1
  let cols := Mask.prepare v e ids small axes
  have perm := (sort_cost cmp e ids small).1
  have ordered := sort_ordered cmp
    (fun i j k ij jk => (spec i k).mpr (Std.le_trans ((spec j k).mp jk) ((spec i j).mp ij)))
    (fun i j => by
      rcases (Std.le_total : vector v axes j ≤ vector v axes i ∨ vector v axes i ≤ vector v axes j) with h | h
      · simp [(spec i j).mpr h]
      · simp [(spec j i).mpr h]) e ids small
  rw [← sem] at ordered perm
  exact (⟨a.1,cols.1,ordered.imp (fun {i j} h => (spec i j).mp h),Mask.prepare_axes ..,
    fun i hi c hc => (Mask.prepare_perm _ _ _ _ _ _ hc).mem_iff.mpr (perm.mem_iff.mp hi)⟩,
    a.2 + cols.2)

theorem block_perm (v axes e ids small) : (block v axes e ids small).1.active.Perm ids := by
  change (Charges.sortCalls _ e ids).1.Perm ids
  rw [(Charges.lex_sort_calls ..).1]
  exact (sort_cost _ _ _ small).1

theorem block_cost (v axes e ids small) : (block v axes e ids small).2 ≤ 3*ids.length*axes.length*e := by
  let cmp := fun i j => lex (Mask.oracle v) axes j i
  have sortBound := Nat.mul_le_mul_left (2*axes.length) (sort_cost cmp e ids small).2
  have prepBound := Mask.prepare_cost v e ids small axes
  calc _ ≤ 2*axes.length*(ids.length*e) + axes.length*(ids.length*e) :=
         Nat.add_le_add (Nat.le_trans (Charges.lex_sort_calls _ _ _ _).2 sortBound) prepBound
       _ = _ := by grind

def start (v : Values) (axes : List Nat) (e : Nat) : (gs : List (List Nat)) →
    (∀ g ∈ gs, g.length ≤ 2^e) → List (Block e v axes) × Nat
  | [], _ => ([],0)
  | g::gs, sm =>
    let (b,c) := block v axes e g (sm _ (by simp))
    let (bs,n) := start v axes e gs (fun z hz => sm z (by simp [hz]))
    (b::bs,c+n)

theorem start_spec (v axes e gs sm) :
    (activeIds (start v axes e gs sm).1).Perm gs.flatten ∧
    (start v axes e gs sm).1.length = gs.length ∧
    (start v axes e gs sm).2 ≤ 3*gs.flatten.length*axes.length*e := by
  induction gs with
  | nil => simp [activeIds,start]
  | cons g gs ih =>
    let smg := sm g (by simp)
    let smgs := fun z (hz : z ∈ gs) => sm z (by simp [hz])
    obtain ⟨perm,len,cost⟩ := ih smgs
    refine ⟨List.Perm.append (block_perm v axes e g smg) perm, by simp [start,len] at *, ?_⟩
    have cg := block_cost v axes e g smg
    change _ + _ ≤ _
    calc _ ≤ 3*g.length*axes.length*e + 3*gs.flatten.length*axes.length*e := Nat.add_le_add cg cost
         _ = _ := by simp only [List.flatten_cons,List.length_append]; grind

/-- At zero remaining pivots, perform just the free emptiness check. Choosing
a head from a nonempty batch costs no raw comparisons. The tournament is
charged its executed strict probes, at most 2d per batch head. -/
def runRounds (lt : Oracle) : Nat → List (Block e v axes) → Option (List Nat) × Nat
  | 0, bs => (if (heads bs).isEmpty then some [] else none,0)
  | b+1, bs =>
    let ch := Charges.chooseCalls lt axes (heads bs)
    match ch.1 with
    | none => (some [],0)
    | some p =>
      let next := update lt p bs
      let (out,calls) := runRounds lt b next.rest
      (out.map (fun tail => next.emit ++ tail),
       ch.2 + next.calls + calls)

theorem rounds_cost (b : Nat) (bs : List (Block e v axes)) :
    (runRounds (Mask.oracle v) b bs).2 ≤ b*bs.length*axes.length*(2*e+4) := by
  induction b generalizing bs with
  | zero => simp [runRounds]
  | succ b ih =>
    simp only [runRounds]
    split
    next => simp
    next p _ =>
      have ⟨_,_,len,step⟩ := update_spec v p bs
      have rem := ih (update (Mask.oracle v) p bs).rest
      rw [len] at rem
      have hhead : (heads bs).length ≤ bs.length := List.length_filterMap_le ..
      have h := Nat.le_trans (Charges.choose_calls (Mask.oracle v) axes (heads bs)).2 (Nat.mul_le_mul_left (2*axes.length) hhead)
      calc
        _ ≤ 2*axes.length*bs.length + bs.length*axes.length*(2*(e+1)) + b*bs.length*axes.length*(2*e+4) :=
           Nat.add_le_add (Nat.add_le_add h step) rem
        _ = _ := by grind

end SkylineAudit.Program

namespace SkylineAudit.Program
open SkylineAudit.Ranks SkylineAudit.Cost

def Good (vals F : List (List Nat)) : Prop :=
  F.Nodup ∧ ∀ z, z ∈ F ↔ SkylineAudit.Maximal Dom (· ∈ vals) z

theorem dom_antisymm {x y : List Nat} (xy : Dom x y) (yx : Dom y x) : x = y := by
  rcases dom_eq_or_earlier xy with eq | a
  · exact eq
  rcases dom_eq_or_earlier yx with eq | b
  · exact eq.symm
  exact False.elim (Std.lt_irrefl (Std.lt_trans (earlier_lt a) (earlier_lt b)))

theorem maximal_under_cut (vals : List (List Nat)) {p z : List Nat}
    (chosen : SkylineAudit.Maximal Dom (· ∈ vals) p) :
    SkylineAudit.Maximal Dom (· ∈ vals.filter (fun x => !below x p)) z ↔
      SkylineAudit.Maximal Dom (· ∈ vals) z ∧ z ≠ p := by
  have same (x : List Nat) : x ∈ vals.filter (fun q => !below q p) ↔ SkylineAudit.Residual Dom (· ∈ vals) p x := by
    simp [SkylineAudit.Residual]
  have eqv : (fun x => x ∈ vals.filter (fun q => !below q p)) = SkylineAudit.Residual Dom (· ∈ vals) p := by
    funext x; exact propext (same x)
  rw [eqv]
  constructor
  · intro rz
    refine ⟨(SkylineAudit.split Dom dom_trans chosen).mpr (Or.inr rz),?_⟩
    intro eq; subst z
    exact rz.1.2 (dom_refl _)
  · rintro ⟨m,ne⟩
    rcases (SkylineAudit.split Dom dom_trans chosen).mp m with block | residual
    · exact False.elim (ne (dom_antisymm block.2.1 block.2.2))
    · exact residual

theorem step_frontier (v : Values) (bs : List (Block e v axes)) (F : List (List Nat))
    (good : Good ((activeIds bs).map (vector v axes)) F) {p : Nat}
    (win : pick (Mask.oracle v) bs = some p) :
    let x := vector v axes p
    let next := update (Mask.oracle v) p bs
    x ∈ F ∧ Good ((activeIds next.rest).map (vector v axes)) (F.erase x) ∧
      ∀ z, z ∈ F.erase x ↔ z ∈ F ∧ z ≠ x := by
  obtain ⟨ip,largest⟩ := pick_spec (fun _ _ _ => rfl) bs win
  have chosen : SkylineAudit.Maximal Dom (· ∈ (activeIds bs).map (vector v axes)) (vector v axes p) := by
    refine ⟨List.mem_map.mpr ⟨p,ip,rfl⟩,?_⟩
    intro z hz pz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    rcases dom_eq_or_earlier pz with eq | bad
    · simpa only [eq] using pz
    · exact False.elim (Std.not_lt_of_ge (largest i hi) (earlier_lt bad))
  have cut := (update_spec v p bs).1
  have cutMap : (activeIds (update (Mask.oracle v) p bs).rest).map (vector v axes) =
      ((activeIds bs).map (vector v axes)).filter (fun z => !below z (vector v axes p)) := by
    rw [cut,List.filter_map]; rfl
  have er (z : List Nat) : z ∈ F.erase (vector v axes p) ↔ z ∈ F ∧ z ≠ vector v axes p := by
    rw [List.Nodup.mem_erase_iff good.1]; exact and_comm
  exact ⟨(good.2 _).mpr chosen, ⟨good.1.erase _,fun z => by rw [er,cutMap,maximal_under_cut _ chosen,good.2]⟩,er⟩

/-- Budgeted concrete pass: it succeeds exactly if its budget covers all
distinct maximal vectors, and each output ID is maximal in the initial input. -/
theorem rounds_result (v : Values) (b : Nat) (bs : List (Block e v axes)) (F : List (List Nat))
    (good : Good ((activeIds bs).map (vector v axes)) F) :
    let answer := (runRounds (Mask.oracle v) b bs).1
    (answer.isSome = true ↔ F.length ≤ b) ∧
    ∀ out, answer = some out → ∀ i, i ∈ out ↔ i ∈ activeIds bs ∧ vector v axes i ∈ F := by
  have no_front (empt : activeIds bs = []) : F = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    have h := ((good.2 z).mp hz).1
    simp [empt] at h
  have no_ids (hF : F = []) : activeIds bs = [] := by
    cases h : pick (Mask.oracle v) bs with
    | none => exact (pick_none _ _).mp h
    | some p =>
      have key := (step_frontier v bs F good h).1
      simp [hF] at key
  induction b generalizing bs F with
  | zero =>
    by_cases h : heads bs = []
    · have em : activeIds bs = [] := (pick_none (Mask.oracle v) bs).mp ((choose_none ..).mpr h)
      have ef := no_front em
      simp [runRounds,h,ef,em]
    · have ne : activeIds bs ≠ [] := fun em => h ((choose_none ..).mp ((pick_none (Mask.oracle v) bs).mpr em))
      have fne : F ≠ [] := fun ef => ne (no_ids ef)
      simp [runRounds,h,fne]
  | succ b ih =>
    have actual : (Charges.chooseCalls (Mask.oracle v) axes (heads bs)).1 = pick (Mask.oracle v) bs :=
      (Charges.choose_calls ..).1
    cases win : pick (Mask.oracle v) bs with
    | none =>
      have em := (pick_none _ _).mp win
      simp [runRounds,actual,win,em,no_front em]
    | some p =>
      let x := vector v axes p
      let changed := update (Mask.oracle v) p bs
      let G := F.erase x
      obtain ⟨xf,updated,er⟩ := step_frontier v bs F good win
      obtain ⟨cut,outs,_,_⟩ := update_spec v p bs
      have shorter : G.length+1 = F.length := by
        change (F.erase _).length+1 = F.length
        rw [List.length_erase_of_mem xf]
        have pos := List.length_pos_iff_exists_mem.mpr ⟨_,xf⟩
        omega
      obtain ⟨done,correct⟩ := ih changed.rest G updated
        (by intro em; apply List.eq_nil_iff_forall_not_mem.mpr; intro z hz;
            have hm := ((updated.2 z).mp hz).1; change z ∈ (activeIds changed.rest).map _ at hm; rw [em] at hm; simp at hm)
        (by intro hg; cases nxt : pick (Mask.oracle v) changed.rest with
            | none => exact (pick_none _ _).mp nxt
            | some y => have hy := (step_frontier v changed.rest G updated nxt).1; simp [hg] at hy)
      simp only [runRounds,actual,win]
      change (((runRounds _ b changed.rest).1.map _).isSome = true ↔ F.length ≤ b+1) ∧ _
      constructor
      · rw [Option.isSome_map,done]; omega
      · intro ans ha i
        cases hn : (runRounds (Mask.oracle v) b changed.rest).1 with
        | none =>
          change ((runRounds _ b changed.rest).1.map _) = some ans at ha
          rw [hn] at ha; contradiction
        | some tail =>
          change ((runRounds _ b changed.rest).1.map _) = some ans at ha
          rw [hn] at ha
          obtain rfl := Option.some.inj ha
          rw [List.mem_append,correct tail hn i]
          change i ∈ (update _ p bs).emit ∨ i ∈ activeIds (update _ p bs).rest ∧ _ ↔ _
          rw [outs,cut,er]
          simp only [List.mem_filter, Bool.not_eq_true',below_false_iff, beq_iff_eq]
          by_cases eq : vector v axes i = vector v axes p
          · simp [eq,xf]
          · have nle (hi : vector v axes i ∈ F) : ¬Dom (vector v axes i) (vector v axes p) := by
              intro ip
              have mx := (good.2 _).mp hi
              have pm := ((good.2 _).mp xf).1
              exact eq (dom_antisymm ip (mx.2 _ pm ip))
            grind

end SkylineAudit.Program

namespace SkylineAudit.Program
open SkylineAudit.Ranks SkylineAudit.Cost

def init (v : Values) (axes ids : List Nat) (e : Nat) : List (Block e v axes) × Nat := by
  let b := budget ids.length e
  let gs := chunks (b-1) ids
  have size (g) (hg : g ∈ gs) : g.length ≤ 2^e := by
    have a := (chunk_spec (b-1) ids).2.1 g hg
    have h : b ≤ 2^e := Nat.min_le_right .. 
    have pos := Nat.one_le_two_pow (n := e)
    omega
  exact start v axes e gs size

theorem init_spec (v : Values) (axes ids : List Nat) (e : Nat) :
    let b := budget ids.length e
    let s := init v axes ids e
    (activeIds s.1).Perm ids ∧ b*s.1.length ≤ 2*ids.length ∧
    s.2 ≤ 3*ids.length*axes.length*e := by
  let b := budget ids.length e
  have ab : b ≤ ids.length := Nat.min_le_left ..
  obtain ⟨fg,sm,space⟩ := chunk_spec (b-1) ids
  obtain ⟨perm,len,charge⟩ := start_spec v axes e (chunks (b-1) ids) (by
    intro g hg; have := sm g hg; have : b ≤ 2^e := Nat.min_le_right ..
    have := Nat.one_le_two_pow (n := e); omega)
  rw [fg] at perm charge
  refine ⟨perm,?_,charge⟩
  change b*(start _ _ _ _ _).1.length ≤ 2*ids.length
  rw [len,Nat.mul_comm b]
  have h := Nat.mul_le_mul_left (chunks (b-1) ids).length (show b ≤ b-1+1 by omega)
  omega

def pass (v : Values) (axes ids : List Nat) (e : Nat) : Option (List Nat) × Nat :=
  let (blocks,prep) := init v axes ids e
  let (out,probes) := runRounds (Mask.oracle v) (budget ids.length e) blocks
  (out,prep+probes)

theorem pass_cost (v : Values) (axes ids : List Nat) (e : Nat) (ep : 0 < e) :
    (pass v axes ids e).2 ≤ 16*(ids.length*axes.length)*e := by
  obtain ⟨_,cap,pre⟩ := init_spec v axes ids e
  have s := rounds_cost (budget ids.length e) (init v axes ids e).1
  have capScale := Nat.mul_le_mul_right (2*e+4) (Nat.mul_le_mul_right axes.length cap)
  have cf : 3*e+2*(2*e+4) ≤ 16*e := by omega
  calc _ ≤ 3*ids.length*axes.length*e + (2*ids.length)*axes.length*(2*e+4) :=
          Nat.add_le_add pre (Nat.le_trans s capScale)
       _ = (ids.length*axes.length)*(3*e+2*(2*e+4)) := by grind
       _ ≤ (ids.length*axes.length)*(16*e) := Nat.mul_le_mul_left _ cf
       _ = _ := by ac_rfl

theorem pass_result (v : Values) (axes ids : List Nat) (e : Nat)
    (F : List (List Nat)) (good : Good (ids.map (vector v axes)) F) :
    let answer := (pass v axes ids e).1
    (answer.isSome = true ↔ F.length ≤ budget ids.length e) ∧
    ∀ out, answer = some out → ∀ i, i ∈ out ↔ i ∈ ids ∧ vector v axes i ∈ F := by
  let bs := (init v axes ids e).1
  have perm : (activeIds bs).Perm ids := (init_spec ..).1
  have eqv : (fun z => z ∈ (activeIds bs).map (vector v axes)) = (fun z => z ∈ ids.map (vector v axes)) := by
    funext z; exact propext ((perm.map _).mem_iff)
  have sortedGood : Good ((activeIds bs).map (vector v axes)) F := by
    exact ⟨good.1, fun z => by rw [eqv]; exact good.2 z⟩
  obtain ⟨success, answer⟩ := rounds_result v (budget ids.length e) bs F sortedGood
  exact ⟨success, fun out hit i => (answer out hit i).trans (and_congr perm.mem_iff Iff.rfl)⟩

/-- Specification-only canonical representation of distinct maximal vectors. -/
def unique : List (List Nat) → List (List Nat)
  | [] => []
  | x::xs => if x ∈ xs then unique xs else x::unique xs

theorem unique_spec (xs : List (List Nat)) :
    (unique xs).Nodup ∧ ∀ x, x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons h t ih =>
    obtain ⟨nd,mem⟩ := ih
    by_cases inside : h ∈ t
    · simp only [unique,inside,↓reduceIte,nd,true_and,List.mem_cons,mem]
      intro x; constructor
      · exact Or.inr
      · rintro (rfl | ht); exact inside; exact ht
    · simp [unique,inside,nd,mem]

def frontier (xs : List (List Nat)) := unique (peel xs.length xs)
theorem frontier_good (xs : List (List Nat)) : Good xs (frontier xs) :=
  ⟨(unique_spec _).1, fun z => ((unique_spec _).2 z).trans (peel_correct _ xs (Nat.le_refl _) z)⟩

def solve (v : Values) (d : Nat) (ids : List Nat) : Option (List Nat) × Nat :=
  if ids.isEmpty then (some [],0) else Schedule.run ids.length (pass v (List.range d) ids)

/-- Noiseless skyline via actual strict-coordinate comparisons. Correct for
all coordinate ties, input orders and dimensions. The output parameter is the
number of distinct maximal vectors in the mathematical specification. -/
theorem noiseless (v : Values) (d : Nat) (ids : List Nat) :
    let axes := List.range d
    let vals := ids.map (vector v axes)
    let h := (frontier vals).length
    ∃ out, (solve v d ids).1 = some out ∧
      (∀ i, i ∈ out ↔ SkylineAudit.Maximal (fun x y => Dom (vector v axes x) (vector v axes y)) (· ∈ ids) i) ∧
      (solve v d ids).2 ≤ 64*(ids.length*d)*(1+h.log2) := by
  let axes := List.range d
  let vals := ids.map (vector v axes)
  let F := frontier vals
  have gd : Good vals F := frontier_good vals
  by_cases empty : ids = []
  · subst ids
    exact ⟨[],rfl,by simp [SkylineAudit.Maximal],Nat.zero_le _⟩
  · have within : F.length ≤ ids.length := by
      have : F ⊆ vals := fun z hz => ((gd.2 z).mp hz).1
      simpa [vals] using gd.1.length_le_of_subset this
    have nonempty : 0 < F.length := by
      have exists_id := List.length_pos_iff.mpr empty
      have vn : vals ≠ [] := by simpa [vals] using empty
      letI : Max (List Nat) := maxOfLe
      cases h : vals.max? with
      | none => exact False.elim (vn (List.max?_eq_none_iff.mp h))
      | some z =>
        obtain ⟨zm,best⟩ := List.max?_eq_some_iff.mp h
        apply List.length_pos_iff_exists_mem.mpr
        refine ⟨z,(gd.2 _).mpr ⟨zm,fun y hy zy => ?_⟩⟩
        rcases dom_eq_or_earlier zy with eq | lt
        · simpa [eq] using zy
        · exact False.elim (Std.not_lt_of_ge (best _ hy) (earlier_lt lt))
    obtain ⟨e,out,sol,hit,cost⟩ := Schedule.run_spec (pass v axes ids) ids.length F.length
      (16*(ids.length*d)) within nonempty (fun e _ => (pass_result v axes ids e F gd).1)
      (fun e ep => by simpa [axes] using pass_cost v axes ids e ep)
    have on : solve v d ids = Schedule.run ids.length (pass v axes ids) := by simp [solve,empty,axes]
    rw [on]
    refine ⟨out,sol,?_,?_⟩
    · intro i
      rw [(pass_result _ _ _ e _ gd).2 out hit i, gd.2]
      simp only [SkylineAudit.Maximal,vals,List.mem_map]
      constructor
      · rintro ⟨mem,_,all⟩
        exact ⟨mem,fun y ym => all _ ⟨y,ym,rfl⟩⟩
      · rintro ⟨mem,all⟩
        exact ⟨mem,⟨i,mem,rfl⟩,fun z ⟨j,hj,eq⟩ => eq ▸ all _ hj⟩
    · change (Schedule.run _ _).2 ≤ 64*(ids.length*d)*(1+F.length.log2)
      calc _ ≤ 4*(16*(ids.length*d))*(1+F.length.log2) := cost
           _ = _ := by grind

#print axioms noiseless
end SkylineAudit.Program

namespace SkylineAudit.Program
open SkylineAudit.Cost

/-- Computational state indexed only by input IDs. No values or ranks are
available to solveOracle: its sole access to hidden coordinates is lt. -/
structure RawBlock where
  ids : List Nat
  cols : List (Nat × List Nat)

def rawCol (c : Col e v) := (c.axis,c.ids)
def rawBlock (b : Block e v axes) : RawBlock := ⟨b.active,b.cols.map rawCol⟩

def rawColumns (lt : Oracle) (e : Nat) (ids : List Nat) :
    List Nat → List (Nat × List Nat) × Nat
  | [] => ([],0)
  | a::axes =>
    let (col,cc) := sort (fun i j => !lt a j i) e ids
    let (cs,k) := rawColumns lt e ids axes
    ((a,col)::cs,cc+k)

theorem raw_columns_eq (v axes e ids small) :
    rawColumns (Mask.oracle v) e ids axes =
      (((Mask.prepare v e ids small axes).1.map rawCol),(Mask.prepare v e ids small axes).2) := by
  induction axes with
  | nil => rfl
  | cons a axes ih =>
    simp only [rawColumns,ih,Mask.prepare,List.map_cons]
    rfl

def rawBlockInit (lt : Oracle) (axes : List Nat) (e : Nat) (ids : List Nat) : RawBlock × Nat :=
  let (order,c) := Charges.sortCalls (fun i j => Charges.lexCalls lt axes j i) e ids
  let (cols,q) := rawColumns lt e ids axes
  (⟨order,cols⟩,c+q)

theorem raw_block_eq (v axes e ids small) :
    rawBlockInit (Mask.oracle v) axes e ids =
      (rawBlock (block v axes e ids small).1,(block v axes e ids small).2) := by
  simp only [rawBlockInit,raw_columns_eq v axes e ids small]
  rfl

def rawStart (lt : Oracle) (axes : List Nat) (e : Nat) : List (List Nat) → List RawBlock × Nat
  | [] => ([],0)
  | g::gs =>
    let (b,c) := rawBlockInit lt axes e g
    let (bs,t) := rawStart lt axes e gs
    (b::bs,c+t)

theorem raw_start_eq (v axes e gs sm) :
    rawStart (Mask.oracle v) axes e gs =
      ((start v axes e gs sm).1.map rawBlock,(start v axes e gs sm).2) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    let smg := sm g (by simp)
    let smgs := fun z (hz : z ∈ gs) => sm z (by simp [hz])
    simp only [rawStart,raw_block_eq v axes e g smg,ih smgs,start,List.map_cons]

def rawMasks (lt : Oracle) (e p : Nat) : List (Nat × List Nat) → List Mask.AxisMask × Nat
  | [] => ([],0)
  | (a,ids)::cols =>
    let (w,x) := Mask.probePrefix ids e (fun i => !lt a p i)
    let (s,y) := Mask.probePrefix ids e (fun i => lt a i p)
    let (rest,c) := rawMasks lt e p cols
    (⟨w,s⟩::rest,x+y+c)

theorem raw_masks_eq (lt : Oracle) (p : Nat) (cols : List (Col e v)) :
    rawMasks lt e p (cols.map rawCol) = Mask.classify lt p cols := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,rawCol,rawMasks,ih,Mask.classify,Mask.axisMask]

structure RawChange where
  blocks : List RawBlock
  emit : List Nat
  calls : Nat

def rawUpdate (lt : Oracle) (e p : Nat) : List RawBlock → RawChange
  | [] => ⟨[],[],0⟩
  | b::bs =>
    let (m,c) := rawMasks lt e p b.cols
    let s := rawUpdate lt e p bs
    ⟨{ b with ids := b.ids.filter (fun i => !Mask.weakAll m i) }::s.blocks,
      b.ids.filter (Mask.equalAll m) ++ s.emit,c+s.calls⟩

theorem raw_update_eq (lt : Oracle) (p : Nat) (bs : List (Block e v axes)) :
    let s := update lt p bs
    rawUpdate lt e p (bs.map rawBlock) = ⟨s.rest.map rawBlock,s.emit,s.calls⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,rawUpdate,rawBlock,raw_masks_eq,ih,update,Block.keep]

def rawRounds (lt : Oracle) (axes : List Nat) (e : Nat) : Nat → List RawBlock → Option (List Nat) × Nat
  | 0, bs => (if (bs.filterMap (fun b => b.ids.head?)).isEmpty then some [] else none,0)
  | b+1, bs =>
    let (pick,c) := Charges.chooseCalls lt axes (bs.filterMap (fun z => z.ids.head?))
    match pick with
    | none => (some [],0)
    | some p =>
      let s := rawUpdate lt e p bs
      let (out,k) := rawRounds lt axes e b s.blocks
      (out.map (fun tail => s.emit ++ tail),c+s.calls+k)

theorem raw_rounds_eq (lt : Oracle) (b : Nat) (bs : List (Block e v axes)) :
    rawRounds lt axes e b (bs.map rawBlock) = runRounds lt b bs := by
  have hs : (bs.map rawBlock).filterMap (fun z => z.ids.head?) = heads bs := by
    simp only [List.filterMap_map,heads]; rfl
  induction b generalizing bs with
  | zero => simp only [rawRounds,hs,runRounds]
  | succ b ih =>
    simp only [rawRounds,hs,runRounds]
    split
    next => rfl
    next p _ =>
      rw [raw_update_eq]
      rw [ih]; simp only [List.filterMap_map,heads]; rfl

def rawPass (lt : Oracle) (axes ids : List Nat) (e : Nat) : Option (List Nat) × Nat :=
  let b := budget ids.length e
  let (bs,c) := rawStart lt axes e (chunks (b-1) ids)
  let (out,k) := rawRounds lt axes e b bs
  (out,c+k)

theorem raw_pass_eq (v axes ids e) : rawPass (Mask.oracle v) axes ids e = pass v axes ids e := by
  let b := budget ids.length e
  have small (g) (hg : g ∈ chunks (b-1) ids) : g.length ≤ 2^e := by
    have sm := (chunk_spec (b-1) ids).2.1 g hg
    have : b ≤ 2^e := Nat.min_le_right ..
    have := Nat.one_le_two_pow (n:=e)
    omega
  have hs := raw_start_eq v axes e _ small
  dsimp [b] at hs
  simp only [rawPass,hs,raw_rounds_eq,pass,init]

def solveOracle (lt : Oracle) (d : Nat) (ids : List Nat) : Option (List Nat) × Nat :=
  if ids.isEmpty then (some [],0) else Schedule.run ids.length (rawPass lt (List.range d) ids)

theorem solveOracle_eq (v : Values) (d : Nat) (ids : List Nat) :
    solveOracle (Mask.oracle v) d ids = solve v d ids := by
  have f : rawPass (Mask.oracle v) (List.range d) ids = pass v (List.range d) ids :=
    funext (fun e => raw_pass_eq v (List.range d) ids e)
  simp only [solveOracle,solve,f]

#print axioms solveOracle_eq
end SkylineAudit.Program
