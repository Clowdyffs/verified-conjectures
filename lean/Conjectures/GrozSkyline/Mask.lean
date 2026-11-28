import Conjectures.GrozSkyline.Cost

namespace SkylineAudit.Mask
open SkylineAudit.Ranks

/-- A prepared batch column in input-ID space. The coordinate map occurs only
in erased evidence: the executable queries accept just a Boolean oracle. -/
structure PrefixColumn (e : Nat) (v : Nat → Nat → Nat) where
  axis : Nat
  ids : List Nat
  small : ids.length ≤ 2^e
  sorted : ids.Pairwise (fun i j => v i axis ≤ v j axis)

/-- Reindex the search tree for the semantic proof. This map is never used by the algorithm. -/
private def rekey (f : Nat → Nat) : Column → Column
  | .leaf => .leaf
  | .node l x r => .node (rekey f l) (f x) (rekey f r)

private theorem rekey_keys (f : Nat → Nat) (t : Column) :
    (rekey f t).keys = t.keys.map f := by
  induction t <;> simp_all [rekey, Column.keys]

private theorem rekey_height (f : Nat → Nat) (t : Column) :
    (rekey f t).height = t.height := by
  induction t <;> simp_all [rekey, Column.height]

private theorem rekey_search (f : Nat → Nat) (test : Nat → Bool) (t : Column) :
    (rekey f t).search test = t.search (fun i => test (f i)) := by
  induction t with
  | leaf => rfl
  | node l x r il ir =>
    simp [rekey, Column.search, il, ir, rekey_keys]

private theorem take_filter (xs : List Nat) (test : Nat → Bool)
    (sorted : xs.Pairwise (fun x y => test y = true → test x = true)) :
    xs.take (xs.filter test).length = xs.filter test := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    cases h : test x with
    | true => simp [h, ih tail]
    | false =>
      have hn : xs.filter test = [] := List.filter_eq_nil_iff.mpr (by
        intro y hy p
        have := head y hy p
        simp_all)
      simp [h,hn]

/-- Binary search over the actual input IDs, then select a prefix using local integer operations. -/
def probePrefix (ids : List Nat) (e : Nat) (test : Nat → Bool) : List Nat × Nat :=
  let (k,c) := (Column.fromSorted (e+1) ids).search test
  (ids.take k, c)

theorem prefix_spec (col : PrefixColumn e v) (test : Nat → Bool)
    (mono : ∀ {a b}, a ≤ b → test b = true → test a = true) :
    let onId := fun i => test (v i col.axis)
    let ans := probePrefix col.ids e onId
    ans.1 = col.ids.filter onId ∧ ans.2 ≤ e+1 := by
  let f := fun i => v i col.axis
  let t := Column.fromSorted (e+1) col.ids
  have hkeys : t.keys = col.ids := Column.build_keys _ _ (by
    rw [Nat.pow_succ]; have := col.small; have := Nat.one_le_two_pow (n := e); omega)
  have sorted : ((rekey f t).keys).Pairwise (· ≤ ·) := by
    rw [rekey_keys, hkeys, List.pairwise_map]
    exact col.sorted
  have ⟨ok, cost⟩ := search_correct test mono _ (Column.ordered_of_keys _ sorted)
  rw [rekey_search, rekey_keys, hkeys, List.filter_map, List.length_map] at ok
  rw [rekey_search, rekey_height] at cost
  change col.ids.take (t.search _).1 = _ ∧ (t.search _).2 ≤ _
  · constructor
    · rw [ok]
      apply take_filter
      exact col.sorted.imp (fun h => mono h)
    · exact Nat.le_trans cost (Column.build_height _ _)

structure AxisMask where
  weak : List Nat
  strict : List Nat

/-- The first test checks i ≤ p via not(p<i); the second checks i<p directly. -/
def axisMask (lt : Nat → Nat → Nat → Bool) (p : Nat) (col : PrefixColumn e v) : AxisMask × Nat :=
  let (weak,w) := probePrefix col.ids e (fun i => !lt col.axis p i)
  let (strict,s) := probePrefix col.ids e (fun i => lt col.axis i p)
  (⟨weak,strict⟩,w+s)

def classify (lt : Nat → Nat → Nat → Bool) (p : Nat) :
    List (PrefixColumn e v) → List AxisMask × Nat
  | [] => ([],0)
  | col :: cols =>
    let (m,c) := axisMask lt p col
    let (ms,s) := classify lt p cols
    (m :: ms,c+s)

def weakAll (ms : List AxisMask) (i : Nat) : Bool := ms.all (fun m => m.weak.contains i)

def equalAll (ms : List AxisMask) (i : Nat) : Bool :=
  ms.all (fun m => m.weak.contains i && !m.strict.contains i)

def oracle (v : Nat → Nat → Nat) (a i j : Nat) : Bool := decide (v i a < v j a)

private theorem axisMask_spec (v : Nat → Nat → Nat) (p : Nat) (col : PrefixColumn e v) :
    let got := axisMask (oracle v) p col
    got.1.weak = col.ids.filter (fun i => decide (v i col.axis ≤ v p col.axis)) ∧
    got.1.strict = col.ids.filter (fun i => decide (v i col.axis < v p col.axis)) ∧
    got.2 ≤ 2*(e+1) := by
  let weak := fun x => !decide (v p col.axis < x)
  let strict := fun x => decide (x < v p col.axis)
  have ⟨w,wc⟩ := prefix_spec col weak (by simp [weak]; omega)
  have ⟨s,sc⟩ := prefix_spec col strict (by simp [strict]; omega)
  change (probePrefix _ _ _).1 = _ ∧ (probePrefix _ _ _).1 = _ ∧ (probePrefix _ _ _).2 + (probePrefix _ _ _).2 ≤ _
  change _ = _ ∧ _ = _ ∧ (probePrefix col.ids e (fun i => weak (v i col.axis))).2 +
      (probePrefix col.ids e (fun i => strict (v i col.axis))).2 ≤ _
  refine ⟨?_,s,by omega⟩
  change (probePrefix _ _ (fun i => weak (v i col.axis))).1 = _
  rw [w]
  congr 1
  funext i
  change (!decide (_ < _)) = decide (_ ≤ _)
  by_cases h : v p col.axis < v i col.axis <;> simp [h] <;> omega

theorem classify_cost (v : Nat → Nat → Nat) (p : Nat) (cs : List (PrefixColumn e v)) :
    (classify (oracle v) p cs).2 ≤ cs.length * (2*(e+1)) := by
  induction cs with
  | nil => simp [classify]
  | cons c cs ih =>
    change _ + _ ≤ (cs.length + 1) * _
    rw [Nat.succ_mul, Nat.add_comm (cs.length * _)]
    exact Nat.add_le_add (axisMask_spec v p c).2.2 ih

theorem classify_weak (v : Nat → Nat → Nat) (p i : Nat) (cs : List (PrefixColumn e v))
    (resident : ∀ c ∈ cs, i ∈ c.ids) :
    weakAll (classify (oracle v) p cs).1 i = true ↔ ∀ c ∈ cs, v i c.axis ≤ v p c.axis := by
  induction cs with
  | nil => simp [classify,weakAll]
  | cons c cs ih =>
    have hc := resident c (by simp)
    have h := ih (fun z hz => resident z (by simp [hz]))
    change ((classify (oracle v) p (c::cs)).1.all _) = true ↔ _
    simp only [classify,List.all_cons,Bool.and_eq_true,List.forall_mem_cons]
    rw [(axisMask_spec v p c).1]
    simpa [weakAll,hc] using and_congr (Iff.rfl (a := v i c.axis ≤ v p c.axis)) h

theorem classify_equal (v : Nat → Nat → Nat) (p i : Nat) (cs : List (PrefixColumn e v))
    (resident : ∀ c ∈ cs, i ∈ c.ids) :
    equalAll (classify (oracle v) p cs).1 i = true ↔ ∀ c ∈ cs, v i c.axis = v p c.axis := by
  induction cs with
  | nil => simp [classify,equalAll]
  | cons c cs ih =>
    have hc := resident c (by simp)
    have h := ih (fun z hz => resident z (by simp [hz]))
    change ((classify (oracle v) p (c::cs)).1.all _) = true ↔ _
    simp only [classify,List.all_cons,Bool.and_eq_true,List.forall_mem_cons]
    rw [(axisMask_spec v p c).1,(axisMask_spec v p c).2.1]
    change (_ ∧ _) ∧ equalAll (classify (oracle v) p cs).1 i = true ↔ _
    rw [h]
    apply and_congr_left'
    simp [hc]
    omega

#print axioms classify_weak
#print axioms classify_equal
#print axioms classify_cost
end SkylineAudit.Mask

namespace SkylineAudit.Mask

/-- Sort actual input IDs by a single raw strict-less probe per comparison. -/
def prepareAxis (v : Nat → Nat → Nat) (e : Nat) (ids : List Nat)
    (small : ids.length ≤ 2^e) (a : Nat) : PrefixColumn e v × Nat := by
  let cmp := fun i j => !oracle v a j i
  let ans := Cost.sort cmp e ids
  have reflCmp (i j : Nat) : cmp i j = true ↔ v i a ≤ v j a := by simp [cmp,oracle]
  have perm : ans.1.Perm ids := (Cost.sort_cost cmp e ids small).1
  have h := Cost.sort_ordered cmp (fun i j k ij jk => (reflCmp i k).2
    (Nat.le_trans ((reflCmp i j).1 ij) ((reflCmp j k).1 jk))) (fun i j => by
      rcases Nat.le_total (v i a) (v j a) with le | ge
      · simp [(reflCmp _ _).2 le]
      · simp [(reflCmp _ _).2 ge]) e ids small
  exact (⟨a, ans.1,perm.length_eq ▸ small,h.imp (fun {i j} h => (reflCmp i j).1 h)⟩, ans.2)

@[simp] theorem prepareAxis_axis (v : Nat → Nat → Nat) (e : Nat) (ids : List Nat)
    (small : ids.length ≤ 2^e) (a : Nat) : (prepareAxis v e ids small a).1.axis = a := rfl

theorem prepareAxis_perm (v : Nat → Nat → Nat) (e : Nat) (ids : List Nat)
    (small : ids.length ≤ 2^e) (a : Nat) : (prepareAxis v e ids small a).1.ids.Perm ids :=
  (Cost.sort_cost _ e ids small).1

theorem prepareAxis_cost (v : Nat → Nat → Nat) (e : Nat) (ids : List Nat)
    (small : ids.length ≤ 2^e) (a : Nat) : (prepareAxis v e ids small a).2 ≤ ids.length * e :=
  (Cost.sort_cost _ e ids small).2

/-- Prepare all the requested columns of one batch and count their actual comparisons. -/
def prepare (v : Nat → Nat → Nat) (e : Nat) (ids : List Nat) (small : ids.length ≤ 2^e) :
    List Nat → List (PrefixColumn e v) × Nat
  | [] => ([],0)
  | a :: as =>
    let (c,k) := prepareAxis v e ids small a
    let (cs,t) := prepare v e ids small as
    (c::cs,k+t)

@[simp] theorem prepare_axes (v : Nat → Nat → Nat) (e : Nat) (ids : List Nat)
    (small : ids.length ≤ 2^e) (axes : List Nat) :
    ((prepare v e ids small axes).1.map PrefixColumn.axis) = axes := by
  induction axes <;> simp_all [prepare]

theorem prepare_perm (v : Nat → Nat → Nat) (e : Nat) (ids : List Nat)
    (small : ids.length ≤ 2^e) (axes : List Nat) :
    ∀ c ∈ (prepare v e ids small axes).1, c.ids.Perm ids := by
  induction axes with
  | nil => simp [prepare]
  | cons a as ih =>
    simp only [prepare, List.forall_mem_cons]
    exact ⟨prepareAxis_perm ..,ih⟩

theorem prepare_cost (v : Nat → Nat → Nat) (e : Nat) (ids : List Nat)
    (small : ids.length ≤ 2^e) (axes : List Nat) :
    (prepare v e ids small axes).2 ≤ axes.length * (ids.length * e) := by
  induction axes with
  | nil => simp [prepare]
  | cons a as ih =>
    change _ + _ ≤ (as.length+1) * _
    rw [Nat.succ_mul, Nat.add_comm (as.length * _)]
    exact Nat.add_le_add (prepareAxis_cost v e ids small a) ih

#print axioms prepare_perm
#print axioms prepare_cost
end SkylineAudit.Mask
