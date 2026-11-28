import Conjectures.GrozSkyline.Foundations

namespace SkylineAudit.Cost
variable {α : Type}

/-- Executable merge charging one unit for each call of its comparison argument. -/
def merge (cmp : α → α → Bool) : List α → List α → List α × Nat
  | [], ys => (ys, 0)
  | x :: xs, [] => (x :: xs, 0)
  | x :: xs, y :: ys =>
    if cmp x y then
      let (zs, c) := merge cmp xs (y :: ys)
      (x :: zs, c+1)
    else
      let (zs, c) := merge cmp (x :: xs) ys
      (y :: zs, c+1)

theorem merge_spec (cmp : α → α → Bool) (xs ys : List α) :
    (merge cmp xs ys).1 = List.merge xs ys cmp ∧
    (merge cmp xs ys).2 ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [merge]
    | cons y ys jr =>
      cases h : cmp x y with
      | true =>
        have ⟨a,b⟩ := ih (y :: ys)
        constructor
        · simp [merge, h, a]
        · simp only [merge, h, ↓reduceIte, List.length_cons] at *
          omega
      | false =>
        have ⟨a,b⟩ := jr
        constructor
        · simp [merge, h, a]
        · simp only [merge, h, Bool.false_eq_true, ↓reduceIte, List.length_cons] at *
          omega

/-- A split bounded by exponent e (batch size at most 2^e). -/
def sort (cmp : α → α → Bool) : Nat → List α → List α × Nat
  | 0, xs => (xs, 0)
  | e+1, xs =>
    let cut := xs.length/2
    let (ls, lc) := sort cmp e (xs.take cut)
    let (rs, rc) := sort cmp e (xs.drop cut)
    let (out, mc) := merge cmp ls rs
    (out, lc + rc + mc)

theorem sort_cost (cmp : α → α → Bool) (e : Nat) (xs : List α)
    (size : xs.length ≤ 2^e) :
    (sort cmp e xs).1.Perm xs ∧ (sort cmp e xs).2 ≤ xs.length * e := by
  induction e generalizing xs with
  | zero => simp [sort, List.Perm.refl]
  | succ e ih =>
    let cut := xs.length/2
    let l := xs.take cut
    let r := xs.drop cut
    have hl : l.length = cut := by simp [l,cut,Nat.div_le_self]
    have hr : r.length = xs.length-cut := by simp [r]
    have hs : 2^(e+1) = 2^e * 2 := Nat.pow_succ _ _
    have nsum : l.length+r.length = xs.length := by simp [hl,hr,cut]; omega
    obtain ⟨pl,cl⟩ := ih l (by rw [hl]; dsimp [cut]; omega)
    obtain ⟨pr,cr⟩ := ih r (by rw [hr]; dsimp [cut]; omega)
    have ⟨pm,cm⟩ := merge_spec cmp (sort cmp e l).1 (sort cmp e r).1
    change (merge cmp _ _).1.Perm xs ∧ _+_+(merge cmp _ _).2 ≤ _
    rw [pm]
    constructor
    · have h := (List.merge_perm_append cmp).trans (List.Perm.append pl pr)
      simpa [l,r,List.take_append_drop] using h
    · rw [pl.length_eq, pr.length_eq, nsum] at cm
      calc _ ≤ l.length*e + r.length*e + xs.length := Nat.add_le_add (Nat.add_le_add cl cr) cm
           _ = xs.length * (e+1) := by rw [← Nat.add_mul, nsum, Nat.mul_succ]

#print axioms sort_cost
end SkylineAudit.Cost

namespace SkylineAudit.Cost
variable {α : Type}

theorem sort_ordered (cmp : α → α → Bool)
    (trans : ∀ a b c, cmp a b → cmp b c → cmp a c)
    (total : ∀ a b, cmp a b || cmp b a)
    (e : Nat) (xs : List α) (hsize : xs.length ≤ 2^e) :
    (sort cmp e xs).1.Pairwise (fun x y => cmp x y = true) := by
  induction e generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sort]
    | cons x xs =>
      cases xs with
      | nil => simp [sort]
      | cons a tail => simp [Nat.pow_zero] at hsize
  | succ e ih =>
    let cut := xs.length/2
    let l := xs.take cut
    let r := xs.drop cut
    have a : l.length ≤ 2^e := by
      simp only [l, cut, List.length_take]
      rw [Nat.pow_succ] at hsize
      omega
    have b : r.length ≤ 2^e := by
      simp only [r, cut, List.length_drop]
      rw [Nat.pow_succ] at hsize
      omega
    change (merge cmp (sort cmp e l).1 (sort cmp e r).1).1.Pairwise (fun x y => cmp x y = true)
    rw [(merge_spec _ _ _).1]
    exact List.pairwise_merge trans total _ _ (ih _ a) (ih _ b)

/-- For a positive budget b, this equals ceil(n/b) on nonempty inputs. -/
def batches (n b : Nat) := (n-1)/b+1

theorem capacity (n b : Nat) (bn : b ≤ n) :
    b * batches n b ≤ 2*n := by
  have h := Nat.div_mul_le_self (n-1) b
  rw [batches, Nat.mul_add, Nat.mul_one, Nat.mul_comm b ((n-1)/b)]
  omega

def budget (n e : Nat) := min n (2^e)

/-- Worst-case accounting envelope. Sort and tie scan: at most (e+1) per
coordinate and point. Pivot and rank probes: at most 2 + 2*(e+1) per
coordinate and batch in each of b rounds. -/
def phase (n d e : Nat) :=
  n*d*(e+1) + (budget n e * batches n (budget n e))*d*(2*e+4)

theorem phase_bound (n d e : Nat) (ep : 1 ≤ e) :
    phase n d e ≤ 14*(n*d)*e := by
  have cap := capacity n (budget n e) (Nat.min_le_left ..)
  have scaled := Nat.mul_le_mul_right (2*e+4) (Nat.mul_le_mul_right d cap)
  have coeff : (e+1)+2*(2*e+4) ≤ 14*e := by omega
  calc
    phase n d e ≤ n*d*(e+1) + (2*n)*d*(2*e+4) :=
      Nat.add_le_add_left scaled _
    _ = (n*d)*((e+1)+2*(2*e+4)) := by grind
    _ ≤ (n*d)*(14*e) := Nat.mul_le_mul_left _ coeff
    _ = _ := by ac_rfl

/-- Sum a phase quantity through and including the final successful phase. -/
def cumulative (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | t+1 => cumulative f t + f (t+1)

theorem cumsum_bound (f : Nat → Nat) (K : Nat)
    (hf : ∀ i, f i ≤ K * 2^i) (t : Nat) :
    cumulative f t + K ≤ 2*(K * 2^t) := by
  induction t with
  | zero =>
    have h := hf 0
    simp only [cumulative, Nat.pow_zero, Nat.mul_one] at *
    omega
  | succ t ih =>
    have h := hf (t+1)
    rw [Nat.pow_succ, ← Nat.mul_assoc K] at h
    rw [cumulative, Nat.pow_succ, ← Nat.mul_assoc K]
    omega

/-- A successful final phase t>0 was preceded by an exhausted budget.
Clamping at n cannot cause an earlier forced stop because h ≤ n. -/
def precededByExhaustion (n h : Nat) : Nat → Prop
  | 0 => True
  | t+1 => budget n (2^t) < h

theorem charged_queries (n d h t : Nat) (nh : h ≤ n) (pos : 0 < h)
    (stop : precededByExhaustion n h t)
    (actual : Nat → Nat) (localCosts : ∀ i, actual i ≤ phase n d (2^i)) :
    cumulative actual t ≤ 56 * (n*d) * (1 + h.log2) := by
  let K := 14*(n*d)
  have hf (i : Nat) : actual i ≤ K*2^i :=
    Nat.le_trans (localCosts i) (phase_bound n d (2^i) Nat.one_le_two_pow)
  have sum := cumsum_bound actual K hf t
  have top : 2^t ≤ 2*(1+h.log2) := by
    cases t with
    | zero => simp; omega
    | succ t =>
      change min n (2^(2^t)) < h at stop
      have last : 2^(2^t) ≤ h := by omega
      have e : 2^t ≤ h.log2 := (Nat.le_log2 (by omega)).2 last
      rw [Nat.pow_succ]
      omega
  calc
    cumulative actual t ≤ 2 * (K * 2^t) := by omega
    _ ≤ 2*(K*(2*(1+h.log2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ top)
    _ = _ := by dsimp [K]; grind

#print axioms charged_queries
end SkylineAudit.Cost

namespace SkylineAudit.Cost

/-- Counts atomic strict-less comparisons of actual coordinates, including
the second comparison needed for a tie. Comparable tuples have equal length. -/
def lexCompare : List Nat → List Nat → Ordering × Nat
  | [], [] => (.eq,0)
  | [], _ :: _ => (.lt,0)
  | _ :: _, [] => (.gt,0)
  | x :: xs, y :: ys =>
    if x < y then (.lt,1) else if y < x then (.gt,2) else
      let (o,c) := lexCompare xs ys
      (o,c+2)

theorem lexCompare_cost (xs ys : List Nat) : (lexCompare xs ys).2 ≤ 2*xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lexCompare]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lexCompare]
    | cons y ys =>
      have h := ih ys
      simp only [lexCompare, List.length_cons]
      split
      · simp; omega
      · split <;> simp <;> omega

/-- Aggregates costs indexed by individual operations. -/
def charge (ops : List Nat) : Nat := ops.sum

theorem total_bounded (ops : List Nat) (bound : Nat)
    (h : ∀ c ∈ ops, c ≤ bound) : ops.sum ≤ ops.length * bound := by
  induction ops with
  | nil => simp
  | cons c cs ih =>
    have a := h c (by simp)
    have b := ih (fun z hz => h z (by simp [hz]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Sorts the lists of IDs for all batch columns and counts a separate linear
tie scan of each column. The comparison relation in this abstraction may be
different for each column, as it is in the skyline algorithm. -/
def preprocessing {α : Type} (e : Nat) : List ((α → α → Bool) × List α) → Nat
  | [] => 0
  | (cmp,xs) :: cs => (sort cmp e xs).2 + xs.length + preprocessing e cs

def totalKeys {α : Type} : List ((α → α → Bool) × List α) → Nat
  | [] => 0
  | (_,xs) :: cs => xs.length + totalKeys cs

theorem preprocessing_cost {α : Type} (e : Nat) (cols : List ((α → α → Bool) × List α))
    (small : ∀ z ∈ cols, z.2.length ≤ 2^e) :
    preprocessing e cols ≤ totalKeys cols * (e+1) := by
  induction cols with
  | nil => simp [preprocessing,totalKeys]
  | cons z cs ih =>
    rcases z with ⟨cmp,xs⟩
    have a := (sort_cost cmp e xs (small (cmp,xs) (by simp))).2
    have b := ih (fun z hz => small z (by simp [hz]))
    simp only [preprocessing,totalKeys,Nat.add_mul,Nat.mul_succ] at *
    omega

/-- One actual ordered column lookup, including comparisons with equal keys. -/
structure Lookup (e : Nat) where
  column : List Nat
  small : column.length ≤ 2^e
  sorted : column.Pairwise (· ≤ ·)
  test : Nat → Bool
  mono : ∀ {a b}, a ≤ b → test b = true → test a = true

def Lookup.calls (q : Lookup e) : Nat :=
  ((SkylineAudit.Ranks.Column.fromSorted (e+1) q.column).search q.test).2

theorem Lookup.bound (q : Lookup e) : q.calls ≤ e+1 :=
  (SkylineAudit.Ranks.Column.ranked_query _ _ q.small q.sorted q.test q.mono).2

/-- This trace contains primitive calls per pivot round. Head costs come
from lexCompare_cost; rank costs come from search_correct in Skyline.lean. -/
structure Round (B d e : Nat) where
  heads : List (List Nat × List Nat)
  lookups : List (Lookup e)
  headCount : heads.length ≤ B
  headDim : ∀ p ∈ heads, p.1.length ≤ d
  lookupCount : lookups.length ≤ 2*B*d

def Round.calls (r : Round B d e) : Nat :=
  (r.heads.map (fun p => (lexCompare p.1 p.2).2)).sum + (r.lookups.map Lookup.calls).sum

theorem round_cost (r : Round B d e) : r.calls ≤ B*d*(2*e+4) := by
  let f := fun (p : List Nat × List Nat) => (lexCompare p.1 p.2).2
  have a := total_bounded (r.heads.map f) (2*d) (by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact Nat.le_trans (lexCompare_cost p.1 p.2) (Nat.mul_le_mul_left 2 (r.headDim p hp)))
  rw [List.length_map] at a
  have aa := Nat.le_trans a (Nat.mul_le_mul_right _ r.headCount)
  have b := total_bounded (r.lookups.map Lookup.calls) (e+1) (by
    intro c hc
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hc
    exact q.bound)
  rw [List.length_map] at b
  have bb := Nat.le_trans b (Nat.mul_le_mul_right (e+1) r.lookupCount)
  calc r.calls ≤ B * (2*d) + (2*B*d)*(e+1) := Nat.add_le_add aa bb
       _ = _ := by grind

structure PassTrace (n d e : Nat) where
  columns : List ((Nat → Nat → Bool) × List Nat)
  small : ∀ z ∈ columns, z.2.length ≤ 2^e
  keys : totalKeys columns = n*d
  rounds : List (Round (batches n (budget n e)) d e)
  lengthBound : rounds.length ≤ budget n e

def PassTrace.calls (t : PassTrace n d e) :=
  preprocessing e t.columns + (t.rounds.map Round.calls).sum

theorem pass_trace_cost (t : PassTrace n d e) : t.calls ≤ phase n d e := by
  have a := preprocessing_cost e t.columns t.small
  rw [t.keys] at a
  have b := total_bounded (t.rounds.map Round.calls) ((batches n (budget n e))*d*(2*e+4)) (by
    intro c hc
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
    exact round_cost r)
  rw [List.length_map] at b
  have bb := Nat.le_trans b (Nat.mul_le_mul_right _ t.lengthBound)
  simp only [PassTrace.calls,phase]
  apply Nat.add_le_add a
  simpa only [Nat.mul_assoc] using bb

theorem algorithm_trace_bound (n d h t : Nat) (nh : h ≤ n) (ph : 0 < h)
    (stop : precededByExhaustion n h t) (traces : ∀ i, PassTrace n d (2^i)) :
    cumulative (fun i => (traces i).calls) t ≤ 56*(n*d)*(1+h.log2) :=
  charged_queries n d h t nh ph stop _ (fun i => pass_trace_cost (traces i))

#print axioms sort_ordered
#print axioms lexCompare_cost
#print axioms algorithm_trace_bound
end SkylineAudit.Cost

namespace SkylineAudit.Cost
open SkylineAudit.Ranks

/-- Here the output parameter is the actual cardinality of the maximal vectors
(the order of the listing is arbitrary). The stop condition refers directly to
execution of the mathematical pivot algorithm on the input rankings. -/
theorem frontier_bound (pts frontier : List (List Nat)) (d t : Nat)
    (distinct : frontier.Nodup)
    (spec : ∀ x, x ∈ frontier ↔ SkylineAudit.Maximal Dom (· ∈ pts) x)
    (nonempty : 0 < frontier.length)
    (previous : ∀ j, t = j+1 → exhausted (budget pts.length (2^j)) pts)
    (traces : ∀ i, PassTrace pts.length d (2^i)) :
    cumulative (fun i => (traces i).calls) t ≤
      56*(pts.length*d)*(1+frontier.length.log2) := by
  have within : frontier.length ≤ pts.length :=
    distinct.length_le_of_subset (fun x hx => ((spec x).mp hx).1)
  apply algorithm_trace_bound _ _ _ _ within nonempty _ traces
  cases t with
  | zero => trivial
  | succ j =>
    let b := budget pts.length (2^j)
    have h : (pivots (b+1) pts).length = b+1 := previous j rfl
    obtain ⟨ds, sound⟩ := pivots_maximal (b+1) pts
    have subset : pivots (b+1) pts ⊆ frontier := fun x hx => (spec x).mpr (sound x hx)
    have := ds.length_le_of_subset subset
    change b < frontier.length
    omega

#print axioms frontier_bound
end SkylineAudit.Cost
