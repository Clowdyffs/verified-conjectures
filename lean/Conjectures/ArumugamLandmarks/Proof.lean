import Conjectures.ArumugamLandmarks.Cubic
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace Landmark
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Distinct unordered pairs, allowing repeated endpoints, have distinct sums. -/
def Sidon (Q : Finset G) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, ∀ d ∈ Q,
  a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

/-- At most two positions of a Sidon set have a reflection mate. -/
theorem reflected_card (Q : Finset G) (h : Sidon Q) (s : G) :
    (Q.filter fun a => s-a ∈ Q).card ≤ 2 := by
  by_cases e : (Q.filter fun a => s-a ∈ Q).Nonempty
  · obtain ⟨b,hb⟩ := e
    obtain ⟨bQ,brQ⟩ := mem_filter.mp hb
    apply le_trans _ (card_le_two (a:=b) (b:=s-b))
    apply card_le_card
    intro a ha
    obtain ⟨aQ,arQ⟩ := mem_filter.mp ha
    have hp := h a aQ (s-a) arQ b bQ (s-b) brQ (by abel)
    rcases hp with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  · simp [not_nonempty_iff_eq_empty.mp e]

/-- At most one position of a Sidon set has a mate under a nonzero translation. -/
theorem translated_card (Q : Finset G) (h : Sidon Q) (s : G) (hs : s ≠ 0) :
    (Q.filter fun a => a+s ∈ Q).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨aQ,atQ⟩ := mem_filter.mp ha
  obtain ⟨bQ,btQ⟩ := mem_filter.mp hb
  rcases h _ atQ b bQ _ btQ a aQ (by abel) with ⟨e,_⟩ | ⟨e,_⟩
  · exact add_right_cancel e
  · exact False.elim (hs (add_eq_left.mp e))

/-- On a cycle, equal distances imply equality of signed displacements up to sign. -/
def cycleDistance (n : Nat) (x a : ZMod n) :=
  min (x-a).val (a-x).val

theorem displacements {n : Nat} [NeZero n] {x a y b : ZMod n}
    (e : cycleDistance n x a = cycleDistance n y b) :
    (b = a + (y-x)) ∨ (b = x+y-a) := by
  unfold cycleDistance at e
  rcases le_total (x-a).val (a-x).val with hx | hx <;>
    rcases le_total (y-b).val (b-y).val with hy | hy <;>
    simp only [min_eq_left hx, min_eq_right hx, min_eq_left hy, min_eq_right hy] at e
  all_goals
    have h := ZMod.val_injective n e
    first | left; linear_combination h | right; linear_combination h |
      left; linear_combination -h | right; linear_combination -h

theorem center_recovery {n : Nat} [NeZero n] (Q : Finset (ZMod n))
    (h : Sidon Q) (size : 4 ≤ Q.card) {x y : ZMod n}
    (e : Q.image (cycleDistance n x) = Q.image (cycleDistance n y)) : x = y := by
  by_contra neq
  let T := Q.filter fun a => a + (y-x) ∈ Q
  let R := Q.filter fun a => x+y-a ∈ Q
  have cover : Q ⊆ T ∪ R := by
    intro a aQ
    have hmem : cycleDistance n x a ∈ Q.image (cycleDistance n y) :=
      e ▸ mem_image_of_mem _ aQ
    obtain ⟨b,bQ,hb⟩ := mem_image.mp hmem
    rcases displacements hb.symm with ht | hr
    · exact mem_union_left _ (mem_filter.mpr ⟨aQ, ht ▸ bQ⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨aQ, hr ▸ bQ⟩)
  have h1 := translated_card Q h (y-x) (sub_ne_zero.mpr (Ne.symm neq))
  have h2 := reflected_card Q h (x+y)
  have h3 := (card_le_card cover).trans (card_union_le T R)
  change T.card ≤ 1 at h1
  change R.card ≤ 2 at h2
  omega

/-- Two disjoint marked columns cannot have equal distance profiles at a fixed center
if each column contains at least two positions. -/
theorem column_recovery {n : Nat} [NeZero n] (Q A B : Finset (ZMod n))
    (h : Sidon Q) (aQ : A ⊆ Q) (bQ : B ⊆ Q) (disj : Disjoint A B)
    (size : 2 ≤ A.card) (x : ZMod n) :
    A.image (cycleDistance n x) ≠ B.image (cycleDistance n x) := by
  intro e
  obtain ⟨u, uA, v, vA, uv⟩ := one_lt_card.mp size
  have reflect (a) (ha : a ∈ A) : x+x-a ∈ B := by
    have hm : cycleDistance n x a ∈ B.image (cycleDistance n x) := e ▸ mem_image_of_mem _ ha
    obtain ⟨b,hb,eq⟩ := mem_image.mp hm
    rcases displacements eq.symm with r | r
    · simp only [sub_self, add_zero] at r
      exact False.elim (Finset.disjoint_left.mp disj ha (r ▸ hb))
    · exact r ▸ hb
  have hu := reflect u uA
  have hv := reflect v vA
  rcases h u (aQ uA) _ (bQ hu) v (aQ vA) _ (bQ hv) (by abel) with ⟨ne,_⟩|⟨eq,_⟩
  · exact uv ne
  · exact Finset.disjoint_left.mp disj uA (eq.symm ▸ hv)


def scale (t : Nat) := 4*t^2 + 2
def position (t i : Nat) := 2*(scale t*i+i^2)
def period (t : Nat) := 4*(position t t + 1)
instance (t : Nat) : NeZero (period t) := ⟨by unfold period; omega⟩

private theorem square_bound {t i : Nat} (hi : i ≤ t) : i^2 ≤ t^2 := Nat.pow_le_pow_left hi _
theorem pos_bound {t i : Nat} (hi : i ≤ t) : position t i ≤ position t t := by
  have := Nat.mul_le_mul_left (scale t) hi
  have := square_bound hi
  unfold position; omega

theorem natural_sidon {t i j k l : Nat} (hi : i ≤ t) (hj : j ≤ t)
    (hk : k ≤ t) (hl : l ≤ t)
    (eq : position t i + position t j = position t k + position t l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have he : scale t*(i+j) + (i^2+j^2) = scale t*(k+l) + (k^2+l^2) := by
    unfold position at eq
    nlinarith only [eq]
  have e₁ : i^2 + j^2 < scale t := by
    unfold scale; have := square_bound hi; have := square_bound hj; omega
  have e₂ : k^2 + l^2 < scale t := by
    unfold scale; have := square_bound hk; have := square_bound hl; omega
  have ht : 0 < scale t := by unfold scale; omega
  have sum : i+j=k+l := by
    have := congrArg (fun x => x / scale t) he
    simpa [Nat.mul_add_div ht, Nat.div_eq_of_lt e₁, Nat.div_eq_of_lt e₂, Nat.add_zero]
      using this
  have sq : i^2+j^2=k^2+l^2 := by rw [sum] at he; omega
  have isum : (i:Int)+j=k+l := by exact_mod_cast sum
  have isq : (i:Int)^2+j^2=k^2+l^2 := by exact_mod_cast sq
  have prod : ((i:Int)-k)*((i:Int)-l)=0 := by
    nlinarith only [isq, congrArg (fun z : Int => z * (i+j-k-l)) isum,
      congrArg (fun z : Int => z * (i-j+k+l)) isum]
  rcases mul_eq_zero.mp prod with h | h
  · left; omega
  · right; omega

def site (t i : Nat) : ZMod (period t) := position t i

theorem site_sidon {t i j k l : Nat} (hi : i ≤ t) (hj : j ≤ t)
    (hk : k ≤ t) (hl : l ≤ t)
    (eq : site t i + site t j = site t k + site t l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have bound {u v} (hu : u ≤ t) (hv : v ≤ t) : position t u + position t v < period t := by
    have := pos_bound hu; have := pos_bound hv; unfold period; omega
  apply natural_sidon hi hj hk hl
  unfold site at eq
  rw [←Nat.cast_add, ←Nat.cast_add] at eq
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (bound hi hj),
    Nat.mod_eq_of_lt (bound hk hl)] using congrArg ZMod.val eq

/-- Excluding the at most two reflected positions makes the distance map injective. -/
theorem many_distances {n : Nat} [NeZero n] (Q S : Finset (ZMod n))
    (sid : Sidon Q) (sQ : S ⊆ Q) (x : ZMod n) :
    S.card ≤ (S.image (cycleDistance n x)).card + 2 := by
  let R := Q.filter fun a => x+x-a ∈ Q
  have im : (S \ R).card ≤ (S.image (cycleDistance n x)).card := by
    apply card_le_card_of_injOn (cycleDistance n x)
    · intro a ha; exact mem_image_of_mem _ (mem_sdiff.mp ha).1
    · intro a ha b hb he
      obtain ⟨aS,an⟩ := mem_sdiff.mp ha
      rcases displacements he with e | e
      · simpa using e.symm
      · exact False.elim (an (mem_filter.mpr ⟨sQ aS,e ▸ sQ (mem_sdiff.mp hb).1⟩))
  have hR := reflected_card Q sid (x+x)
  have hI := card_le_card (inter_subset_right (s₁:=S) (s₂:=R))
  have := card_sdiff_add_card_inter S R
  change R.card ≤ 2 at hR
  omega

/-- With all site coordinates even, ordinary distance parity recovers the parity of the center. -/
theorem cycle_parity {n : Nat} [NeZero n] (hn : n%2=0) {x a : ZMod n}
    (ha : a.val%2=0) : cycleDistance n x a % 2 = x.val % 2 := by
  have negpar (u : ZMod n) : (-u).val%2 = u.val%2 := by
    rw [ZMod.neg_val]
    split_ifs with hz
    · simp [hz]
    · have := u.val_lt; omega
  have sympar : (a-x).val%2 = (x-a).val%2 := by simpa using negpar (x-a)
  have pospar : (x-a).val%2 = x.val%2 := by
    rcases le_total a.val x.val with h | h
    · rw [ZMod.val_sub h]; omega
    · rw [← sympar, ZMod.val_sub h]; omega
  unfold cycleDistance
  rcases le_total (x-a).val (a-x).val with h|h
  · simpa [min_eq_left h] using pospar
  · simpa [min_eq_right h] using sympar.trans pospar

def observation {n : Nat} (x : ZMod n) (A B : Finset (ZMod n)) : Finset Nat :=
  A.image (cycleDistance n x) ∪ (B.image (cycleDistance n x)).image Nat.succ

private theorem separate {n : Nat} [NeZero n] (hn : n%2=0)
    (x : ZMod n) (A B : Finset (ZMod n)) (ev : ∀ q ∈ A ∪ B, q.val%2=0) :
    (observation x A B).filter (fun r => r%2=x.val%2) = A.image (cycleDistance n x) ∧
    (observation x A B).filter (fun r => r%2≠x.val%2) =
       (B.image (cycleDistance n x)).image Nat.succ := by
  have hA (r) (hr : r ∈ A.image (cycleDistance n x)) : r%2=x.val%2 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    exact cycle_parity hn (ev a (mem_union_left _ ha))
  have hB (r) (hr : r ∈ (B.image (cycleDistance n x)).image Nat.succ) : r%2≠x.val%2 := by
    obtain ⟨r',hr',rfl⟩ := mem_image.mp hr
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hr'
    have h := cycle_parity (x:=x) hn (ev b (mem_union_right _ hb))
    omega
  unfold observation
  constructor <;> ext r <;> simp only [mem_filter,mem_union] <;> grind

theorem product_recovery {n : Nat} [NeZero n] (hn : n%2=0)
    (Q A B : Finset (ZMod n)) (sid : Sidon Q) (ev : ∀ q ∈ Q, q.val%2=0)
    (ha : A ⊆ Q) (hb : B ⊆ Q) (ca : A.card = 3) (cb : B.card = 3)
    (big : Q.card ≥ 9) (part : A=B ∨ Disjoint A B) (x y : ZMod n)
    (obs : observation x A (Q \ A) = observation y B (Q \ B)) : x=y ∧ A=B := by
  have uA : A ∪ (Q \ A) = Q := by ext a; simp only [mem_union,mem_sdiff]; by_cases t : a ∈ A <;> simp_all; exact ha t
  have uB : B ∪ (Q \ B) = Q := by ext a; simp only [mem_union,mem_sdiff]; by_cases t : a ∈ B <;> simp_all; exact hb t
  obtain ⟨ax,ay⟩ := separate hn x A (Q\A) (by rw [uA]; exact ev)
  obtain ⟨bx,by'⟩ := separate hn y B (Q\B) (by rw [uB]; exact ev)
  have par : x.val%2 = y.val%2 := by
    by_contra ne
    have swap : ((Q\A).image (cycleDistance n x)).image Nat.succ = B.image (cycleDistance n y) := by
      rw [← ay, ← bx, obs]
      ext r; simp only [mem_filter]; constructor <;> intro ⟨hr, p⟩ <;> exact ⟨hr, by omega⟩
    have sz : ((Q\A).image (cycleDistance n x)).card ≤ B.card := by
      rw [←card_image_of_injective _ Nat.succ_injective, swap]
      exact card_image_le
    have count := many_distances Q (Q\A) sid sdiff_subset x
    have := card_sdiff_of_subset ha
    omega
  have one : A.image (cycleDistance n x) = B.image (cycleDistance n y) := by
    rw [←ax, ←bx, obs, par]
  have two : (Q\A).image (cycleDistance n x) = (Q\B).image (cycleDistance n y) := by
    apply image_injective Nat.succ_injective
    rw [←ay, ←by', obs, par]
  have center := center_recovery Q sid (by omega) (x:=x) (y:=y) (by
    conv_lhs => rw [←uA, image_union]
    conv_rhs => rw [←uB, image_union]
    rw [one,two])
  subst y
  refine ⟨rfl, part.resolve_right ?_⟩
  intro disj
  exact column_recovery Q A B sid ha hb disj (by omega) x one

def sites (m : Nat) := (range (3*m)).image (site (3*m))
def triple (m : Nat) (i : Fin m) := (range 3).image (fun u => site (3*m) (3*i.val+u))
private theorem site_inj {t i j : Nat} (hi : i≤t) (hj : j≤t) (e : site t i = site t j) :
    i = j := by
  rcases site_sidon hi hi hj hj (by rw [e]) with h|h <;> exact h.1

private theorem triple_sub (m : Nat) (i : Fin m) : triple m i ⊆ sites m := by
  intro p hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  have := mem_range.mp hu
  apply mem_image_of_mem
  apply mem_range.mpr
  omega

private theorem triple_card (m : Nat) (i : Fin m) : (triple m i).card = 3 := by
  unfold triple
  rw [card_image_of_injOn, card_range]
  intro u hu v hv e
  have := mem_range.mp hu; have := mem_range.mp hv
  have := site_inj (t:=3*m) (i:=3*i.val+u) (j:=3*i.val+v) (by omega) (by omega) e
  omega

private theorem triple_disjoint {m : Nat} (i j : Fin m) (diff : i ≠ j) :
    Disjoint (triple m i) (triple m j) := by
  apply disjoint_left.mpr
  intro p hp hp'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,e⟩ := mem_image.mp hp'
  have := mem_range.mp hu; have := mem_range.mp hv
  have := site_inj (t:=3*m) (i:=3*j.val+v) (j:=3*i.val+u) (by omega) (by omega) e
  exact diff (Fin.ext (by omega))

def signature (m : Nat) (v : ZMod (period (3*m)) × Fin m) :=
  observation v.1 (triple m v.2) (sites m \ triple m v.2)

theorem universal_signature (m : Nat) (hm : 3 ≤ m) : Function.Injective (signature m) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  have sid : Sidon (sites m) := by
    intro a ha b hb c hc d hd h
    obtain ⟨i₁,h₁,rfl⟩ := mem_image.mp ha; obtain ⟨i₂,h₂,rfl⟩ := mem_image.mp hb
    obtain ⟨i₃,h₃,rfl⟩ := mem_image.mp hc; obtain ⟨i₄,h₄,rfl⟩ := mem_image.mp hd
    rcases site_sidon (mem_range.mp h₁).le (mem_range.mp h₂).le
        (mem_range.mp h₃).le (mem_range.mp h₄).le h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have ev : ∀ q ∈ sites m, q.val%2=0 := by
    intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    have := pos_bound (mem_range.mp hu).le
    simp only [site, ZMod.val_natCast, Nat.mod_eq_of_lt (show position (3*m) u < period (3*m) by
      unfold period; omega)]
    unfold position; omega
  have big : (sites m).card ≥ 9 := by
    unfold sites
    rw [card_image_of_injOn,card_range]
    · omega
    · intro u hu v hv e
      exact site_inj (mem_range.mp hu).le (mem_range.mp hv).le e
  have part : triple m i=triple m j ∨ Disjoint (triple m i) (triple m j) := by
    by_cases eq : i = j
    · exact Or.inl (eq ▸ rfl)
    · exact Or.inr (triple_disjoint i j eq)
  obtain ⟨hxy,hij⟩ := product_recovery (n:=period (3*m)) (by unfold period; omega)
    (sites m) _ _ sid ev (triple_sub m i) (triple_sub m j) (triple_card m i) (triple_card m j)
    big part x y e
  congr 1
  by_contra diff
  have d := triple_disjoint i j diff
  rw [←hij, disjoint_self] at d
  have := triple_card m i
  simp [d] at this

def rawDistance (n a b : Nat) : Nat :=
  min ((a-b)+(b-a)) (n-((a-b)+(b-a)))

theorem cycle_eq_raw {n : Nat} [NeZero n] (x y : ZMod n) :
    cycleDistance n x y = rawDistance n x.val y.val := by
  by_cases eq : x=y
  · subst y; simp [cycleDistance,rawDistance]
  have ne : x-y ≠ 0 := sub_ne_zero.mpr eq
  have en : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm eq)
  have negx : (y-x).val = n-(x-y).val := by rw [←neg_sub x y,ZMod.neg_val,ite_eq_right ne]
  have negy : (x-y).val = n-(y-x).val := by rw [←neg_sub y x,ZMod.neg_val,ite_eq_right en]
  rcases le_total x.val y.val with xy|yx
  · rw [ZMod.val_sub xy] at negy
    simp only [cycleDistance, rawDistance, negy, ZMod.val_sub xy]
    omega
  · rw [ZMod.val_sub yx] at negx
    simp only [cycleDistance, rawDistance, negx, ZMod.val_sub yx]
    omega

def forward (n a : Nat) := if a+1 < n then a+1 else 0
def backward (n a : Nat) := if a=0 then n-1 else a-1

theorem cycle_local {n a z : Nat} (ha : a<n) (hz : z<n) (hn : 3≤n) :
    rawDistance n a z ≤ rawDistance n (forward n a) z + 1 ∧
    rawDistance n a z ≤ rawDistance n (backward n a) z + 1 ∧
    (a ≠ z →
      rawDistance n a z = rawDistance n (forward n a) z + 1 ∨
      rawDistance n a z = rawDistance n (backward n a) z + 1) := by
  unfold rawDistance forward backward
  split_ifs <;> omega

def plus {n : Nat} [NeZero n] (x : ZMod n) : ZMod n := forward n x.val
def minus {n : Nat} [NeZero n] (x : ZMod n) : ZMod n := backward n x.val
theorem val_plus {n : Nat} [NeZero n] (x : ZMod n) : (plus x).val = forward n x.val := by
  rw [plus,ZMod.val_natCast,Nat.mod_eq_of_lt]
  unfold forward; split <;> have := NeZero.pos n <;> omega
theorem val_minus {n : Nat} [NeZero n] (x : ZMod n) : (minus x).val = backward n x.val := by
  rw [minus,ZMod.val_natCast,Nat.mod_eq_of_lt]
  unfold backward; split <;> have := x.val_lt <;> have := NeZero.pos n <;> omega

theorem cycle_step {n : Nat} [NeZero n] (hn : 3≤n) (x z : ZMod n) :
    cycleDistance n x z ≤ cycleDistance n (plus x) z + 1 ∧
    cycleDistance n x z ≤ cycleDistance n (minus x) z + 1 ∧
    (x ≠ z →
      cycleDistance n x z = cycleDistance n (plus x) z + 1 ∨
      cycleDistance n x z = cycleDistance n (minus x) z + 1) := by
  simp only [cycle_eq_raw,val_plus,val_minus]
  have h := cycle_local x.val_lt z.val_lt hn
  exact ⟨h.1,h.2.1,fun ne => h.2.2 (fun e => ne (ZMod.val_injective n e))⟩

private theorem cycle_zero {n : Nat} [NeZero n] (x y : ZMod n) :
    cycleDistance n x y = 0 ↔ x=y := by
  rw [cycle_eq_raw]; unfold rawDistance
  have := x.val_lt; have := y.val_lt
  rw [← (ZMod.val_injective n).eq_iff]; omega

private theorem unit_step {n : Nat} [NeZero n] (hn : 3≤n) (x y : ZMod n) :
    cycleDistance n x y = 1 ↔ y=plus x ∨ y=minus x := by
  simp only [cycle_eq_raw, ←(ZMod.val_injective n).eq_iff, val_plus, val_minus]
  unfold rawDistance forward backward
  have := x.val_lt; have := y.val_lt
  split_ifs <;> omega

def pd {n m : Nat} (p q : ZMod n × Fin m) : Nat :=
  cycleDistance n p.1 q.1 + (if p.2=q.2 then 0 else 1)

def edges {n m : Nat} (p q : ZMod n × Fin m) : Prop :=
  (p.2=q.2 ∧ cycleDistance n p.1 q.1=1) ∨ (p.1=q.1 ∧ p.2 ≠ q.2)

private theorem pd_shortest {n m : Nat} [NeZero n] (hn : 3≤n) (p q : ZMod n × Fin m) :
    Walk edges p q (pd p q) ∧ ∀ l, Walk edges p q l → pd p q ≤ l := by
  apply shortest
  · rintro ⟨x,i⟩ ⟨y,j⟩
    by_cases e : i=j <;> simp [pd,e,cycle_zero,Prod.ext_iff]
  · rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩ (⟨rfl,h⟩|⟨rfl,h⟩)
    · rcases (unit_step hn x y).mp h with rfl|rfl
      · have := (cycle_step hn x z).1; simp [pd]; omega
      · have := (cycle_step hn x z).2.1; simp [pd]; omega
    · simp only [pd]; split_ifs <;> omega
  · rintro ⟨x,i⟩ ⟨z,k⟩ ne
    by_cases e : x=z
    · subst z
      have h : i≠k := by contrapose! ne; simp [ne]
      exact ⟨(x,k),Or.inr ⟨rfl,h⟩,by simp [pd,h,cycleDistance]⟩
    · rcases (cycle_step hn x z).2.2 e with hp|hm
      · exact ⟨(plus x,i),Or.inl ⟨rfl,(unit_step hn _ _).mpr (.inl rfl)⟩,by simp [pd,hp]; omega⟩
      · exact ⟨(minus x,i),Or.inl ⟨rfl,(unit_step hn _ _).mpr (.inr rfl)⟩,by simp [pd,hm]; omega⟩

private theorem plus_ne_minus {n : Nat} [NeZero n] (hn : 3≤n) (x : ZMod n) :
    plus x ≠ minus x := by
  rw [←(ZMod.val_injective n).ne_iff,val_plus,val_minus]
  unfold forward backward; have := x.val_lt; split_ifs <;> omega

def neighbors {n m : Nat} [NeZero n] (p : ZMod n × Fin m) : Finset (ZMod n × Fin m) :=
  {(plus p.1,p.2),(minus p.1,p.2)} ∪ ((univ.erase p.2).image fun j => (p.1,j))

private theorem mem_neighbors {n m : Nat} [NeZero n] (hn : 3≤n) (p q : ZMod n × Fin m) :
    q ∈ neighbors p ↔ edges p q := by
  rcases p with ⟨x,i⟩; rcases q with ⟨y,j⟩
  simp [neighbors,edges,unit_step hn,Prod.ext_iff,mem_image]; grind

private theorem regular {n m : Nat} [NeZero n] (hn : 3≤n) (p : ZMod n × Fin m) :
    (neighbors p).card = m+1 := by
  obtain ⟨x,i⟩ := p
  have sep (y : ZMod n) (e : y=plus x ∨ y=minus x) : y≠x := by
    intro eq; subst y
    have h := (unit_step hn x x).mpr e
    simp [cycleDistance] at h
  unfold neighbors
  rw [card_union_of_disjoint, card_pair, card_image_of_injective, card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  · have := i.isLt; omega
  · intro i j h; exact congrArg Prod.snd h
  · exact fun h => plus_ne_minus hn x (congrArg Prod.fst h)
  · apply disjoint_left.mpr
    rintro ⟨y,j⟩ h₁ h₂
    simp only [mem_insert,mem_singleton,Prod.mk.injEq,mem_image] at h₁ h₂
    grind
private theorem exists_triple {m : Nat} {a : ZMod (period (3*m))} (ha : a ∈ sites m) :
    ∃ j : Fin m, a ∈ triple m j := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  have hu' := mem_range.mp hu
  refine ⟨⟨u/3, by omega⟩, mem_image.mpr ⟨u%3, mem_range.mpr (by omega), ?_⟩⟩
  congr 1; simp; omega

def productGraph (n m : Nat) [NeZero n] : SimpleGraph (ZMod n × Fin m) where
  Adj := edges
  symm := by
    constructor
    rintro ⟨x,i⟩ ⟨y,j⟩ (⟨rfl,h⟩ | ⟨rfl,h⟩)
    · left; exact ⟨rfl, by simpa [cycleDistance,min_comm] using h⟩
    · exact Or.inr ⟨rfl,Ne.symm h⟩
  loopless := ⟨by rintro ⟨x,i⟩; simp [edges,cycleDistance]⟩

private theorem distance_unique {V} {A : V → V → Prop} {x y : V} {d r : Nat}
    (h : Walk A x y d ∧ ∀ l, Walk A x y l → d ≤ l)
    (h' : Walk A x y r ∧ ∀ l, Walk A x y l → r ≤ l) : d=r :=
  Nat.le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

def productMarks (m : Nat) : Finset (ZMod (period (3*m)) × Fin m) :=
  univ.filter (fun p => p.1 ∈ triple m p.2)

private theorem marks_eq {m : Nat} (p : ZMod (period (3*m)) × Fin m) (r : Nat) :
    r ∈ seen (productGraph (period (3*m)) m) (productMarks m) p ↔ r ∈ signature m p := by
  have hn : 3 ≤ period (3*m) := by unfold period; omega
  constructor
  · rintro ⟨⟨a,j⟩, hm, hr⟩
    have ha : a ∈ triple m j := (mem_filter.mp hm).2
    have hd := distance_unique (pd_shortest hn p (a,j)) hr
    rw [←hd]
    by_cases eq : p.2=j
    · exact mem_union_left _ (by simpa [pd,eq] using mem_image_of_mem (cycleDistance _ p.1) ha)
    · have diff := triple_disjoint j p.2 (Ne.symm eq)
      have ax := mem_sdiff.mpr ⟨triple_sub m j ha,disjoint_left.mp diff ha⟩
      exact mem_union_right _ (by simpa [pd,eq] using (mem_image_of_mem Nat.succ
        (mem_image_of_mem (cycleDistance _ p.1) ax)))
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      refine ⟨(a,p.2), mem_filter.mpr ⟨mem_univ _,ha⟩,?_⟩
      simpa [pd,IsDistance,productGraph] using pd_shortest hn p (a,p.2)
    · obtain ⟨u,hu,hr⟩ := mem_image.mp h
      subst r
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      obtain ⟨hQ,hA⟩ := mem_sdiff.mp ha
      obtain ⟨j,hj⟩ := exists_triple hQ
      have diff : p.2 ≠ j := fun eq => hA (eq ▸ hj)
      refine ⟨(a,j),mem_filter.mpr ⟨mem_univ _,hj⟩,?_⟩
      simpa [pd,diff,IsDistance,productGraph] using pd_shortest hn p (a,j)

def cubicGraph : SimpleGraph Vertex where
  Adj := adjacent
  symm := ⟨fun x y => (cubic_simple.1 x y).mp⟩
  loopless := ⟨cubic_simple.2.1⟩

private theorem cubic_seen (x : Vertex) (r : Nat) :
    r ∈ seen cubicGraph marks.toFinset x ↔ r ∈ marks.map (distance x) := by
  constructor
  · rintro ⟨z,hz,hr⟩
    exact List.mem_map.mpr ⟨z,List.mem_toFinset.mp hz,distance_unique (distance_is_shortest x z) hr⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact ⟨z,List.mem_toFinset.mpr hz,distance_is_shortest x z⟩

theorem problem_two : ProblemTwo := by
  intro k hk
  by_cases c : k=3
  · subst k
    refine ⟨Vertex,inferInstance,cubicGraph,marks.toFinset,⟨(0,1),by decide⟩,?_,?_,?_⟩
    · exact fun x y => ⟨_,(distance_is_shortest x y).1⟩
    · intro x
      let B := vertices.filter (fun y => decide (adjacent x y))
      refine ⟨B.toFinset,?_,?_⟩
      · rw [List.toFinset_card_of_nodup ((cubic_simple.2.2.1).filter _)]
        exact cubic_simple.2.2.2.2 x
      · intro y; simp [B,cubicGraph,cubic_simple.2.2.2.1 y]
    · intro x y eq
      exact identifies x y (fun r => (cubic_seen x r).symm.trans ((Set.ext_iff.mp eq r).trans (cubic_seen y r)))
  · let m := k-1
    have hm : 3≤m := by unfold m; omega
    have hn : 3≤period (3*m) := by unfold period; omega
    refine ⟨_,inferInstance, productGraph (period (3*m)) m, productMarks m,?_,?_,?_,?_⟩
    · let i : Fin m := ⟨0,by omega⟩
      obtain ⟨q,hq⟩ := one_le_card.mp (show 1≤(triple m i).card by rw [triple_card]; decide)
      exact ⟨(q,i),mem_filter.mpr ⟨mem_univ _,hq⟩⟩
    · exact fun p q => ⟨_,(pd_shortest hn p q).1⟩
    · intro p; exact ⟨neighbors p,(regular hn p).trans (by unfold m; omega),mem_neighbors hn p⟩
    · intro p q eq
      apply universal_signature m hm
      ext r
      exact (marks_eq p r).symm.trans ((Set.ext_iff.mp eq r).trans (marks_eq q r))

#print axioms problem_two
end Landmark
