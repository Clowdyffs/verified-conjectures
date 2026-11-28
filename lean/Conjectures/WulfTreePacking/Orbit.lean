import Conjectures.WulfTreePacking.Push

namespace Wulf
open Relation
/-- In a finite state space some state has a forward orbit on which every
reachable move is reversible by a sequence of allowed moves. -/
private theorem terminal_orbit {P : Type*} [Fintype P] [Nonempty P] (step : P → P → Prop) :
    ∃ p : P, ∀ q, ReflTransGen step p q → ReflTransGen step q p := by
  classical
  let orbit (p : P) := {q | ReflTransGen step p q}
  obtain ⟨p, _, least⟩ := Finset.exists_min_image (Finset.univ : Finset P)
    (fun p => (orbit p).ncard) (by exact Finset.univ_nonempty)
  refine ⟨p, fun q hq => ?_⟩
  have sub : orbit q ⊆ orbit p := fun _ h => hq.trans h
  have eq := Set.eq_of_subset_of_ncard_le sub (least q (Finset.mem_univ _))
  exact (eq ▸ (show p ∈ orbit p from .refl) : p ∈ orbit q)

private def age (T s x : ℕ) := if s ≤ x then x-s else T+x-s
private theorem on_iff_age {T s w x : ℕ} (hs : s<T) (hx : x<T) (hw : w≤T) :
    OnCircle T s w x ↔ age T s x < w := by
  unfold OnCircle age; split <;> omega

private theorem covers_later_start {T s u w x : ℕ} (hs : s<T) (hu : u<T) (hx : x<T)
    (hw : w ≤ T) (ha : OnCircle T s w x) (h : age T u x ≤ age T s x) :
    OnCircle T s w u := by
  unfold OnCircle age at *; split_ifs at h <;> omega

section
variable {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E) {T : ℕ}
abbrev Phase (E : Type*) (T : ℕ) := E → Fin T
private def adv (x : Fin T) : Fin T := ⟨after T x 1, end_in_period x.isLt (by have := x.isLt; omega)⟩
private def shift (p : Phase E T) (e : E) := Function.update p e (adv (p e))
private abbrev atSlot (w : E → ℕ) (p : Phase E T) (x : Fin T) :=
  active M T w (fun e => (p e).val) x
private def movable (w : E → ℕ) (p : Phase E T) (e : E) : Prop :=
  e ∈ M.E ∧ 0 < w e ∧ e ∈ M.closure (atSlot M w p (p e) \ {e})
private def step (w : E → ℕ) (p q : Phase E T) := ∃ e, movable M w p e ∧ q = shift p e

private theorem active_mono_step {w : E → ℕ} {p q : Phase E T} (h : step M w p q) (x : Fin T) :
    M.closure (atSlot M w p x) ⊆ M.closure (atSlot M w q x) := by
  obtain ⟨e, he, rfl⟩ := h
  have h := push_preserves_closure M w (fun a => (p a).val) T e (p e).isLt he.2.2 x x.isLt
  have eq : (fun a => ((shift p e) a).val) =
      Function.update (fun a => (p a).val) e (after T (p e) 1) := by
    funext a
    by_cases eq : a = e
    · subst a; simp [shift, adv]
    · simp [shift, eq]
  simpa only [atSlot, eq] using h

/-- A fixed element which is essential at its start remains essential when
another redundant element is pushed. In particular the closure with the
fixed element removed is monotone along every transition in this orbit. -/
private theorem deleted_mono {w : E → ℕ} {p : Phase E T} {e b : E}
    (hm : movable M w p e) (hne : b ≠ e)
    (essential : b ∉ M.closure (atSlot M w p (p b) \ {b})) :
    M.closure (atSlot M w p (p b) \ {b}) ⊆
      M.closure (atSlot M w (shift p e) (p b) \ {b}) := by
  let A := atSlot M w p (p b)
  let D := atSlot M w (shift p e) (p b) \ {b}
  have keep {a} (h : a ∈ A) (h1 : a ≠ e) (h2 : a ≠ b) : a ∈ D :=
    ⟨⟨h.1, by simpa [shift, Function.update_of_ne h1] using h.2⟩, h2⟩
  apply M.closure_subset_closure_of_subset_closure
  intro a ha
  by_cases eq : a = e
  · subst a
    by_cases start : p b = p e
    · have he : e ∈ M.closure (A \ {e}) := by simpa [A, start] using hm.2.2
      let X := (A \ {e}) \ {b}
      have hsmall : X ⊆ D := fun _ h => keep h.1.1 h.1.2 h.2
      apply M.closure_subset_closure hsmall
      by_contra bad
      have big : A \ {e} ⊆ insert b X := by
        intro y hy; by_cases h : y = b
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩
      have hb := Matroid.mem_closure_insert bad (M.closure_subset_closure big he)
      exact essential (M.closure_subset_closure (show insert e X ⊆ A \ {b} by
        rintro y (rfl | h)
        · exact ha
        · exact ⟨h.1.1, h.2⟩) hb)
    · have hon := keep_when_pushed (p e).isLt (p b).isLt (fun eq => start (Fin.ext eq)) ha.1.2
      exact M.mem_closure_of_mem' ⟨⟨ha.1.1, by simpa [shift, adv] using hon⟩, ha.2⟩ ha.1.1
  · exact M.mem_closure_of_mem' (keep ha.1 eq ha.2) ha.1.1

private theorem monotone_orbit {P A : Type*} [Preorder A] {r : P → P → Prop}
    (p : P) (f : P → A)
    (inc : ∀ q, ReflTransGen r p q → ∀ s, r q s → f q ≤ f s)
    {q} (path : ReflTransGen r p q) : f p ≤ f q := by
  induction path with
  | refl => rfl
  | tail h hs ih => exact ih.trans (inc _ h _ hs)

private theorem constant_orbit {P A : Type*} [PartialOrder A] {r : P → P → Prop}
    (p : P) (terminal : ∀ q, ReflTransGen r p q → ReflTransGen r q p) (f : P → A)
    (inc : ∀ q, ReflTransGen r p q → ∀ s, r q s → f q ≤ f s)
    {q} (path : ReflTransGen r p q) : f p = f q :=
  le_antisymm (monotone_orbit p f inc path)
    (monotone_orbit q f (fun s hs => inc s (path.trans hs)) (terminal q path))

private def mobile (w : E → ℕ) (p : Phase E T) (e : E) :=
  ∃ q, ReflTransGen (step M w) p q ∧ movable M w q e

private theorem fixed_phase {p q : Phase E T} {w : E → ℕ} {b : E}
    (fixed : ¬ mobile M w p b) (path : ReflTransGen (step M w) p q) : q b = p b := by
  induction path with
  | refl => rfl
  | tail h hs ih =>
    obtain ⟨e, hm, rfl⟩ := hs
    have ne : b ≠ e := fun eq => fixed ⟨_, h, eq ▸ hm⟩
    simpa [shift, ne] using ih

/-- In a closed communicating class a movable coordinate passes every phase.
If the transition leaving v is missing, distance from the successor of v
never decreases and strictly increases on every move of that coordinate. -/
private theorem visits {p : Phase E T} {w : E → ℕ}
    (terminal : ∀ q, ReflTransGen (step M w) p q → ReflTransGen (step M w) q p)
    {e} (h : mobile M w p e) (v : Fin T) :
    ∃ q, ReflTransGen (step M w) p q ∧ q e = v := by
  classical
  by_contra no
  let potential (q : Phase E T) := age T (adv v) (q e)
  have grows (s : Fin T) (hsv : s ≠ v) : age T (adv v) s < age T (adv v) (adv s) := by
    have ne : s.val ≠ v.val := fun eq => hsv (Fin.ext eq)
    have := s.isLt; have := v.isLt
    simp only [age, adv, after]; split_ifs <;> omega
  have inc : ∀ q, ReflTransGen (step M w) p q → ∀ z, step M w q z →
      potential q ≤ potential z := by
    rintro q hq _ ⟨a, _, rfl⟩
    by_cases eq : e = a
    · subst a; simpa [potential, shift] using (grows (q e) (fun eq => no ⟨q, hq, eq⟩)).le
    · simp [potential, shift, eq]
  obtain ⟨q, hq, hm⟩ := h
  have h1 := constant_orbit p terminal potential inc hq
  have h2 := constant_orbit p terminal potential inc (hq.tail (show step M w q (shift q e) from ⟨e, hm, rfl⟩))
  have lt := grows (q e) (fun eq => no ⟨q, hq, eq⟩)
  exact (ne_of_lt lt) (by simpa [potential, shift] using h1.symm.trans h2)

private theorem mobile_in_closure {p : Phase E T} {w : E → ℕ}
    (terminal : ∀ q, ReflTransGen (step M w) p q → ReflTransGen (step M w) q p)
    (x : Fin T) : {e | mobile M w p e} ⊆ M.closure (atSlot M w p x) := by
  intro e he
  obtain ⟨q, hq, hx⟩ := visits M terminal he x
  obtain ⟨_, _, ground, pos, _⟩ := he
  have heq := constant_orbit p terminal (fun r => M.closure (atSlot M w r x))
    (fun _ _ _ move => active_mono_step M move x) hq
  rw [heq]
  exact M.mem_closure_of_mem' ⟨ground, by dsimp only; rw [hx]; left; exact ⟨le_rfl, by omega⟩⟩ ground

private theorem fixed_essential {p : Phase E T} {w : E → ℕ}
    (terminal : ∀ q, ReflTransGen (step M w) p q → ReflTransGen (step M w) q p)
    {b : E} (ground : b ∈ M.E) (pos : 0 < w b) (fixed : ¬ mobile M w p b) :
    b ∉ M.closure ((atSlot M w p (p b) \ {b}) ∪ {e | mobile M w p e}) := by
  let clean (q : Phase E T) := atSlot M w q (p b) \ {b}
  have inc : ∀ q, ReflTransGen (step M w) p q → ∀ z, step M w q z →
      M.closure (clean q) ⊆ M.closure (clean z) := by
    rintro q hq _ ⟨e, hm, rfl⟩
    have same := fixed_phase M fixed hq
    have ne : b ≠ e := fun eq => fixed ⟨q, hq, eq ▸ hm⟩
    have ess : b ∉ M.closure (atSlot M w q (q b) \ {b}) :=
      fun bad => fixed ⟨q, hq, ground, pos, bad⟩
    simpa only [clean, ← same] using deleted_mono M hm ne ess
  have inside : {e | mobile M w p e} ⊆ M.closure (clean p) := by
    intro e he
    obtain ⟨q, hq, hphase⟩ := visits M terminal he (p b)
    have ne : e ≠ b := fun eq => fixed (eq ▸ he)
    obtain ⟨_, _, eg, ep, _⟩ := he
    rw [constant_orbit p terminal (fun r => M.closure (clean r)) inc hq]
    apply M.mem_closure_of_mem' _ eg
    exact ⟨⟨eg, by dsimp only; rw [hphase]; left; exact ⟨le_rfl, by omega⟩⟩, ne⟩
  exact fun bad => fixed ⟨p, .refl, ground, pos,
    M.closure_subset_closure_of_subset_closure (Set.union_subset
      (fun e he => M.mem_closure_of_mem' he he.1.1) inside) bad⟩

private noncomputable def rankN (S : Set E) := (M.eRk S).toNat

private theorem rank_insert {S : Set E} {e : E} (he : e ∈ M.E \ M.closure S) :
    rankN M (insert e S) = rankN M S + 1 := by
  have hf := (M.isRkFinite_of_finite (Set.toFinite S)).eRk_lt_top.ne
  simp [rankN, Matroid.eRk_insert_eq_add_one he, ENat.toNat_add hf]

private theorem rank_fixed {w : E → ℕ} {p : Phase E T}
    (terminal : ∀ q, ReflTransGen (step M w) p q → ReflTransGen (step M w) q p)
    (small : ∀ e, w e ≤ T) (x : Fin T) (R : Set E) (sub : R ⊆ {e | mobile M w p e})
    (B : Finset E) (fixed : ∀ b ∈ B, b ∈ atSlot M w p x ∧ ¬ mobile M w p b) :
    rankN M (R ∪ (B : Set E)) = rankN M R + B.card := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    obtain h | hn := B.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨b, hb, least⟩ := Finset.exists_min_image B (fun e => age T (p e) x) hn
    have ha := (fixed b hb).1
    have pos : 0 < w b := by
      have h := (on_iff_age (p b).isLt x.isLt (small b)).mp ha.2
      omega
    have notcl := fixed_essential M terminal ha.1 pos (fixed b hb).2
    have subs : R ∪ (↑(B.erase b) : Set E) ⊆
        (atSlot M w p (p b) \ {b}) ∪ {e | mobile M w p e} := by
      rintro a (hr | hab)
      · exact Or.inr (sub hr)
      · obtain ⟨ne, hm⟩ := Finset.mem_erase.mp hab
        have aa := (fixed a hm).1
        exact Or.inl ⟨⟨aa.1, covers_later_start (p a).isLt (p b).isLt x.isLt (small a)
          aa.2 (least a hm)⟩, ne⟩
    have eq : R ∪ (B : Set E) = insert b (R ∪ (↑(B.erase b) : Set E)) := by
      ext a; simp; grind
    have IH := ih (B.erase b) (Finset.erase_ssubset hb)
      (fun a h => fixed a (Finset.mem_of_mem_erase h))
    rw [eq, rank_insert M ⟨ha.1, fun h => notcl (M.closure_subset_closure subs h)⟩, IH]
    have := Finset.card_erase_add_one hb
    omega

private theorem rank_le_card (s : Finset E) : rankN M s ≤ s.card := by
  have h := M.eRk_le_encard (s : Set E)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  simpa [rankN] using ENat.toNat_le_toNat h (by simp)

private theorem indep_of_rank (s : Finset E) (h : s.card ≤ rankN M s) : M.Indep (s : Set E) := by
  apply M.indep_iff_eRk_eq_encard.mpr
  have eq := h.antisymm (rank_le_card M s)
  have hf := (M.isRkFinite_of_finite (Set.toFinite (s : Set E))).eRk_lt_top.ne
  rw [Set.encard_coe_eq_coe_finsetCard, eq]
  exact (ENat.coe_toNat hf).symm

/-- A cyclic shift of the slots preserves the number of active slots of an edge. -/
private theorem slot_count (s : Fin T) (d : ℕ) (hd : d ≤ T) :
    (Finset.univ.filter (fun x : Fin T => decide (age T s x < d))).card = d := by
  classical
  let offset (a : Fin d) : Fin T := ⟨after T s a, end_in_period s.isLt (by omega)⟩
  let slots := Finset.univ.filter (fun x : Fin T => decide (age T s x < d))
  have bound {x : Fin T} (h : x ∈ slots) : age T s x < d := by simpa [slots] using h
  change slots.card = d
  calc
    _ = (Finset.univ : Finset (Fin d)).card := by
      refine Finset.card_bij' (fun x h => ⟨age T s x, bound h⟩ : ∀ x : Fin T, x ∈ slots → Fin d)
        (fun a _ => offset a) ?_ ?_ ?_ ?_
      · simp
      · intro a _
        have := s.isLt; have := a.isLt
        simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          offset, after, age]
        split_ifs <;> omega
      · intro a ha
        have := s.isLt; have := a.isLt
        apply Fin.ext
        simp only [offset, after, age]; split_ifs <;> omega
      · intro a _
        have := s.isLt; have := a.isLt
        apply Fin.ext
        simp only [offset, after, age]; split_ifs <;> omega
    _ = d := Finset.card_fin d

/-- Sufficiency of the circular independent-arc theorem. Pushes follow the
matroid exchange argument of van den Heuvel and Thomassé. In a terminal
orbit the mobile elements span their own rank at every slot. Their total
weight forces equality at every slot, avoiding induction on minors. -/
theorem independent_arcs_proved : IndependentArcs M := by
  classical
  intro T w positive small density
  letI : NeZero T := ⟨by omega⟩
  obtain ⟨p, terminal⟩ := terminal_orbit (step M (T := T) w)
  let U := Finset.univ.filter (mobile M w p)
  let A (x : Fin T) := (atSlot M w p x).toFinset
  let live (x : Fin T) := U ∩ A x
  let fixed (x : Fin T) := A x \ U
  have memU (e) : e ∈ U ↔ mobile M w p e := by simp [U]
  have memA (x : Fin T) (e) : e ∈ A x ↔ e ∈ atSlot M w p x := by simp [A]
  have coeA (x : Fin T) : (↑(A x) : Set E) = atSlot M w p x := Set.ext (memA x)
  have ground : (U : Set E) ⊆ M.E := by
    intro e he; obtain ⟨_, _, hm⟩ := (memU e).mp he; exact hm.1
  have part (x) : live x ∪ fixed x = A x := by ext; simp [live, fixed]; tauto
  have splitcard (x) : (live x).card + (fixed x).card = (A x).card := by
    rw [← Finset.card_union_of_disjoint, part]
    simp [Finset.disjoint_left, live, fixed]; tauto
  have rankA (x) : rankN M (A x) = rankN M U + (fixed x).card := by
    have hcl : M.closure (↑U ∪ (fixed x : Set E)) = M.closure (A x) := by
      apply Set.Subset.antisymm
      · apply M.closure_subset_closure_of_subset_closure
        rintro e (he | he)
        · rw [coeA]; exact mobile_in_closure M terminal x ((memU _).mp he)
        · have hm := Finset.mem_sdiff.mp he
          exact M.mem_closure_of_mem' hm.1 ((memA _ _).mp hm.1).1
      · apply M.closure_subset_closure
        intro e he
        by_cases h : e ∈ U
        · exact Or.inl h
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨he,h⟩)
    have eq : rankN M (↑U ∪ (fixed x : Set E)) = rankN M (A x) := by
      unfold rankN
      rw [← M.eRk_closure_eq (↑U ∪ (fixed x : Set E)), hcl, M.eRk_closure_eq]
    rw [← eq]
    exact rank_fixed M terminal small x _ (fun e he => (memU e).mp he) _
      (fun b hb => ⟨(memA _ _).mp (Finset.mem_sdiff.mp hb).1,
        fun hm => (Finset.mem_sdiff.mp hb).2 ((memU _).mpr hm)⟩)
  have live_rank (x) : rankN M (live x) = rankN M U := by
    have ff := rank_fixed M terminal small x (↑(live x))
      (fun e he => (memU e).mp (Finset.mem_inter.mp he).1) (fixed x)
      (fun b hb => ⟨(memA _ _).mp (Finset.mem_sdiff.mp hb).1,
        fun hm => (Finset.mem_sdiff.mp hb).2 ((memU _).mpr hm)⟩)
    rw [← Finset.coe_union, part, rankA] at ff
    omega
  have lower (x) : rankN M U ≤ (live x).card := live_rank x ▸ rank_le_card M (live x)
  have load : ∑ x : Fin T, (live x).card = ∑ e ∈ U, w e := by
    calc
      _ = ∑ x : Fin T, ∑ e ∈ U, if e ∈ A x then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [show live x = U.filter (fun e => e ∈ A x) from Finset.filter_mem_eq_inter.symm, Finset.card_filter]
      _ = ∑ e ∈ U, ∑ x : Fin T, if e ∈ A x then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        have h (x : Fin T) : e ∈ A x ↔ age T (p e) x < w e := by
          rw [memA]; exact (and_iff_right (ground he)).trans (on_iff_age (p e).isLt x.isLt (small e))
        simp_rw [h]
        simpa only [Finset.card_filter, decide_eq_true_eq] using slot_count (p e) (w e) (small e)
  have total : ∑ x : Fin T, (live x).card ≤ ∑ _ : Fin T, rankN M U := by
    rw [load]
    simpa [rankN] using density U ground
  have tight (x : Fin T) : (live x).card = rankN M U := by
    by_contra! ne
    have lt : rankN M U < (live x).card := lt_of_le_of_ne (lower x) ne.symm
    exact (not_lt_of_ge total) (Finset.sum_lt_sum (fun y _ => lower y) ⟨x, Finset.mem_univ _, lt⟩)
  refine ⟨fun e => (p e).val, fun e => (p e).isLt, fun t ht => ?_⟩
  let x : Fin T := ⟨t, ht⟩
  have h := splitcard x
  rw [tight] at h
  have hi := indep_of_rank M (A x) (by rw [rankA]; omega)
  rw [coeA] at hi
  exact hi

end
end Wulf
#print axioms Wulf.independent_arcs_proved
