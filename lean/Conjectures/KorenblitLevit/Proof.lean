import Conjectures.KorenblitLevit.Statement
namespace KorenblitLevit.Expr

theorem eval_congr {v w : Nat → Bool} (F : Expr) (h : ∀ i ∈ F.vars, v i = w i) :
    F.eval v = F.eval w := by
  induction F with
  | var i => exact h i (by simp [vars])
  | gate o l r il ir =>
    simp only [eval]; rw [il (by intro i hi; exact h i (by simp [vars, hi])),
                           ir (by intro i hi; exact h i (by simp [vars, hi]))]

@[simp] theorem eval_const (F : Expr) (b : Bool) : F.eval (fun _ => b) = b := by
  induction F with
  | var i => rfl
  | gate o l r il ir => cases o <;> cases b <;> simp_all [eval, op]

def join (o b : Bool) (l r : Option Expr) : Option Expr :=
  match l,r with
  | some a, some c => some (.gate o a c)
  | none, t | t, none => if o = b then none else t

def cut (x : Nat) (b : Bool) : Expr → Option Expr
  | var i => if i=x then none else some (.var i)
  | gate o l r => join o b (cut x b l) (cut x b r)

def read (b : Bool) (v : Nat → Bool) (F : Option Expr) := F.elim b (eval v)

theorem read_join (o b : Bool) (v : Nat → Bool) (l r : Option Expr) :
    read b v (join o b l r) = op o (read b v l) (read b v r) := by
  cases o <;> cases b <;> cases l <;> cases r <;> simp [read,join,op,eval]

theorem read_cut (x : Nat) (b : Bool) (v : Nat → Bool) (F : Expr) :
    read b v (cut x b F) = F.eval (fun i => if i=x then b else v i) := by
  induction F with
  | var i => by_cases h : i=x <;> simp [cut,read,eval,h]
  | gate o l r il ir => rw [cut, read_join, il, ir, eval]

theorem cut_outside (x : Nat) (b : Bool) (F : Expr) (hx : x ∉ F.vars) :
    cut x b F = some F := by
  induction F with
  | var i => simp_all [cut,vars,ne_comm]
  | gate o l r il ir => simp_all [cut, vars, join]

def cost (r : Option Expr) := r.elim 0 plus

theorem cut_cost (x : Nat) (b : Bool) (F : Expr) : cost (cut x b F) ≤ F.plus := by
  induction F with
  | var i => simp [cut,cost]; split <;> simp [plus]
  | gate o l r il ir =>
    simp only [cut, plus]
    generalize hl : cut x b l = a at *
    generalize hr : cut x b r = c at *
    cases o <;> cases b <;> cases a <;> cases c <;> simp_all [cost, join, plus] <;> omega

theorem cut_false_cost (x : Nat) (F : Expr) (hx : x ∈ F.vars) (g : Expr)
    (hg : cut x false F = some g) : g.plus < F.plus := by
  induction F generalizing g with
  | var i => simp_all [vars,cut]
  | gate o l r il ir =>
    have LL := cut_cost x false l
    have RR := cut_cost x false r
    simp only [vars,List.mem_append] at hx
    simp only [cut] at hg
    generalize hl : cut x false l = a at *
    generalize hr : cut x false r = c at *
    cases o <;> cases a <;> cases c <;> simp_all [join, cost, plus] <;> subst_vars <;>
      (try simp_all [plus]) <;> first | omega | grind

def Essential (F : Expr) (x : Nat) := ∃ u v : Nat → Bool,
    (∀ i, i ≠ x → u i = v i) ∧ F.eval u ≠ F.eval v

theorem essential_mem {F : Expr} {x : Nat} (h : Essential F x) : x ∈ F.vars := by
  obtain ⟨u,v,uv,ne⟩ := h
  apply Classical.byContradiction; intro ha
  exact ne (eval_congr F (fun i hi => uv i (by grind)))

theorem essential_gate {x : Nat} (o : Bool) {l r : Expr} (h : Essential l x)
    (disj : ∀ i ∈ l.vars, i ∉ r.vars) : Essential (.gate o l r) x := by
  obtain ⟨u,v,agree,diff⟩ := h
  let mix (w : Nat → Bool) := fun i => if i ∈ l.vars then w i else !o
  have left (w : Nat → Bool) : l.eval (mix w) = l.eval w :=
    eval_congr _ (by intro i hi; simp [mix,hi])
  have right (w : Nat → Bool) : r.eval (mix w) = !o := by
    rw [← eval_const r (!o)]
    apply eval_congr
    intro i hi
    have hnot : i ∉ l.vars := fun hmem => disj i hmem hi
    simp [mix,hnot]
  refine ⟨mix u, mix v, ?_, ?_⟩
  · intro i hi
    simp [mix, agree i hi]
  · simp only [eval, left, right]
    cases o <;> simpa [op] using diff

theorem essential_iff_mem (F : Expr) (h : F.vars.Nodup) {x : Nat} (hx : x ∈ F.vars) :
    Essential F x := by
  induction F with
  | var i =>
    simp [vars] at hx; subst x
    exact ⟨fun _ => false, fun j => decide (j=i), by intro j hj; simp [hj], by simp [eval]⟩
  | gate o l r il ir =>
    simp only [vars, List.nodup_append] at h
    simp only [vars, List.mem_append] at hx
    rcases hx with hl | hr
    · exact essential_gate o (il h.1 hl) (fun i hi hj => h.2.2 i hi i hj rfl)
    · obtain ⟨a,b,ab,ne⟩ := essential_gate (r := l) o (ir h.2.1 hr)
          (by intro i hir hil; exact h.2.2 i hil i hir rfl)
      refine ⟨a,b,ab,?_⟩
      cases o <;> simpa [eval,op,Bool.or_comm,Bool.and_comm] using ne

inductive Peel : Expr → Nat → Bool → Expr → Prop where
  | base (o : Bool) (x : Nat) (r : Expr) : Peel (.gate o (.var x) r) x (!o) r
  | under {l x b g} (o : Bool) (r : Expr) : Peel l x b g → Peel (.gate o l r) x b (.gate o g r)

theorem exists_peel (o : Bool) (l r : Expr) : ∃ x b g, Peel (.gate o l r) x b g := by
  induction l generalizing o r with
  | var x => exact ⟨_,_,_,.base o x r⟩
  | gate p s t ih _ =>
    obtain ⟨x,b,g,h⟩ := ih p t
    exact ⟨_,_,_,.under o r h⟩

theorem peel_spec {F x b G} (p : Peel F x b G) (h : F.vars.Nodup) :
    x ∈ F.vars ∧ G.vars.Nodup ∧ G.vars.Sublist F.vars ∧ G.vars.length < F.vars.length ∧
    F.plus = G.plus + (!b).toNat ∧ cut x b F = some G := by
  induction p with
  | base o x r =>
    simp only [vars, List.singleton_append, List.nodup_cons] at h ⊢
    cases o <;> simp [h, plus, cut, cut_outside x _ r h.1, join]
  | @under l x b g o r hp ih =>
    simp only [vars,List.nodup_append] at h ⊢
    obtain ⟨hx,hg,sub,sz,pl,cutl⟩ := ih h.1
    have xr : x ∉ r.vars := fun hr => h.2.2 x hx x hr rfl
    refine ⟨List.mem_append_left _ hx, ⟨hg,h.2.1,?_⟩,sub.append_right _,?_,?_,?_⟩
    · exact fun i him => h.2.2 i (sub.subset him)
    · simp_all
    · simp only [plus,pl]; omega
    · simp [cut,cutl,cut_outside x b r xr,join]

theorem minimal (F : Expr) (hn : F.vars.Nodup) (H : Expr) (he : Eqv F H) : F.plus ≤ H.plus := by
  match F with
  | .var _ => simp [plus]
  | .gate o l r =>
    let F := gate o l r
    obtain ⟨x,b,G,hp⟩ := exists_peel o l r
    obtain ⟨hx,hG,_,sz,npl,cf⟩ := peel_spec hp hn
    obtain ⟨a,c,ac,ne⟩ := essential_iff_mem F hn hx
    have hH : x ∈ H.vars := essential_mem ⟨a,c,ac,by rw [← he a, ← he c]; exact ne⟩
    have eqread (v) : read b v (cut x b H) = G.eval v := by
      rw [read_cut, ← he, ← read_cut, cf]; rfl
    cases ch : cut x b H with
    | none =>
      have con := eqread (fun _ => !b)
      simp [ch,read] at con
    | some H' =>
      have heq : Eqv G H' := by intro v; simpa [ch,read] using (eqread v).symm
      have ih := minimal G hG H' heq
      cases b with
      | false => have := cut_false_cost x H hH H' ch; simp at npl; omega
      | true =>
        have hcost := cut_cost x true H
        simp [ch,cost] at hcost
        simp at npl
        omega
termination_by F.vars.length
decreasing_by exact sz


/-- A true gate evaluation witnesses a path using enabled edges. -/
theorem eval_path (v : Nat → Bool) (F : Expr) :
    F.eval v = true ↔ ∃ w, Path F w ∧ ∀ i ∈ w, v i = true := by
  induction F with
  | var i =>
    constructor
    · intro h; exact ⟨[i],.edge i,by simpa [eval] using h⟩
    · rintro ⟨w,p,h⟩; cases p; exact h i (by simp)
  | gate o l r il ir =>
    cases o
    · simp only [eval,op,Bool.false_eq_true,ite_false,Bool.and_eq_true,il,ir]
      constructor
      · rintro ⟨⟨a,pa,ha⟩,⟨b,pb,hb⟩⟩
        exact ⟨a++b,.series pa pb,by intro i hi; simp at hi; grind⟩
      · rintro ⟨w,p,h⟩; cases p with
        | @series _ _ a b pa pb =>
          exact ⟨⟨a,pa,fun i hi => h i (List.mem_append_left _ hi)⟩,
                 ⟨b,pb,fun i hi => h i (List.mem_append_right _ hi)⟩⟩
    · simp only [eval,op,ite_true,Bool.or_eq_true,il,ir]
      constructor
      · rintro (⟨w,p,h⟩ | ⟨w,p,h⟩)
        · exact ⟨w,.parallelLeft p,h⟩
        · exact ⟨w,.parallelRight p,h⟩
      · rintro ⟨w,p,h⟩
        cases p with
        | parallelLeft p => exact Or.inl ⟨_,p,h⟩
        | parallelRight p => exact Or.inr ⟨_,p,h⟩

theorem boolean_minimum : BooleanConjecture := fun F H hn he => minimal F hn H he

theorem graph_minimum : GraphConjecture := by
  intro F H hn paths
  apply minimal F hn H
  intro v
  have h : eval v F = true ↔ eval v H = true := by
    simp only [eval_path,paths]
  grind

def exampleGraph : Expr :=
  .gate false (.gate true (.gate false (.var 0) (.gate true (.var 1) (.var 2)))
      (.var 5)) (.gate true (.var 3) (.var 4))

def words : Expr → List (List Nat)
  | .var i => [[i]]
  | .gate true l r => words l ++ words r
  | .gate false l r => (words l).flatMap fun a => (words r).map fun b => a ++ b

theorem words_spec (F : Expr) (w : List Nat) : w ∈ F.words ↔ Path F w := by
  induction F generalizing w with
  | var i => simp only [words,List.mem_singleton]; constructor
             · rintro rfl; exact .edge i
             · intro h; cases h; rfl
  | gate o l r il ir =>
    cases o
    · simp only [words,List.mem_flatMap,List.mem_map,il,ir]
      constructor
      · rintro ⟨a,ha,b,hb,rfl⟩; exact .series ha hb
      · intro h; cases h with | series ha hb => exact ⟨_,ha,_,hb,rfl⟩
    · simp only [words,List.mem_append,il,ir]; constructor
      · rintro (h | h)
        · exact .parallelLeft h
        · exact .parallelRight h
      · intro h; cases h with
        | parallelLeft hh => exact Or.inl hh
        | parallelRight hh => exact Or.inr hh

example : exampleGraph.words =
    [[0,1,3],[0,1,4],[0,2,3],[0,2,4],[5,3],[5,4]] := by decide

example : exampleGraph.vars.Nodup ∧ exampleGraph.plus = 3 := by decide

end KorenblitLevit.Expr
