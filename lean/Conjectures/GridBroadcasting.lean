module
public import Conjectures.GridBroadcasting.BoundaryAnd
public import Conjectures.GridBroadcasting.BoundaryParity

@[expose] public section
namespace GridBroadcasting
open Filter Topology

private def Classified (g : Gate) : Prop :=
  (∃ φ : Bool → Bool, g = fun a _ => φ a) ∨
  (∃ φ : Bool → Bool, g = mirror (fun a _ => φ a)) ∨
  g = Bool.and ∨ g = dual Bool.and ∨
  g = Bool.xor ∨ g = dual Bool.xor ∨
  g = gateOf .nand ∨ g = dual (gateOf .nand) ∨
  g = gateOf .imp ∨ g = mirror (gateOf .imp) ∨
  g = dual (gateOf .imp) ∨ g = mirror (dual (gateOf .imp))

private theorem all_classified : ∀ g : Gate, Classified g := by
  unfold Classified
  decide +kernel

/-- The complete 2D all-common-gates statement of Makur--Mossel--Polyanskiy.
    The source-conditioned laws include every identity boundary and every
    interior vertex of the growing layer. -/
theorem conjecture_true : Conjecture := by
  intro p hp hq g
  let F := fun (f : Gate) => Tendsto (tv p f) atTop (𝓝 0)
  have hd (f : Gate) (h : F f) : F (dual f) := by
    simpa only [F,show tv p (dual f) = tv p f from funext (tv_dual p f)] using h
  have hm (f : Gate) (h : F f) : F (mirror f) := by
    simpa only [F,show tv p (mirror f) = tv p f from funext (tv_mirror p f)] using h
  have hu (φ : Bool → Bool) : F (fun a _ => φ a) :=
    limit_of_disagreements hp hq _ (unary_disagreement hp.le hq.le φ)
  have ha : F Bool.and := limit_of_disagreements hp hq _ (and_disagreement hp.le hq.le)
  have hx : F Bool.xor := xor_forgets hp hq
  have hn : F (gateOf .nand) := rule_forgets .nand hp hq
  have hi : F (gateOf .imp) := rule_forgets .imp hp hq
  rcases all_classified g with ⟨φ,rfl⟩|⟨φ,rfl⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hu φ
  · exact hm _ (hu φ)
  · exact ha
  · exact hd _ ha
  · exact hx
  · exact hd _ hx
  · exact hn
  · exact hd _ hn
  · exact hi
  · exact hm _ hi
  · exact hd _ hi
  · exact hm _ (hd _ hi)

/-- Both endpoints may have independently chosen fixed unary rules. Taking the
    same rule recovers §I-C, including the identity setting of §II-A. -/
theorem conjecture_any_boundary : ConjectureAnyBoundary := by
  intro B p hp hq g
  let F := fun f : Gate => ∀ A : Ends, Tendsto (A.tv p f) atTop (𝓝 0)
  have hd (f : Gate) (h : F f) : F (dual f) := by
    intro A
    have eq : A.tv p (dual f) = A.conjugate.tv p f := by
      funext k; simpa only [Ends.conjugate_conjugate] using A.conjugate.tv_dual p f k
    rw [eq]; exact h _
  have hm (f : Gate) (h : F f) : F (mirror f) := by
    intro A
    have eq : A.tv p (mirror f) = A.swap.tv p f := by
      funext k; exact A.swap.tv_mirror p f k
    rw [eq]; exact h _
  have hu (φ : Bool → Bool) : F (fun a _ => φ a) := fun A =>
    A.limit_of_disagreements hp (by linarith) hp hq _ (A.unary_disagreement hp.le hq.le φ)
  have ha : F Bool.and := fun A => A.and_forgets hp hq
  have hx : F Bool.xor := fun A => A.xor_forgets hp hq
  have hn : F (gateOf .nand) := fun A => A.rule_forgets .nand hp hq
  have hi : F (gateOf .imp) := fun A => A.rule_forgets .imp hp hq
  rcases all_classified g with ⟨φ,rfl⟩|⟨φ,rfl⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hu φ B
  · exact hm _ (hu φ) B
  · exact ha B
  · exact hd _ ha B
  · exact hx B
  · exact hd _ hx B
  · exact hn B
  · exact hd _ hn B
  · exact hi B
  · exact hm _ hi B
  · exact hd _ hi B
  · exact hm _ (hd _ hi) B

end GridBroadcasting
