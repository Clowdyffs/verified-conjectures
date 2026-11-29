module
public import Conjectures.GridBroadcasting.Forgetting
@[expose] public section
namespace GridBroadcasting
open Filter Topology

def dual (g : Gate) : Gate := fun a b => !(g (!a) (!b))
def mirror (g : Gate) : Gate := fun a b => g b a

def complement (k : ℕ) : Row k ≃ Row k where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def reverse (k : ℕ) : Row k ≃ Row k where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

@[simp] theorem wire_not (p : ℝ) (a y : Bool) : wire p (!a) (!y) = wire p a y := by
  cases a <;> cases y <;> rfl

private theorem interior_not (p : ℝ) (g : Gate) (a b y : Bool) :
    interior p (dual g) (!a) (!b) (!y) = interior p g a b y := by
  unfold interior
  let e : Bool ≃ Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩
  conv_lhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro u _
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro v _
  change wire p (!a) (!u) * wire p (!b) (!v) * (if (!(g (!(!u)) (!(!v)))) = !y then 1 else 0) = _
  simp only [wire_not,Bool.not_not]
  cases g u v <;> cases y <;> rfl

private theorem interior_rev (p : ℝ) (g : Gate) (a b y : Bool) :
    interior p (mirror g) b a y = interior p g a b y := by
  unfold interior
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  simp only [mirror]
  by_cases h : g u v = y <;> simp [h,mul_comm]

def conjugateUnary (f : Bool → Bool) (b : Bool) : Bool := !(f (!b))

@[simp] theorem conjugateUnary_twice (f : Bool → Bool) : conjugateUnary (conjugateUnary f) = f := by
  funext b; simp [conjugateUnary]

@[simp] theorem conjugateUnary_id : conjugateUnary id = id := by
  funext b; simp [conjugateUnary]

def Ends.conjugate (B : Ends) : Ends := ⟨conjugateUnary B.left, conjugateUnary B.right⟩
def Ends.swap (B : Ends) : Ends := ⟨B.right, B.left⟩

@[simp] theorem Ends.swap_swap (B : Ends) : B.swap.swap = B := rfl

@[simp] theorem Ends.conjugate_conjugate (B : Ends) : B.conjugate.conjugate = B := by
  cases B
  simp [conjugate]

private theorem unary_conjugate (p : ℝ) (f : Bool → Bool) (a y : Bool) :
    unaryWire p (conjugateUnary f) (!a) (!y) = unaryWire p f a y := by
  cases a <;> cases y <;> cases h₀ : f false <;> cases h₁ : f true <;>
    simp [unaryWire,conjugateUnary,wire,h₀,h₁,add_comm]

theorem Ends.trans_dual (B : Ends) (p : ℝ) (g : Gate) {k : ℕ} (x : Row k) (y : Row (k+1)) :
    B.conjugate.transition p (dual g) (complement k x) (complement _ y) = B.transition p g x y := by
  apply Finset.prod_congr rfl
  intro j _
  unfold site
  split <;> (try split) <;> first | apply unary_conjugate | apply interior_not

theorem Ends.trans_mirror (B : Ends) (p : ℝ) (g : Gate) {k : ℕ} (x : Row k) (y : Row (k+1)) :
    B.swap.transition p (mirror g) (reverse k x) (reverse _ y) = B.transition p g x y := by
  unfold transition
  rw [← Equiv.prod_comp (Fin.revPerm : Fin (k+2) ≃ _)]
  apply Finset.prod_congr rfl; intro j _
  change B.swap.site p (mirror g) (fun i => x i.rev) j.rev (y j.rev.rev) = B.site p g x j (y j)
  simp only [Fin.rev_rev]
  unfold site
  by_cases h₀ : j.val = 0
  · have hl : j.rev.val = k+1 := by simp [Fin.val_rev,h₀]
    simp [swap,h₀,hl]
  by_cases hl : j.val=k+1
  · have h₁ : j.rev.val=0 := by simp [Fin.val_rev,hl]
    simp [swap,h₀,hl,h₁]
  have hr₀ : j.rev.val ≠ 0 := by simp only [Fin.val_rev]; omega
  have hrl : j.rev.val ≠ k+1 := by simp only [Fin.val_rev]; omega
  simp only [h₀,hl,hr₀,hrl,↓reduceDIte]
  rw [interior_rev]
  congr 2 <;> apply Fin.ext <;> simp only [Fin.val_rev,Fin.val_mk] <;> omega

theorem Ends.law_dual (B : Ends) (p : ℝ) (g : Gate) (b : Bool) (k : ℕ) (x : Row k) :
    B.conjugate.law p (dual g) (!b) k (complement _ x) = B.law p g b k x := by
  induction k with
  | zero => simp [law,complement]
  | succ k ih =>
    simp only [law]
    rw [← Equiv.sum_comp (complement k)]
    apply Finset.sum_congr rfl; intro s _
    rw [ih,trans_dual]

theorem Ends.law_mirror (B : Ends) (p : ℝ) (g : Gate) (b : Bool) (k : ℕ) (x : Row k) :
    B.swap.law p (mirror g) b k (reverse _ x) = B.law p g b k x := by
  induction k with
  | zero => simp [law,reverse]
  | succ k ih =>
    simp only [law]
    rw [← Equiv.sum_comp (reverse k)]
    apply Finset.sum_congr rfl; intro s _
    rw [ih,trans_mirror]

theorem Ends.tv_dual (B : Ends) (p : ℝ) (g : Gate) (k : ℕ) : B.conjugate.tv p (dual g) k = B.tv p g k := by
  unfold tv
  rw [← Equiv.sum_comp (complement k)]
  congr 1
  apply Finset.sum_congr rfl; intro x _
  have h := B.law_dual p g false k x
  have h' := B.law_dual p g true k x
  simp only [Bool.not_false,Bool.not_true] at h h'
  rw [h,h',abs_sub_comm]

theorem Ends.tv_mirror (B : Ends) (p : ℝ) (g : Gate) (k : ℕ) : B.swap.tv p (mirror g) k = B.tv p g k := by
  unfold tv
  rw [← Equiv.sum_comp (reverse k)]
  simp only [law_mirror]

theorem tv_dual (p : ℝ) (g : Gate) (k : ℕ) : tv p (dual g) k = tv p g k := by
  have h : Ends.identity.conjugate = Ends.identity := by simp [Ends.identity,Ends.conjugate]
  simpa only [h,Ends.tv_identity] using Ends.identity.tv_dual p g k

theorem tv_mirror (p : ℝ) (g : Gate) (k : ℕ) : tv p (mirror g) k = tv p g k := by
  simpa only [show Ends.identity.swap = Ends.identity from rfl,Ends.tv_identity] using Ends.identity.tv_mirror p g k

end GridBroadcasting
