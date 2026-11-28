module

public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace LamiGiovannetti

/-- Cartesian coordinates in the Pauli basis X,Y,Z. -/
structure V where
  x : ℝ
  y : ℝ
  z : ℝ

namespace V
def dot (a b : V) := a.x*b.x + a.y*b.y + a.z*b.z
def plus (a b : V) : V := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scale (k : ℝ) (a : V) : V := ⟨k*a.x,k*a.y,k*a.z⟩
def cross (a b : V) : V := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
end V

/-- Rows of the real linear part. -/
structure M where
  a : V
  b : V
  c : V

namespace M
def act (m : M) (v : V) : V := ⟨m.a.dot v,m.b.dot v,m.c.dot v⟩
def tr (m : M) : M := ⟨⟨m.a.x,m.b.x,m.c.x⟩,⟨m.a.y,m.b.y,m.c.y⟩,⟨m.a.z,m.b.z,m.c.z⟩⟩
def mul (l r : M) : M := ⟨r.tr.act l.a,r.tr.act l.b,r.tr.act l.c⟩
def cof (m : M) : M := ⟨m.b.cross m.c,m.c.cross m.a,m.a.cross m.b⟩
def det (m : M) := m.a.dot (m.b.cross m.c)
def normSq (m : M) := m.a.dot m.a + m.b.dot m.b + m.c.dot m.c
end M

/-- Homogeneous Bloch coordinates for Eq. (4). With s > 0 this acts by r ↦ (m r+t)/s. -/
structure Map where
  s : ℝ
  m : M
  t : V

/-- Outer map f after inner map g. -/
def comp (f g : Map) : Map := ⟨f.s*g.s, f.m.mul g.m, (f.m.act g.t).plus (f.t.scale g.s)⟩

/-- det(4s J) for the normalized Choi state, with ε = 1 for J and −1 for its
partial transpose. Expand in the Pauli basis as in Eqs. (5), (6), (78). -/
def choiDet (f : Map) (ε : ℝ) : ℝ :=
  let m := f.m
  let t := f.t
  let v := m.tr.act t
  (f.s^2 - t.dot t - m.normSq)^2 - 4 * (m.cof.normSq + v.dot v - 2*ε*f.s*m.det)

/-- A trace-preserving Hermiticity-preserving affine map is CP exactly when its
Choi matrix is positive semidefinite. These are its second, third and fourth
elementary symmetric eigenvalue polynomials for 4s J. Its trace is 4s. -/
def Channel (f : Map) : Prop :=
  let k := f.t.dot f.t + f.m.normSq
  0 < f.s ∧ 0 ≤ 6*f.s^2-2*k ∧ 0 ≤ 4*f.s^3-4*f.s*k+8*f.m.det ∧ 0 ≤ choiDet f 1

/-- For a physical two-qubit Choi state, separability is equivalent to
nonnegative partial-transpose determinant (Augusiak–Demianowicz–Horodecki). -/
def EB (f : Map) : Prop := 0 ≤ choiDet f (-1)

/-- The complete SU(2) conjugation family, parametrized projectively by nonzero
real quaternions. Its homogeneous scale is the squared quaternion norm. -/
def rot (w x y z : ℝ) : Map :=
  let n := w*w+x*x+y*y+z*z
  ⟨n, ⟨⟨n-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)⟩,
       ⟨2*(x*y+w*z),n-2*(x*x+z*z),2*(y*z-w*x)⟩,
       ⟨2*(x*z-w*y),2*(y*z+w*x),n-2*(x*x+y*y)⟩⟩, ⟨0,0,0⟩⟩

def Unitary (f : Map) : Prop := ∃ w x y z, 0 < (rot w x y z).s ∧ f = rot w x y z

/-- k filters separate k+1 channel uses. The outermost filter is listed first. -/
def chain (f : Map) : List Map → Map
  | [] => f
  | g :: gs => comp f (comp g (chain f gs))

/-- Upper cut of the filtered index, indexed by the number of filters. -/
def cutoff (f : Map) (P : Map → Prop) (k : ℕ) : Prop :=
  ∀ gs : List Map, gs.length = k → (∀ g ∈ gs, P g) → EB (chain f gs)

/-- Upper cut of max_U n(Uφ). The outer U in (Uφ)^(k+1) preserves EB. -/
def fixedCutoff (f : Map) (k : ℕ) : Prop := ∀ g, Unitary g → EB (chain f (List.replicate k g))

/-- Lami and Giovannetti, arXiv:1411.2517v4, Conjecture 1, Eq. (73).
“Let φ ∈ CPt₂ be a qubit channel. Then N(φ) = N_U(φ) = max { n(Uφ) : U ∈ U₂ }.”
Indices in {1,2,…,∞} are equal iff their upper cuts agree at every length;
an infinite index has empty upper cut. -/
def Conjecture : Prop := ∀ f, Channel f → ∀ k : ℕ,
  (cutoff f Channel k ↔ cutoff f Unitary k) ∧ (cutoff f Unitary k ↔ fixedCutoff f k)

end LamiGiovannetti
