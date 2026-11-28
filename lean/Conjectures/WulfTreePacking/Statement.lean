import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Wulf

/-- Finite undirected graph connectivity by nontrivial vertex cuts. -/
def CutConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ U : Set V, U.Nonempty → Uᶜ.Nonempty → ∃ a ∈ U, ∃ b ∉ U, G.Adj a b

/-- A finite connected graph is a tree exactly when |E|+1=|V|. -/
def TreeGraph {V : Type*} [Finite V] (B : SimpleGraph V) : Prop :=
  CutConnected B ∧ Nat.card B.edgeSet + 1 = Nat.card V

/-- A preemptive T-packing consists of T spanning trees. Weights bound the
number of slots in which each edge occurs. -/
def Pack {V : Type*} [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℕ) (T : ℕ) : Prop := by
  classical
  exact ∃ B : Fin T → SimpleGraph V, (∀ i, B i ≤ G ∧ TreeGraph (B i)) ∧
    ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (B i).edgeSet).card ≤ w e

/-- Allow separated connected slots, as in the source. A slot counts if
the edges active through its interior support a spanning tree. -/
def Linear {V : Type*} [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℕ) (N : ℕ) : Prop :=
  ∃ (activation : Sym2 V → ℕ) (slots : Finset ℕ), N ≤ slots.card ∧
    ∀ t ∈ slots, ∃ B : SimpleGraph V, B ≤ G ∧ TreeGraph B ∧
      ∀ e ∈ B.edgeSet, activation e ≤ t ∧ t < activation e + w e

/-- Wulf, IWOCA 2021, Question 2: “Is the integrality gap unbounded?”
A negative answer in its sharp quantitative form, including the zero case.
The bound gives strict gap below two at every positive finite optimum. -/
def SharpUpper : Prop :=
  ∀ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) (_ : CutConnected G)
    (w : Sym2 (Fin n) → ℕ) (T : ℕ), Pack G w T → Linear G w (if T = 0 then 0 else T/2 + 1)

end Wulf

/-- Wulf's Question 2 has a negative answer if one fixed constant bounds
every feasible integral packing by a feasible nonpreemptive duration. -/
def Wulf.BoundedGap : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) (_ : Wulf.CutConnected G)
    (w : Sym2 (Fin n) → ℕ) (T : ℕ), Wulf.Pack G w T →
      ∃ N, Wulf.Linear G w N ∧ T ≤ C * N
