import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Data.Int.Interval

open scoped BigOperators

open Classical in
/-- The weight is the incoming label sum minus the outgoing label sum. -/
noncomputable def FourNodeTwoCycles.weight {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) (v : V) : ℤ :=
  (∑ u, if u ∈ {u | G.Adj u v} then g u else 0) -
    (∑ u, if u ∈ {u | G.Adj v u} then g u else 0)

/-- The labels are 1 through the order of the graph, with equal weight at all vertices. -/
def FourNodeTwoCycles.IsDDMLabeling {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) : Prop :=
  Set.BijOn g Set.univ (Set.Icc (1 : ℤ) (Fintype.card V : ℤ)) ∧
    ∃ k : ℕ, ∀ v, FourNodeTwoCycles.weight G g v = (k : ℤ)

/-- The two disjoint directed cycles have arcs from each position to its successor. -/
def FourNodeTwoCycles.cycles (L : ℕ) [NeZero L] : Digraph (Fin 2 × Fin L) :=
  ⟨fun x y => y = (x.1, x.2 + 1)⟩

/-- The unshifted weighted sum preserves both sets of internal arcs. Each
positive internal weight gives an arc to the base and each negative one gives an arc from it. -/
noncomputable def FourNodeTwoCycles.weightedJoin {V W : Type} [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => FourNodeTwoCycles.weight H h x = -g v
    | .inr x, .inl v => FourNodeTwoCycles.weight H h x = g v

open Classical in
/-- Base vertices incident to at least one arc joining the two parts. -/
noncomputable def FourNodeTwoCycles.attachmentVertices {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Finset V :=
  Finset.univ.filter fun v => ∃ x,
    (FourNodeTwoCycles.weightedJoin G g H h).Adj (.inl v) (.inr x) ∨
    (FourNodeTwoCycles.weightedJoin G g H h).Adj (.inr x) (.inl v)

/-- Definitions 1.4–1.5 at shift zero with exactly four attachment vertices. -/
def FourNodeTwoCycles.IsAttachment {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Prop :=
  Set.BijOn h Set.univ
      (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
    (∀ x, FourNodeTwoCycles.weight H h x = 0 ∨
      ∃ v, |FourNodeTwoCycles.weight H h x| = g v) ∧
    Std.Asymm (FourNodeTwoCycles.weightedJoin G g H h).Adj ∧
    FourNodeTwoCycles.IsDDMLabeling (FourNodeTwoCycles.weightedJoin G g H h) (Sum.elim g h) ∧
    (FourNodeTwoCycles.attachmentVertices G g H h).card = 4

/-- A length is feasible on the given base with its given DDM labeling. -/
def FourNodeTwoCycles.Feasible {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) (L : ℕ) : Prop :=
  ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ h, FourNodeTwoCycles.IsAttachment G g (FourNodeTwoCycles.cycles L) h

/-- Question 1.10 at p = 2 and s = 4, with attainment and the sharp bound. -/
def wishpool_target_prop : Prop :=
  ∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
    Std.Asymm G.Adj → FourNodeTwoCycles.IsDDMLabeling G g →
      (4 ≤ Fintype.card V → IsLeast {L | FourNodeTwoCycles.Feasible G g L} 8) ∧
        (∀ L, FourNodeTwoCycles.Feasible G g L → 4 ≤ Fintype.card V)
