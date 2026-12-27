import Foundations.Substitutions.Evolution.SpacelikeCommutation
import Foundations.Substitutions.Evolution.FaceOracleProof

/-! # One causal order for the oracle and for fields

The causal order is the dependency order of the substitution lattice at a
refinement level: `x` precedes `y` when a forward path joins them. In the
chart of one charge sector this order is the product order on numerator
coordinates (`chart_order`), and the level-zero update intertwines with
the level-`k` update (`chart_update`). The seed tiling and its updates and
the static address lattice are two readings of one object.

From this single order:

* the face oracle's `prior` is the causal order read in a chart;
* every oracle descent is a causal chain;
* the oracle's separability of incomparable source bits follows from the
  fact that a chain meets at most one of two spacelike sites;
* in any local net of observables, an observable localized on a chain
  commutes with everything at one of any two spacelike sites.
-/

namespace Foundations.Substitutions.Evolution.CausalFoundation

open PisotSpec PisotSpec.Subst Matrix CausalSectors SpacelikeCommutation

variable {n : ℕ} (σ : Subst n) (k : ℕ)

/-- `x` causally precedes `y`: a forward dependency path joins them. -/
def Precedes (x y : Addr n) : Prop := ∃ r, Path σ k x r y

/-- Neither address causally precedes the other. -/
def Spacelike (x y : Addr n) : Prop := ¬ Precedes σ k x y ∧ ¬ Precedes σ k y x

/-- A set of addresses that the causal order totally orders. -/
def Chain (C : Set (Addr n)) : Prop :=
  ∀ y ∈ C, ∀ z ∈ C, Precedes σ k y z ∨ Precedes σ k z y

theorem spacelike_symm {x y : Addr n} (h : Spacelike σ k x y) : Spacelike σ k y x :=
  ⟨h.2, h.1⟩

/-- A causal chain meets at most one of two spacelike addresses. -/
theorem chain_excludes {C : Set (Addr n)} (hC : Chain σ k C) {a b : Addr n}
    (sp : Spacelike σ k a b) (ha : a ∈ C) : b ∉ C :=
  fun hb => (hC a ha b hb).elim sp.1 sp.2

theorem chain_mono {C D : Set (Addr n)} (hD : Chain σ k D) (h : C ⊆ D) : Chain σ k C :=
  fun y hy z hz => hD y (h hy) z (h hz)

/-! ## The oracle reads the same order -/

variable {σ k}

/-- The oracle's `prior` on numerator coordinates is the causal order in the chart. -/
theorem prior_iff (det : σ.mat.det ≠ 0) (x v w : Addr n) :
    FaceOracle.prior v w ↔ Precedes σ k (chart σ k x v) (chart σ k x w) :=
  (chart_order σ k det x v w).symm

/-- Spacelike addresses of one sector are exactly incomparable numerator coordinates. -/
theorem spacelike_iff (det : σ.mat.det ≠ 0) (x a b : Addr n) :
    Spacelike σ k (chart σ k x a) (chart σ k x b) ↔
      ¬ FaceOracle.prior a b ∧ ¬ FaceOracle.prior b a :=
  ⟨fun h => ⟨fun p => h.1 ((prior_iff det x a b).mp p), fun p => h.2 ((prior_iff det x b a).mp p)⟩,
   fun h => ⟨fun p => h.1 ((prior_iff det x a b).mpr p), fun p => h.2 ((prior_iff det x b a).mpr p)⟩⟩

/-- Every oracle descent, placed in a chart, is a causal chain. -/
theorem descent_chain (det : σ.mat.det ≠ 0) (x : Addr n) (y : FaceOracle.Vec n)
    (w : List (FaceOracle.Leaf n)) :
    Chain σ k (chart σ k x '' {z | z ∈ FaceOracle.visits y w}) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rcases FaceOracle.visits_chain hu hv with h | h
  · exact Or.inl ((prior_iff det x u v).mp h)
  · exact Or.inr ((prior_iff det x v u).mp h)

/-- The oracle's separability, derived from the causal foundation: two
spacelike source bits cannot both affect one passive observation. -/
theorem oracle_separability (det : σ.mat.det ≠ 0) (x₀ : Addr n)
    (seq : List (FaceOracle.Rule n)) (x : FaceOracle.Vec n) (i : Fin n)
    (a b : FaceOracle.Vec n) (sp : Spacelike σ k (chart σ k x₀ a) (chart σ k x₀ b))
    (family : Bool → Bool → FaceOracle.Seed n)
    (valid : ∀ u v, (family u v).closed = true)
    (same : ∀ u v, (family u v).box = (family false false).box)
    (first : ∀ v y, y ≠ a → (family false v).below y = (family true v).below y)
    (second : ∀ u y, y ≠ b → (family u false).below y = (family u true).below y) :
    let result := fun u v => FaceOracle.observe (FaceOracle.compile n seq) (family u v) x i
    (∀ v, result false v = result true v) ∨ (∀ u, result u false = result u true) := by
  have chain := descent_chain (k := k) det x₀ x (FaceOracle.unfolded n seq i)
  by_cases onPath : a ∈ FaceOracle.visits x (FaceOracle.unfolded n seq i)
  · have off : b ∉ FaceOracle.visits x (FaceOracle.unfolded n seq i) := by
      intro hb
      exact chain_excludes σ k chain sp ⟨a, onPath, rfl⟩ ⟨b, hb, rfl⟩
    exact .inr fun u => FaceOracle.off_path seq x i b off (valid u false) (valid u true)
      ((same u false).trans (same u true).symm) (second u)
  · exact .inl fun v => FaceOracle.off_path seq x i a onPath (valid false v) (valid true v)
      ((same false v).trans (same true v).symm) (first v)

/-! ## Fields read the same order -/

variable {A : Type*} [Ring A]

/-- Separability for operators: an observable localized on a causal chain
commutes with every observable at one of any two spacelike sites. -/
theorem net_separability (N : Net A n) {φ : A} {C : Set (Addr n)} (hC : Chain σ k C)
    (hφ : N.loc φ C) {a b : Addr n} (sp : Spacelike σ k a b) :
    (∀ ψ, N.loc ψ {a} → Commute φ ψ) ∨ (∀ ψ, N.loc ψ {b} → Commute φ ψ) := by
  by_cases ha : a ∈ C
  · have hb := chain_excludes σ k hC sp ha
    exact .inr fun ψ hψ => N.commute hφ hψ (Set.disjoint_singleton_right.mpr hb)
  · exact .inl fun ψ hψ => N.commute hφ hψ (Set.disjoint_singleton_right.mpr ha)

/-- The oracle chain and the operator net together: an observable read
along an oracle descent commutes with every observable at one of any two
spacelike sites of the sector. -/
theorem descent_separability (det : σ.mat.det ≠ 0) (N : Net A n) (x₀ : Addr n)
    (y : FaceOracle.Vec n) (w : List (FaceOracle.Leaf n)) {φ : A}
    (hφ : N.loc φ (chart σ k x₀ '' {z | z ∈ FaceOracle.visits y w}))
    {a b : Addr n} (sp : Spacelike σ k a b) :
    (∀ ψ, N.loc ψ {a} → Commute φ ψ) ∨ (∀ ψ, N.loc ψ {b} → Commute φ ψ) :=
  net_separability N (descent_chain (k := k) det x₀ y w) hφ sp

/-- Observables at two spacelike sites commute in every local net. -/
theorem spacelike_sites (N : Net A n) {a b : Addr n} (sp : Spacelike σ k a b)
    {φ ψ : A} (hφ : N.loc φ {a}) (hψ : N.loc ψ {b}) : Commute φ ψ := by
  have ne : a ≠ b := by
    intro e
    apply sp.1
    rw [e]
    exact ⟨0, Path.nil⟩
  exact N.commute hφ hψ (Set.disjoint_singleton.mpr ne)

end Foundations.Substitutions.Evolution.CausalFoundation
