import Foundations.Substitutions.Evolution.CausalFoundation
import Foundations.Substitutions.Evolution.OracleCounts

/-! # Lorentzian charts of substitution lattices

A substitution on `d+1` letters has one expanding direction and `d`
contracting ones. Read the expanding direction as time and the contracting
ones as space: a linear chart of the address lattice into
`(d+1)`-dimensional Minkowski space, with time as the last coordinate.

A chart is causal for a refinement level when every face step lands in the
closed forward light cone. This is the class of non-singular local update
laws. For every causal chart:

* each forward dependency path lands in the forward cone;
* addresses whose chart difference is Minkowski spacelike are spacelike for
  the substitution's causal order;
* observables at such addresses commute in every local net.

Nothing here depends on one substitution or one dimension.
-/

namespace Foundations.Substitutions.Evolution.LorentzChart

open PisotSpec PisotSpec.Subst Matrix CausalSectors SpacelikeCommutation CausalFoundation

/-! ## Minkowski space of dimension `d+1` -/

variable {d : ℕ}

abbrev Event (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

def time (x : Event d) : ℝ := x (Fin.last d)

def spatial (x : Event d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => x i.castSucc

/-- The closed forward light cone, time last. -/
def forwardCone : Set (Event d) := {x | ‖spatial x‖ ≤ time x}

noncomputable def minkowskiSquare (x : Event d) : ℝ := time x ^ 2 - ‖spatial x‖ ^ 2

theorem time_add (x y : Event d) : time (x + y) = time x + time y := rfl

theorem time_neg (x : Event d) : time (-x) = -time x := rfl

theorem spatial_add (x y : Event d) : spatial (x + y) = spatial x + spatial y := rfl

theorem spatial_neg (x : Event d) : spatial (-x) = -spatial x := rfl

theorem zero_mem : (0 : Event d) ∈ forwardCone := by
  change ‖spatial (0 : Event d)‖ ≤ time 0
  have h : spatial (0 : Event d) = 0 := rfl
  rw [h, norm_zero]
  exact le_refl _

/-- The forward cone is closed under addition. -/
theorem add_mem {x y : Event d} (hx : x ∈ forwardCone) (hy : y ∈ forwardCone) :
    x + y ∈ forwardCone := by
  change ‖spatial (x + y)‖ ≤ time (x + y)
  rw [spatial_add, time_add]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

theorem minkowskiSquare_neg (x : Event d) : minkowskiSquare (-x) = minkowskiSquare x := by
  unfold minkowskiSquare
  rw [time_neg, spatial_neg, norm_neg, neg_sq]

/-- Forward-cone vectors are never spacelike. -/
theorem cone_nonneg {x : Event d} (hx : x ∈ forwardCone) : 0 ≤ minkowskiSquare x := by
  have hs : 0 ≤ ‖spatial x‖ := norm_nonneg _
  have ht : ‖spatial x‖ ≤ time x := hx
  unfold minkowskiSquare
  rw [sub_nonneg]
  exact pow_le_pow_left₀ hs ht 2

/-! ## Charts -/

variable {n : ℕ}

/-- Integer addresses as real vectors. -/
def real (v : Addr n) : Fin n → ℝ := fun i => (v i : ℝ)

theorem real_add (u v : Addr n) : real (u + v) = real u + real v := by
  funext i
  exact Int.cast_add (u i) (v i)

theorem real_sub (u v : Addr n) : real (u - v) = real u - real v := by
  funext i
  exact Int.cast_sub (u i) (v i)

variable (σ : Subst n) (k : ℕ)

/-- A chart is causal at level `k` when every face step is future-directed
and not spacelike. -/
def Causal (L : (Fin n → ℝ) →ₗ[ℝ] Event d) : Prop :=
  ∀ a, L (real (jump σ k a)) ∈ forwardCone

variable {σ k}

/-- Every forward dependency path lands in the forward cone. -/
theorem path_cone {L : (Fin n → ℝ) →ₗ[ℝ] Event d} (hL : Causal σ k L)
    {x y : Addr n} {r : ℕ} (p : Path σ k x r y) : L (real (y - x)) ∈ forwardCone := by
  induction p with
  | nil =>
    rw [sub_self]
    have h : real (0 : Addr n) = 0 := by
      funext i
      exact Int.cast_zero
    rw [h, map_zero]
    exact zero_mem
  | @step r' z _ a ih =>
    have e : (z + jump σ k a) - x = (z - x) + jump σ k a := by abel
    rw [e, real_add, map_add]
    exact add_mem ih (hL a)

/-- Minkowski-spacelike chart separation forces causal spacelikeness. -/
theorem spacelike_of_minkowski {L : (Fin n → ℝ) →ₗ[ℝ] Event d} (hL : Causal σ k L)
    {x y : Addr n} (h : minkowskiSquare (L (real (y - x))) < 0) : Spacelike σ k x y := by
  constructor
  · rintro ⟨r, p⟩
    exact absurd (cone_nonneg (path_cone hL p)) (not_le.mpr h)
  · rintro ⟨r, p⟩
    have e : L (real (x - y)) = -L (real (y - x)) := by
      rw [← map_neg]
      congr 1
      funext i
      change ((x i - y i : ℤ) : ℝ) = -((y i - x i : ℤ) : ℝ)
      rw [Int.cast_sub, Int.cast_sub, neg_sub]
    have c := cone_nonneg (path_cone hL p)
    rw [e, minkowskiSquare_neg] at c
    exact absurd c (not_le.mpr h)

variable {A : Type*} [Ring A]

/-- Lattice local commutativity: in every local net, observables at
addresses with Minkowski-spacelike chart separation commute. -/
theorem minkowski_commute (N : Net A n) {L : (Fin n → ℝ) →ₗ[ℝ] Event d} (hL : Causal σ k L)
    {x y : Addr n} (h : minkowskiSquare (L (real (y - x))) < 0)
    {φ ψ : A} (hφ : N.loc φ {x}) (hψ : N.loc ψ {y}) : Commute φ ψ :=
  spacelike_sites N (spacelike_of_minkowski hL h) hφ hψ

/-- The same for evolved observables: commutation holds whenever every pair
of points of the two grown supports is Minkowski spacelike in the chart. -/
theorem minkowski_regions (N : Net A n) {L : (Fin n → ℝ) →ₗ[ℝ] Event d} (hL : Causal σ k L)
    {R S : Set (Addr n)}
    (h : ∀ x ∈ R, ∀ y ∈ S, minkowskiSquare (L (real (y - x))) < 0)
    {φ ψ : A} (hφ : N.loc φ R) (hψ : N.loc ψ S) : Commute φ ψ := by
  refine N.commute hφ hψ (Set.disjoint_left.mpr fun z hz hz' => ?_)
  have sp := spacelike_of_minkowski hL (h z hz z hz')
  exact sp.1 ⟨0, Path.nil⟩

/-! ## Operators from D+1 cut geometry -/

noncomputable section

/-- A probe reads the full outgoing hit data and commits the chosen
refinement at its site. An empty continuation gives multiplication alone. -/
structure Insertion (n : ℕ) where
  seed : FaceOracle.Vec n → Bool
  future : List (FaceOracle.Rule n)
  weight : (Fin n → Option (FaceOracle.Hit n)) → ℂ

structure Probe (n : ℕ) extends Insertion n where
  cut : FaceOracle.Cut n

def Insertion.atCut (I : Insertion n) (C : FaceOracle.Cut n) : Probe n := ⟨I,C⟩

abbrev Amplitude (n : ℕ) := FaceOracle.Field n → ℂ

def Probe.out (P : Probe n) (F : FaceOracle.Field n) (x : Addr n) :=
  P.cut.read P.seed P.future F x

def Probe.write (P : Probe n) (x : Addr n) (F : FaceOracle.Field n) :=
  Function.update F x (P.out F x)

def Probe.op (P : Probe n) (x : Addr n) : Module.End ℂ (Amplitude n) where
  toFun f F := P.weight (P.out F x) * f (P.write x F)
  map_add' f g := by funext F; exact mul_add _ _ _
  map_smul' c f := by funext F; exact mul_left_comm _ c _

theorem Probe.remote (P Q : Probe n) {x y : Addr n} (h : ¬ FaceOracle.prior y x)
    (F : FaceOracle.Field n) : P.out (Q.write y F) x = P.out F x := by
  apply FaceOracle.Cut.read_local
  intro z hz
  exact Function.update_of_ne (fun e : z = y => h (e ▸ hz)) _ _

theorem Probe.exchange (P Q : Probe n) {x y : Addr n}
    (xy : ¬ FaceOracle.prior x y) (yx : ¬ FaceOracle.prior y x) (F : FaceOracle.Field n) :
    P.write x (Q.write y F) = Q.write y (P.write x F) := by
  have ne : x ≠ y := fun e => xy (e ▸ fun _ => le_rfl)
  unfold Probe.write
  rw [show P.out (Function.update F y (Q.out F y)) x = P.out F x from P.remote Q yx F,
      show Q.out (Function.update F x (P.out F x)) y = Q.out F y from Q.remote P xy F]
  exact Function.update_comm ne.symm _ _ _

/-- Comparison on arbitrary incoming data, including data changed by other
insertions. The historical evolution only occurs on the verification side. -/
theorem Probe.agrees (P : Probe n) (u : List (FaceOracle.Rule n))
    (h : P.cut.col = (FaceOracle.history P.seed u).1) (x : Addr n)
    (v : Amplitude n) (F : FaceOracle.Field n) :
    P.op x v F = P.weight (FaceOracle.advance P.seed u P.future F x) *
      v (FaceOracle.commitAt P.seed u P.future x F) := by
  have out : P.out F x = FaceOracle.advance P.seed u P.future F x :=
    congrFun (P.cut.read_eq P.seed u P.future h F) x
  have eq : P.write x F = FaceOracle.commitAt P.seed u P.future x F := by
    funext z
    by_cases e : z = x
    · subst z
      simpa only [Probe.write, Function.update_self, FaceOracle.commitAt, if_true] using out
    · simp only [Probe.write, Function.update_of_ne e, FaceOracle.commitAt, if_neg e]
  change P.weight (P.out F x) * v (P.write x F) = _
  rw [out, eq]

theorem Probe.history_value (P : Probe n) (u : List (FaceOracle.Rule n))
    (h : P.cut.col = (FaceOracle.history P.seed u).1) (x : Addr n) :
    P.op x (fun _ => 1) (FaceOracle.history P.seed u).2 =
    P.weight ((FaceOracle.history P.seed (u ++ P.future)).2 x) := by
  rw [P.agrees u h, FaceOracle.advance_history, mul_one]

/-- The input is an on-demand oracle query. Even after a continuation
the result is exactly the hit of the full chronological oracle. -/
theorem Insertion.oracle_value (I : Insertion n) (σ : Subst n) (β : ℝ)
    (hP : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (k : ℕ) (x : Addr n) :
    let u := List.replicate k σ.img
    (I.atCut (FaceOracle.Cut.modes σ β hP det k)).op x (fun _ => 1)
      ((FaceOracle.compile n u).read I.seed) =
      I.weight ((FaceOracle.compile n (u ++ I.future)).read I.seed x) := by
  intro u
  rw [FaceOracle.Cut.modes_eq]
  have e := (I.atCut (FaceOracle.Cut.power σ k)).history_value u
    (FaceOracle.Cut.power_eq σ k I.seed) x
  rw [FaceOracle.history_eq, FaceOracle.history_eq] at e
  exact e

theorem Probe.commute (P Q : Probe n) {x y : Addr n}
    (xy : ¬ FaceOracle.prior x y) (yx : ¬ FaceOracle.prior y x) :
    Commute (P.op x) (Q.op y) := by
  show P.op x * Q.op y = Q.op y * P.op x
  apply LinearMap.ext
  intro f
  funext F
  simp only [Module.End.mul_apply, Probe.op, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Q.remote P xy, P.remote Q yx, P.exchange Q xy yx, mul_left_comm]

/-- Evaluate a test function on an arbitrary finite observation window.
The two windows need not be disjoint. -/
def smear (P : Probe n) (sites : Finset (Addr n)) (place : Addr n → Event d)
    (f : Event d → ℂ) : Module.End ℂ (Amplitude n) :=
  ∑ x ∈ sites, f (place x) • P.op x

theorem smear_commute (P Q : Probe n) (R S : Finset (Addr n))
    (place : Addr n → Event d) (f g : Event d → ℂ)
    (sep : ∀ x ∈ R, f (place x) ≠ 0 → ∀ y ∈ S, g (place y) ≠ 0 →
      ¬ FaceOracle.prior x y ∧ ¬ FaceOracle.prior y x) :
    Commute (smear P R place f) (smear Q S place g) := by
  unfold smear
  apply Commute.sum_left
  intro x hx
  apply Commute.sum_right
  intro y hy
  by_cases hf : f (place x) = 0
  · rw [hf, zero_smul]
    exact Commute.zero_left _
  by_cases hg : g (place y) = 0
  · rw [hg, zero_smul]
    exact Commute.zero_right _
  obtain ⟨xy, yx⟩ := sep x hx hf y hy hg
  exact ((P.commute Q xy yx).smul_left _).smul_right _

private theorem chart_future (origin x y : Addr n) (h : FaceOracle.prior x y) :
    Precedes σ k (chart σ k origin x) (chart σ k origin y) := by
  obtain ⟨r, path⟩ := realize σ k (chart σ k origin x) (y-x) (sub_nonneg.mpr h)
  have eq : chart σ k origin x + (σ.mat ^ k) *ᵥ (y-x) = chart σ k origin y := by
    rw [chart, chart, mulVec_sub, add_assoc, add_sub_cancel]
  rw [eq] at path
  exact ⟨r, path⟩

theorem spacelike_ca {L : (Fin n → ℝ) →ₗ[ℝ] Event d}
    (hL : Causal σ k L) (origin : Addr n) (P Q : Probe n) (R S : Finset (Addr n))
    (f g : Event d → ℂ)
    (sep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, minkowskiSquare (x - y) < 0) :
    let place := fun x => L (real (chart σ k origin x))
    ∀ v : Amplitude n, smear P R place f (smear Q S place g v) =
      smear Q S place g (smear P R place f v) := by
  intro place v
  suffices h : Commute (smear P R place f) (smear Q S place g) from
    DFunLike.congr_fun h.eq v
  apply smear_commute
  intro x _ hx y _ hy
  have neg := sep (place x) (subset_closure hx) (place y) (subset_closure hy)
  have sp : Spacelike σ k (chart σ k origin x) (chart σ k origin y) := by
    apply spacelike_of_minkowski hL
    rw [real_sub, map_sub, ← neg_sub, minkowskiSquare_neg]
    exact neg
  exact ⟨fun h => sp.1 (chart_future origin x y h), fun h => sp.2 (chart_future origin y x h)⟩

end

end Foundations.Substitutions.Evolution.LorentzChart
