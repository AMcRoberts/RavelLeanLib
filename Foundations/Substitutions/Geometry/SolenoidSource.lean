import Foundations.Substitutions.Geometry.CompactModelBridge
import Foundations.Spectral.SolenoidCarrySurjective
import Foundations.Substitutions.Geometry.MultipleTiling

/-! # Solenoid sources for a self-replicating tiling

A *solenoid presentation* of the compact model `(T × ℝ)/g(Q)` by an integer matrix `A` and
finitely many distinct primes consists of continuous real and local homomorphisms into `T × ℝ`
such that the diagonal images of `A`-adically rational vectors are return vectors and the images
together with the return lattice generate.  Then the carry map `Solenoid A → CompactModel` is a
continuous surjective homomorphism, so:

* **exact part**: at every point whose image is good, the tile set is a tiling all of whose
  finite runs are legal, and translation along an eigendirection moves the tile set exactly;
* **null part**: the set of points whose image is not good is Haar-null.

The matrix, the eigendirection, the primes and the embeddings are parameters. -/
namespace Foundations.Substitutions.Geometry
open MeasureTheory Foundations Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral Foundations.Spectral.CompanionSolenoid Foundations.Spectral.BetaPrimary

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

section good
variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]

/-- Good points of the compact model carry a tiling whose finite runs are legal. -/
theorem goodModel_tiling_and_legal (P : S.Presentation) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    {ω : S.CompactModel} (hω : S.GoodModel ω) :
    (∀ h : ℝ, ∃ r ∈ S.compactTileSet ω, h ∈ S.tileInterval r) ∧
    (∀ r ∈ S.compactTileSet ω, ∀ r' ∈ S.compactTileSet ω, r ≠ r' →
      Disjoint (S.tileInterval r) (S.tileInterval r')) ∧
    ∀ (I : S.IndexedRun (S.compactTileSet ω)) (i : ℤ) (n : ℕ),
      P.Legal ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) := by
  induction ω using QuotientAddGroup.induction_on with
  | H y => exact S.good_tiling_and_legal P hdeg hω

end good

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (Pr : Fin m → ℕ) [∀ i, Fact (Pr i).Prime]

/-- A presentation of the compact model by the solenoid of `A` at the primes `Pr`. -/
structure SolenoidPresentation where
  real : (Fin n → ℝ) →+ T × ℝ
  loc : (i : Fin m) → Prim (Pr i) A →+ T × ℝ
  integral : ∀ v : Fin n → ℤ,
    real (rv v) + ∑ i, loc i (BetaPrimary.mk (Pr i) A (intVec (Pr i) v)) ∈ S.returnLattice
  real_continuous : Continuous real
  loc_continuous : ∀ i, Continuous (loc i)
  det_ne : A.det ≠ 0
  primes_injective : Function.Injective Pr
  rational : (CarryTarget.mk real loc S.returnLattice integral).RationalCompatible det_ne
  generates : (CarryTarget.mk real loc S.returnLattice integral).Generates

namespace SolenoidPresentation
variable {S A Pr} (R : S.SolenoidPresentation A Pr)

/-- The carry target. -/
abbrev target : CarryTarget A Pr (T × ℝ) := ⟨R.real, R.loc, S.returnLattice, R.integral⟩

/-- The carry map onto the compact model. -/
noncomputable def ρ : Solenoid A →+ S.CompactModel := R.target.carryHom

theorem ρ_continuous : Continuous R.ρ :=
  R.target.carry_continuous R.real_continuous R.loc_continuous

theorem ρ_surjective : Function.Surjective R.ρ :=
  R.target.carry_surjective R.real_continuous R.loc_continuous R.det_ne R.primes_injective
    R.rational R.generates

/-- **Exact flow equivariance** along an eigendirection whose real image is pure time. -/
theorem ρ_shift (D : Direction A) (c : ℝ) (hdir : ∀ t : ℝ, R.real (t • D.vector) = (0, c * t))
    (t : ℝ) (x : Solenoid A) : R.ρ (shift A D t x) = S.modelFlow.act (c * t) (R.ρ x) := by
  change R.target.carry (shift A D t x) = _
  rw [R.target.carry_shift D t x, hdir, add_comm]
  rfl

/-- The tile set moves exactly with the flow, at every point. -/
theorem tileSet_shift (D : Direction A) (c : ℝ)
    (hdir : ∀ t : ℝ, R.real (t • D.vector) = (0, c * t)) (t : ℝ) (x : Solenoid A) :
    S.compactTileSet (R.ρ (shift A D t x)) =
      (fun r : ℝ × B => (r.1 + c * t, r.2)) '' S.compactTileSet (R.ρ x) := by
  rw [R.ρ_shift D c hdir, S.compactTileSet_flow]

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  (μ : Measure T) [μ.IsAddHaarMeasure]

/-- **Null part**: Haar-almost every solenoid point maps to a good point. -/
theorem ae_good (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0) :
    ∀ᵐ x ∂haar A, S.GoodModel (R.ρ x) :=
  S.ae_good_of_source μ (haar A) R.ρ R.ρ_continuous R.ρ_surjective hdeg hinter

/-- **Exact part plus null part**: almost every solenoid point realizes a tiling whose finite
runs are legal, and it does so because its image is good. -/
theorem ae_tiling_and_legal (P : S.Presentation) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0) :
    ∀ᵐ x ∂haar A,
      (∀ h : ℝ, ∃ r ∈ S.compactTileSet (R.ρ x), h ∈ S.tileInterval r) ∧
      (∀ r ∈ S.compactTileSet (R.ρ x), ∀ r' ∈ S.compactTileSet (R.ρ x), r ≠ r' →
        Disjoint (S.tileInterval r) (S.tileInterval r')) ∧
      ∀ (I : S.IndexedRun (S.compactTileSet (R.ρ x))) (i : ℤ) (n : ℕ),
        P.Legal ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) := by
  filter_upwards [R.ae_good μ hdeg hinter] with x hx
  exact S.goodModel_tiling_and_legal P hdeg hx

/-- **Exact part plus null part from multiplicity one alone.**  With a presentation, dense
`γ(Q)` and generic covering degree one, almost every solenoid point realizes a tiling whose finite
runs are legal: the hypotheses `hdeg` and `hinter` are derived, not assumed. -/
theorem ae_tiling_and_legal_of_generic_one (P : S.Presentation)
    (hdense : Dense (Set.range S.γ)) (hgen : S.genericDegree = 1) :
    ∀ᵐ x ∂haar A,
      (∀ h : ℝ, ∃ r ∈ S.compactTileSet (R.ρ x), h ∈ S.tileInterval r) ∧
      (∀ r ∈ S.compactTileSet (R.ρ x), ∀ r' ∈ S.compactTileSet (R.ρ x), r ≠ r' →
        Disjoint (S.tileInterval r) (S.tileInterval r')) ∧
      ∀ (I : S.IndexedRun (S.compactTileSet (R.ρ x))) (i : ℤ) (n : ℕ),
        P.Legal ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) := by
  obtain ⟨μ, hμ, -⟩ := S.exists_haar_data
  exact R.ae_tiling_and_legal μ P (S.degree_one_off_of_generic hgen)
    (S.overlap_null_of_generic_one P hdense hgen μ)

end measure

end SolenoidPresentation

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry

#print axioms Foundations.Substitutions.Geometry.SelfReplicatingTiling.SolenoidPresentation.ae_tiling_and_legal
#print axioms Foundations.Substitutions.Geometry.SelfReplicatingTiling.SolenoidPresentation.tileSet_shift
#print axioms Foundations.Substitutions.Geometry.SelfReplicatingTiling.SolenoidPresentation.ae_tiling_and_legal_of_generic_one
