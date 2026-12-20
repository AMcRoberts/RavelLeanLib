/- Ravel Project, various models
Recover the inverse-transpose Tate readings from geometric snapshots.
The permutation representation is not used as the spin representation. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitMatrices
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceInput
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix CategoryTheory AlgebraicGeometry Betti
open scoped CategoryTheory.MonObj
noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem recover_level {M : Type} [AddCommGroup M]
    (b : Module.Basis I ℤ_[p] (Tate.ModuleAt p M)) (n : ℕ) (x : Tate.ModuleAt p M) :
    x.val n = ∑ i, (PadicInt.toZModPow n (b.repr x i)).val • (b i).val n := by
  have h : Tate.synth b (fun i => b.repr x i) = x := b.sum_repr x
  exact (congrArg (fun y : Tate.ModuleAt p M => y.val n) h.symm).trans (Tate.synth_level _ _ _)

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis I ℤ_[p] (Integral A p))

def dualAt (n : ℕ) (g : Galois) :=
  (integralDual b (action A) g).map (PadicInt.toZModPow n)

theorem snapshot_iff_dual (n : ℕ) (g h : Galois) :
    snapshot A b n g⁻¹ = snapshot A b n h⁻¹ ↔ dualAt A b n g = dualAt A b n h := by
  have read (u : Galois) (i j : I) :
      dualAt A b n u i j =
        PadicInt.toZModPow n (b.repr (integralAction A p u⁻¹ (b i)) j) := by
    change PadicInt.toZModPow n (LinearMap.toMatrix b b (integralAction A p u⁻¹) j i) = _
    rw [LinearMap.toMatrix_apply]
  constructor
  · intro e
    ext i j
    rw [read,read]
    exact coord_eq b n _ _ (congrFun e i) j
  · intro e
    funext i
    change (integralAction A p g⁻¹ (b i)).val n = (integralAction A p h⁻¹ (b i)).val n
    rw [recover_level b n,recover_level b n]
    simp_rw [← read,e]

def orbitReading (n : ℕ) (y : Stage A b n) :=
  dualAt A b n y.property.choose⁻¹

theorem read_snapshot (n : ℕ) (g : Galois) (y : Stage A b n)
    (h : snapshot A b n g⁻¹ = y.val) : orbitReading A b n y = dualAt A b n g := by
  apply (snapshot_iff_dual A b n _ g).mp
  rw [inv_inv,y.property.choose_spec,h]

/-- One element of the absolute Galois group simultaneously represents all
the dual readings. No density of Frobenius samples is used. -/
theorem realize_readings (y : ∀ n, Stage A b n)
    (coherent : ∀ n, down A b n (y (n+1)) = y n) :
    ∃ g : Galois, ∀ n, orbitReading A b n (y n) = dualAt A b n g := by
  obtain ⟨g,hg⟩ := realize_orbit A b y coherent
  exact ⟨g⁻¹,fun n => read_snapshot A b n _ _ (by rw [inv_inv,hg])⟩

theorem geometric_polynomial (g : Galois) (y : ∀ n, Stage A b n)
    (hy : ∀ n, snapshot A b n g⁻¹ = (y n).val) :
    ∃! P : Polynomial ℤ_[p], ∀ n, P.map (PadicInt.toZModPow n) =
      (orbitReading A b n (y n)).charpoly := by
  refine ⟨(integralDual b (action A) g).charpoly,?_,?_⟩
  · intro n
    rw [read_snapshot A b n g _ (hy n),dualAt,Matrix.charpoly_map]
  · intro Q hQ
    ext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [← Polynomial.coeff_map,← Polynomial.coeff_map,hQ,
      read_snapshot A b n g _ (hy n),dualAt,Matrix.charpoly_map]

variable {F : Type} [Field F] [NumberField F]

def frobStage (v : Place F) (n : ℕ) : Stage A b n :=
  ⟨_,(chosenFrob F v)⁻¹,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem frobStage_down (v : Place F) (n : ℕ) :
    down A b n (frobStage A b v (n+1)) = frobStage A b v n :=
  Subtype.ext (funext (snapshot_down A b n _))

theorem frob_characteristic (v : Place F) :
    ∃! P : Polynomial ℤ_[p], ∀ n, P.map (PadicInt.toZModPow n) =
      (orbitReading A b n (frobStage A b v n)).charpoly :=
  geometric_polynomial A b (chosenFrob F v) _ (fun _ => rfl)

/-- The common integral polynomial of the geometric snapshots is the
local degree-four spin polynomial after extending coefficients. -/
theorem spin_from_orbit (d : FirstLevel A p) (bad : Finset (Place F))
    (v : Away F p bad)
    (law : (localMatrix A d.basis (placesFrob F p bad) v)ᵀ *
      Matrix.J (Fin 2) ℚ_[p] * localMatrix A d.basis (placesFrob F p bad) v =
      (placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p]) :
    let c := readings A d.basis (placesFrob F p bad) (placesNorm F p bad) (coefficientEmbedding p)
    ∃! P : Polynomial ℤ_[p],
      (∀ n, P.map (PadicInt.toZModPow n) =
        (orbitReading A d.basis n (frobStage A d.basis v.val n)).charpoly) ∧
      ∀ z : ℂ, fullSpin (placesNorm F p bad v : ℂ) (c (v,0)) (c (v,1)) (c (v,2)) z =
        ((P.map (algebraMap ℤ_[p] ℚ_[p])).map (coefficientEmbedding p)).eval z := by
  let g := chosenFrob F v.val
  let P := (integralDual d.basis (action A) g).charpoly
  have hp (n) : P.map (PadicInt.toZModPow n) =
      (orbitReading A d.basis n (frobStage A d.basis v.val n)).charpoly := by
    rw [read_snapshot A d.basis n g _ rfl,dualAt,Matrix.charpoly_map]
  refine ⟨P,⟨hp,?_⟩,fun _ h => (frob_characteristic A d.basis v.val).unique h.1 hp⟩
  intro z
  have e : P.map (algebraMap ℤ_[p] ℚ_[p]) =
      (localMatrix A d.basis (placesFrob F p bad) v).charpoly := by
    unfold P
    rw [← Matrix.charpoly_map,scalar_extension]
    rfl
  rw [e]
  exact spin_at A d.basis _ _ _ v (positive F p bad v) law z
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
