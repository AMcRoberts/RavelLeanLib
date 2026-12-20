/- Ravel Project, various models
The four simultaneous polynomial-normalized shifts, constructed from the
same Tate frames as the geometric orbit diagrams. No roots, auxiliary
matching tuple, or precomputed eigenfunctions are inputs. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SpectrumChange
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SpinRestriction
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix CategoryTheory AlgebraicGeometry Betti Polynomial
open scoped CategoryTheory.MonObj
noncomputable section
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))

def integralFactor (w : Away F p bad) : Polynomial ℤ_[p] :=
  (integralDual b (action A) (placesFrob F p bad w)).charpoly

def finiteFactor (n : ℕ) (w : Away F p bad) : Polynomial (ZMod (p^n)) :=
  (orbitReading A b n (frobStage A b w.val n)).charpoly

theorem factor_reduction (n : ℕ) (w : Away F p bad) :
    (integralFactor A b bad w).map (PadicInt.toZModPow n) = finiteFactor A b bad n w := by
  unfold finiteFactor integralFactor
  rw [read_snapshot A b n (placesFrob F p bad w) _ rfl,dualAt,Matrix.charpoly_map]

def spinFactor (w : Away F p bad) : Polynomial ℂ :=
  (localMatrix A b (placesFrob F p bad) w).charpoly.map (coefficientEmbedding p)

def complexRead (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℂ :=
  (coefficientEmbedding p).comp (algebraMap ℤ_[p] ℚ_[p])

theorem factor_complex (w : Away F p bad) :
    (integralFactor A b bad w).map (complexRead p) = spinFactor A b bad w := by
  unfold integralFactor complexRead spinFactor localMatrix
  rw [← Polynomial.map_map,← Matrix.charpoly_map,scalar_extension]

theorem spectrum_unique :
    ∃! W : Radial.Profile (Away F p bad) → ℤ_[p],
      ∀ n x, PadicInt.toZModPow n (W x) = Radial.system (finiteFactor A b bad n) x := by
  let W := Radial.system (integralFactor A b bad)
  have h (n) (x) : PadicInt.toZModPow n (W x) = Radial.system (finiteFactor A b bad n) x := by
    unfold W
    rw [Radial.system_change]
    simp_rw [factor_reduction]
  refine ⟨W,h,?_⟩
  intro V e
  funext x
  exact PadicInt.ext_of_toZModPow.mp fun n => (e n x).trans (h n x).symm

theorem spectrum_complex (x : Radial.Profile (Away F p bad)) :
    complexRead p (Radial.system (integralFactor A b bad) x) =
      Radial.system (spinFactor A b bad) x := by
  rw [Radial.system_change]
  simp_rw [factor_complex]

theorem spectrum_finite (n : ℕ) (w : Away F p bad) (r : ℕ) (hr : r ≤ 4) :
    Radial.operator w r (Radial.system (finiteFactor A b bad n)) =
      ((-1 : ZMod (p^n))^r * (finiteFactor A b bad n w).coeff (4-r)) •
        Radial.system (finiteFactor A b bad n) := by
  have e := Radial.specialized_eigen (PadicInt.toZModPow n)
    (fun w => integralDual b (action A) (placesFrob F p bad w)) w r hr
  rw [show finiteFactor A b bad n = (fun u => (integralFactor A b bad u).map (PadicInt.toZModPow n)) from
    funext fun u => (factor_reduction A b bad n u).symm]
  exact e

theorem spectrum_spin (w : Away F p bad) (r : ℕ) (hr : r ≤ 4) :
    Radial.operator w r (Radial.system (spinFactor A b bad)) =
      ((-1 : ℂ)^r * (spinFactor A b bad w).coeff (4-r)) • Radial.system (spinFactor A b bad) :=
  Radial.specialized_eigen (coefficientEmbedding p) (localMatrix A b (placesFrob F p bad)) w r hr

def spectralReturn : Prop :=
  let c := readings A b (placesFrob F p bad) (placesNorm F p bad) (coefficientEmbedding p)
  ∃ P : Away F p bad → Polynomial ℂ,
    (∀ w z, (P w).eval z = fullSpin (placesNorm F p bad w : ℂ) (c (w,0)) (c (w,1)) (c (w,2)) z) ∧
    Radial.system P 0 = 1 ∧
    (∀ x, complexRead p (Radial.system (integralFactor A b bad) x) = Radial.system P x) ∧
    ∀ w r, r ≤ 4 → Radial.operator w r (Radial.system P) =
      ((-1 : ℂ)^r * (P w).coeff (4-r)) • Radial.system P

theorem spectral_return
    (law : ∀ w : Away F p bad, (localMatrix A b (placesFrob F p bad) w)ᵀ *
      Matrix.J (Fin 2) ℚ_[p] * localMatrix A b (placesFrob F p bad) w =
      (placesNorm F p bad w : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p]) :
    spectralReturn A b bad := by
  refine ⟨spinFactor A b bad,?_,Radial.system_unit _,spectrum_complex A b bad,spectrum_spin A b bad⟩
  intro w z
  exact (spin_at A b _ _ _ w (positive F p bad w) (law w) z).symm

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
