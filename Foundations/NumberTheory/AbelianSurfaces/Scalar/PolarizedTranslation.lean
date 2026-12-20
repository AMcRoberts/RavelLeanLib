/- Ravel Project, various models
Realize each polarized Frobenius in finite adelic GSp4 over the rationals.
Its standard matrix is the GL4 translation already acting on cohomology. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GeneralLinearBetti
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface NumberField
open scoped CategoryTheory.MonObj Classical NumberField.AdeleRing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def localValue (q : ℤ_[p]) : 𝔸ᶠ[ℚ] := insert (q • (1 : Four ℤ_[p])) (.inl 0) (.inl 0)

theorem at_localValue (q : ℤ_[p]) : ev (here p) (localValue q) = scalar p q := by
  have h := congrArg (fun M : Four (Loc (here p)) => M (.inl 0) (.inl 0))
    (at_prime (q • (1 : Four ℤ_[p])))
  simpa [localValue] using h

theorem away_localValue (q : ℤ_[p]) (w : Place) (hw : w ≠ here p) :
    ev w (localValue q) = 1 := by
  have h := congrArg (fun M : Four (Loc w) => M (.inl 0) (.inl 0))
    (away (q • (1 : Four ℤ_[p])) w hw)
  simpa [localValue] using h

def liftUnit (q : ℤ_[p]ˣ) : (𝔸ᶠ[ℚ])ˣ :=
  ⟨localValue q.val,localValue (q⁻¹).val,by
    apply IsDedekindDomain.FiniteAdeleRing.ext
    intro w
    change ev w (localValue q.val * localValue (q⁻¹).val) = ev w 1
    rw [map_mul,map_one]
    by_cases hw : w = here p
    · subst w; rw [at_localValue,at_localValue,← map_mul,Units.mul_inv,map_one]
    · rw [away_localValue _ w hw,away_localValue _ w hw,one_mul],by
    apply IsDedekindDomain.FiniteAdeleRing.ext
    intro w
    change ev w (localValue (q⁻¹).val * localValue q.val) = ev w 1
    rw [map_mul,map_one]
    by_cases hw : w = here p
    · subst w; rw [at_localValue,at_localValue,← map_mul,Units.inv_mul,map_one]
    · rw [away_localValue _ w hw,away_localValue _ w hw,one_mul]⟩

theorem read_form {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : Four R) :
    (Mᵀ * Matrix.J (Fin 2) R * M).map φ = (M.map φ)ᵀ * Matrix.J (Fin 2) S * M.map φ := by
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,Matrix.map_J]

theorem read_scalar {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (q : R) :
    (q • Matrix.J (Fin 2) R).map φ = φ q • Matrix.J (Fin 2) S := by
  rw [← Matrix.map_J (Fin 2) φ]
  ext i j; simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

theorem inserted_form (M : Four ℤ_[p]) (q : ℤ_[p])
    (law : Mᵀ * Matrix.J (Fin 2) _ * M = q • Matrix.J (Fin 2) _) :
    (insert M)ᵀ * Matrix.J (Fin 2) _ * insert M = localValue q • Matrix.J (Fin 2) _ := by
  apply four_places
  intro w
  rw [read_form,read_scalar]
  by_cases hw : w = here p
  · subst w
    rw [at_prime,at_localValue,← read_form,law,read_scalar]
  · rw [away M w hw,away_localValue q w hw,transpose_one,Matrix.one_mul,Matrix.mul_one,one_smul]

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis Index ℤ_[p] (Integral A p))

theorem integral_form (g : Galois) (u : ℤ_[p]ˣ)
    (law : (matrixAction b (action A) g)ᵀ * Matrix.J (Fin 2) _ * matrixAction b (action A) g =
      algebraMap ℤ_[p] ℚ_[p] u.val • Matrix.J (Fin 2) _) :
    (integralDual b (action A) g)ᵀ * Matrix.J (Fin 2) _ * integralDual b (action A) g =
      u.val • Matrix.J (Fin 2) _ := by
  rw [← scalar_extension,← read_form,← read_scalar] at law
  apply Matrix.ext
  intro i j
  exact (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]) (congrArg (fun M : Four ℚ_[p] => M i j) law)

variable {F : Type} [Field F] [NumberField F] (bad : Finset (Surface.Place F))
    (v : Away F p bad)

def frobDeck (law : (localMatrix A b (placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
    localMatrix A b (placesFrob F p bad) v = (placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p]) :
    FinitePart ℚ :=
  let g := placesFrob F p bad v
  let u := (cyclotomicCharacter Closure p g.toRingEquiv)⁻¹
  ⟨(act A b g,liftUnit u),by
    have e : algebraMap ℤ_[p] ℚ_[p] u.val = (placesNorm F p bad v : ℚ_[p]) :=
      multiplier_value F p v.val v.property.1
    exact inserted_form _ _ (integral_form A b g u (by rw [e]; exact law))⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
