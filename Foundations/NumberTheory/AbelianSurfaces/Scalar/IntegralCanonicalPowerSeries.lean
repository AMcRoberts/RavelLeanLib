/- Ravel Project, various models
**Power series over a complete discrete valuation ring form a UFD, hence are integrally closed.**

* `uniformizer_dvd_of_map_residue`, `uniformizer_prime`: a uniformizer `ϖ` divides every power
  series with vanishing reduction, and is prime in `A⟦X⟧` (`(A/ϖ)⟦X⟧` is a domain).
* `isUnit_of_dvd_distinguished`: a polynomial factor of a distinguished polynomial with unit
  constant term is a unit.
* `prime_of_irreducible_map_ne`: an irreducible power series with nonzero reduction is prime
  (Weierstrass preparation `g = f h`, `f` irreducible hence prime in the UFD `A[X]`, and
  `A⟦X⟧ ⧸ (g) ≃ A[X] ⧸ (f)`).
* `powerSeries_ufd`, `powerSeries_isIntegrallyClosed`.
* `powerSeries_descend`: an `F⟦X⟧`-element integral over `A⟦X⟧` with `b x = a`, `b ≠ 0`, lies in
  `A⟦X⟧`.
* `adicCompletionIntegers_isAdicComplete`: completed local integers of a Dedekind domain are
  adically complete (`m^n` is the valuation ball of `ϖ^n`, closed in the complete field).
* `coeff_mem_of_powerSeries_integral`: over a Dedekind domain `R ⊆ K`, such an `x ∈ K⟦X⟧` has all
  coefficients in `R` (descent at every completion).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalStalk
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section

section PowerSeriesUFD
open PowerSeries IsLocalRing
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

/-- **A uniformizer divides every power series with vanishing reduction.** -/
theorem uniformizer_dvd_of_map_residue {ϖ : A} (hϖ : Irreducible ϖ) {g : A⟦X⟧}
    (hg : g.map (residue A) = 0) : (C ϖ : A⟦X⟧) ∣ g := by
  have hc : ∀ n, ∃ b, coeff n g = ϖ * b := fun n => by
    have h1 : coeff n g ∈ maximalIdeal A := by
      have := congrArg (coeff n) hg
      rwa [coeff_map, map_zero, residue_eq_zero_iff] at this
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at h1
    obtain ⟨b, hb⟩ := h1
    exact ⟨b, by rw [← hb, mul_comm]⟩
  choose b hb using hc
  refine ⟨mk b, ext fun n => ?_⟩
  rw [coeff_C_mul, coeff_mk, hb]

/-- **A uniformizer is prime in `A⟦X⟧`.** -/
theorem uniformizer_prime {ϖ : A} (hϖ : Irreducible ϖ) : Prime (C ϖ : A⟦X⟧) := by
  have hres : (C ϖ : A⟦X⟧).map (residue A) = 0 := by
    rw [map_C, (residue_eq_zero_iff ϖ).mpr ((mem_maximalIdeal ϖ).mpr hϖ.not_isUnit), map_zero]
  refine ⟨fun h => hϖ.ne_zero (C_injective (by rw [h, map_zero])), fun h => hϖ.not_isUnit ?_,
    fun a b hab => ?_⟩
  · have := (isUnit_iff_constantCoeff (φ := (C ϖ : A⟦X⟧))).mp h
    rwa [constantCoeff_C] at this
  · obtain ⟨c, hc⟩ := hab
    have h0 : (a * b).map (residue A) = 0 := by rw [hc, map_mul, hres, zero_mul]
    rw [map_mul, mul_eq_zero] at h0
    exact h0.imp (uniformizer_dvd_of_map_residue hϖ) (uniformizer_dvd_of_map_residue hϖ)

/-- **A factor with unit constant term of a distinguished polynomial is a unit.** -/
theorem isUnit_of_dvd_distinguished {f a b : Polynomial A}
    (hf : f.IsDistinguishedAt (maximalIdeal A)) (hab : f = a * b) (ha : IsUnit (a.coeff 0)) :
    IsUnit a := by
  have hlc : IsUnit a.leadingCoeff := by
    have h1 : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hf.monic.leadingCoeff]
    exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩
  have hmap : a.map (residue A) * b.map (residue A) = Polynomial.X ^ f.natDegree := by
    rw [← Polynomial.map_mul, ← hab]
    exact hf.map_eq_X_pow
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).mp (Dvd.intro _ hmap)
  have hi0 : i = 0 := by
    by_contra hne
    have hc : (a.map (residue A)).coeff 0 = 0 :=
      Polynomial.X_dvd_iff.mp ((dvd_pow_self _ hne).trans hi.symm.dvd)
    rw [Polynomial.coeff_map, residue_eq_zero_iff, mem_maximalIdeal] at hc
    exact hc ha
  subst hi0
  have hdeg : a.natDegree = 0 := by
    rw [← Polynomial.natDegree_map_of_leadingCoeff_ne_zero (residue A)
      (by rw [ne_eq, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]; exact hlc)]
    rw [pow_zero] at hi
    exact Polynomial.natDegree_eq_zero_of_isUnit (hi.isUnit_iff.mpr isUnit_one)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  exact Polynomial.isUnit_C.mpr ha

variable [IsAdicComplete (maximalIdeal A) A]

/-- **Irreducible power series with nonzero reduction are prime.** -/
theorem prime_of_irreducible_map_ne {g : A⟦X⟧} (hg : Irreducible g)
    (hr : g.map (residue A) ≠ 0) : Prime g := by
  obtain ⟨f, h, H⟩ := g.exists_isWeierstrassFactorization hr
  have hfirr : Irreducible f := by
    refine ⟨fun hu => hg.not_isUnit ?_, fun a b hab => ?_⟩
    · rw [H.eq_mul]
      exact (hu.map (Polynomial.coeToPowerSeries.ringHom (R := A))).mul H.isUnit
    · have hgab : g = (a : A⟦X⟧) * ((b : A⟦X⟧) * h) := by
        rw [H.eq_mul, hab, Polynomial.coe_mul, mul_assoc]
      rcases hg.isUnit_or_isUnit hgab with ha | hb
      · left
        refine isUnit_of_dvd_distinguished H.isDistinguishedAt hab ?_
        rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
          Polynomial.coeff_coe] at ha
        exact ha
      · right
        have hb' : IsUnit (b : A⟦X⟧) := isUnit_of_mul_isUnit_left hb
        refine isUnit_of_dvd_distinguished H.isDistinguishedAt (by rw [hab, mul_comm]) ?_
        rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
          Polynomial.coeff_coe] at hb'
        exact hb'
  have hfp : Prime f := hfirr.prime
  have hdom : IsDomain (Polynomial A ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hfp.ne_zero).mpr hfp)
  have : IsDomain (A⟦X⟧ ⧸ Ideal.span {g}) :=
    H.algEquivQuotient.symm.toMulEquiv.isDomain
  rw [← Ideal.span_singleton_prime hg.ne_zero, ← Ideal.Quotient.isDomain_iff_prime]
  infer_instance

/-- **Every irreducible power series is prime.** -/
theorem powerSeries_irreducible_prime {g : A⟦X⟧} (hg : Irreducible g) : Prime g := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  by_cases hr : g.map (residue A) = 0
  · obtain ⟨c, hc⟩ := uniformizer_dvd_of_map_residue hϖ hr
    rcases hg.isUnit_or_isUnit hc with h1 | h1
    · exact absurd h1 (uniformizer_prime hϖ).not_isUnit
    · exact (show Associated (C ϖ) g from ⟨h1.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩).prime
        (uniformizer_prime hϖ)
  · exact prime_of_irreducible_map_ne hg hr

/-- **`A⟦X⟧` is a UFD** over a complete discrete valuation ring. -/
theorem powerSeries_ufd : UniqueFactorizationMonoid A⟦X⟧ :=
  { (IsNoetherianRing.wfDvdMonoid : WfDvdMonoid A⟦X⟧) with
    irreducible_iff_prime := ⟨powerSeries_irreducible_prime, Prime.irreducible⟩ }

/-- **`A⟦X⟧` is integrally closed** over a complete discrete valuation ring. -/
theorem powerSeries_isIntegrallyClosed : IsIntegrallyClosed A⟦X⟧ := by
  have := powerSeries_ufd (A := A)
  infer_instance

end PowerSeriesUFD

/-- **Descent of power series through integral closedness.** Over a complete DVR `A ⊆ F`, an
element `x ∈ F⟦X⟧` integral over `A⟦X⟧` with `b x = a` for `a, b ∈ A⟦X⟧`, `b ≠ 0`, comes from
`A⟦X⟧`. -/
theorem powerSeries_descend {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Field F] [Algebra A F]
    (hinj : Function.Injective (algebraMap A F)) {x : PowerSeries F} {a b : PowerSeries A}
    (hb : b ≠ 0) (hab : b.map (algebraMap A F) * x = a.map (algebraMap A F))
    {P : Polynomial (PowerSeries A)} (hP : P.Monic)
    (hPx : P.eval₂ (PowerSeries.map (algebraMap A F)) x = 0) :
    ∃ y : PowerSeries A, y.map (algebraMap A F) = x := by
  have := powerSeries_isIntegrallyClosed (A := A)
  set φ := PowerSeries.map (algebraMap A F)
  have hφ : Function.Injective φ := fun u w h => PowerSeries.ext fun n => hinj (by
    simpa [φ] using congrArg (PowerSeries.coeff n) h)
  have hQ : (P.scaleRoots b).eval a = 0 := by
    apply hφ
    rw [map_zero, ← Polynomial.eval₂_at_apply]
    rw [show φ a = φ b * x from hab.symm]
    exact Polynomial.scaleRoots_eval₂_eq_zero φ hPx
  have hb' : b ∈ nonZeroDivisors (PowerSeries A) := mem_nonZeroDivisors_of_ne_zero hb
  set z : FractionRing (PowerSeries A) := IsLocalization.mk' _ a ⟨b, hb'⟩
  have h1 : algebraMap (PowerSeries A) (FractionRing (PowerSeries A)) b * z =
      algebraMap _ _ a := IsLocalization.mk'_spec' (FractionRing (PowerSeries A)) a ⟨b, hb'⟩
  have hz : IsIntegral (PowerSeries A) z := by
    refine ⟨P, hP, ?_⟩
    have h2 := Polynomial.scaleRoots_eval₂_mul (p := P)
      (algebraMap (PowerSeries A) (FractionRing (PowerSeries A))) z b
    rw [h1, Polynomial.eval₂_at_apply, hQ, map_zero] at h2
    have hfb : algebraMap (PowerSeries A) (FractionRing (PowerSeries A)) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb'
    exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero _ hfb)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  refine ⟨y, ?_⟩
  have hay : a = b * y := by
    apply IsFractionRing.injective (PowerSeries A) (FractionRing (PowerSeries A))
    rw [map_mul, hy, h1]
  have hφb : φ b ≠ 0 := fun h => hb (hφ (h.trans (map_zero φ).symm))
  apply mul_left_cancel₀ hφb
  rw [← map_mul, ← hay]
  exact hab.symm


section AdicComplete
open IsDedekindDomain IsLocalRing Topology
open scoped WithZero
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem adicInt_mem_pow_iff {ϖ : v.adicCompletionIntegers K} (hϖ : Irreducible ϖ) (n : ℕ)
    (x : v.adicCompletionIntegers K) :
    x ∈ maximalIdeal (v.adicCompletionIntegers K) ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ Valued.v (ϖ : v.adicCompletion K) ^ n := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : Valued.v (c : v.adicCompletion K) ≤ 1 := c.2
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    exact mul_le_of_le_one_right' hc
  · intro h
    have hϖ0 : (ϖ : v.adicCompletion K) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    refine ⟨⟨(x : v.adicCompletion K) / (ϖ : v.adicCompletion K) ^ n, ?_⟩, ?_⟩
    · show Valued.v ((x : v.adicCompletion K) / (ϖ : v.adicCompletion K) ^ n) ≤ 1
      rw [map_div₀, map_pow]
      exact div_le_one_of_le₀ h zero_le
    · apply Subtype.ext
      rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      field_simp


instance adicInt_topRing : IsTopologicalRing (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsTopologicalRing (v.adicCompletionIntegers K).toSubring)
instance adicInt_unifGroup : IsUniformAddGroup (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsUniformAddGroup (v.adicCompletionIntegers K).toSubring.toAddSubgroup)

theorem adicInt_uniformizer_lt_one {ϖ : v.adicCompletionIntegers K} (hϖ : Irreducible ϖ) :
    Valued.v (ϖ : v.adicCompletion K) < 1 := by
  have hϖ0 : (ϖ : v.adicCompletion K) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hle : Valued.v (ϖ : v.adicCompletion K) ≤ 1 := ϖ.2
  refine lt_of_le_of_ne hle fun heq => hϖ.not_isUnit ?_
  have hinv : (ϖ : v.adicCompletion K)⁻¹ ∈ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, heq, inv_one]
  exact ⟨⟨ϖ, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hϖ0), Subtype.ext (inv_mul_cancel₀ hϖ0)⟩, rfl⟩

theorem adicInt_isAdic : IsAdic (maximalIdeal (v.adicCompletionIntegers K)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hϖ0 : (ϖ : v.adicCompletion K) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hset : ∀ n, ((maximalIdeal (v.adicCompletionIntegers K) ^ n : Ideal _) :
      Set (v.adicCompletionIntegers K)) = Subtype.val ⁻¹' {y : v.adicCompletion K |
        Valued.v.restrict y ≤ Valued.v.restrict ((ϖ : v.adicCompletion K) ^ n)} := by
    intro n
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [Valuation.restrict_le_iff, map_pow]
    exact adicInt_mem_pow_iff v hϖ n x
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [hset]
    refine (Valued.isOpen_closedBall _ ?_).preimage continuous_subtype_val
    exact (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hϖ0)
  · rw [mem_nhds_subtype] at hs
    obtain ⟨u, hu, hus⟩ := hs
    rw [ZeroMemClass.coe_zero] at hu
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hu
    have hemb : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
      (γ.isUnit.map MonoidWithZeroHom.ValueGroup₀.embedding).ne_zero
    obtain ⟨n, hn⟩ := exists_pow_lt₀ (adicInt_uniformizer_lt_one v hϖ) (Units.mk0 _ hemb)
    refine ⟨n, fun x hx => hus (hγ ?_)⟩
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt ((adicInt_mem_pow_iff v hϖ n x).mp hx) hn

/-- **The completed local integers of a Dedekind domain are adically complete.** -/
theorem adicCompletionIntegers_isAdicComplete :
    IsAdicComplete (maximalIdeal (v.adicCompletionIntegers K)) (v.adicCompletionIntegers K) := by
  rw [(adicInt_isAdic v).isAdicComplete_iff]
  refine ⟨?_, inferInstance⟩
  exact (show IsClosed (v.adicCompletionIntegers K : Set (v.adicCompletion K)) from
    Valued.isClosed_integer _).completeSpace_coe

end AdicComplete

section GlobalDescent
open IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Integral power series with a nonzero integral denominator have integral coefficients**:
`x ∈ K⟦X⟧` integral over `R⟦X⟧` with `b x = a`, `a, b ∈ R⟦X⟧`, `b ≠ 0`, has coefficients in `R`
(`powerSeries_descend` at every completion, then `mem_integers_of_valuation_le_one`). -/
theorem coeff_mem_of_powerSeries_integral {x : PowerSeries K} {a b : PowerSeries R} (hb : b ≠ 0)
    (hab : b.map (algebraMap R K) * x = a.map (algebraMap R K))
    {P : Polynomial (PowerSeries R)} (hP : P.Monic)
    (hPx : P.eval₂ (PowerSeries.map (algebraMap R K)) x = 0) (n : ℕ) :
    PowerSeries.coeff n x ∈ (algebraMap R K).range := by
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro v
  rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have := adicCompletionIntegers_isAdicComplete (K := K) v
  have hsq : ∀ r : R, algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (algebraMap R (v.adicCompletionIntegers K) r) =
        algebraMap K (v.adicCompletion K) (algebraMap R K r) := fun r => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hRA : Function.Injective (algebraMap R (v.adicCompletionIntegers K)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hAF : Function.Injective (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) :=
    FaithfulSMul.algebraMap_injective _ _
  let φ := PowerSeries.map (algebraMap R (v.adicCompletionIntegers K))
  let ψ := PowerSeries.map (algebraMap K (v.adicCompletion K))
  have hcomm : (PowerSeries.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))).comp φ =
      ψ.comp (PowerSeries.map (algebraMap R K)) :=
    RingHom.ext fun u => PowerSeries.ext fun m => by simp [φ, ψ, PowerSeries.coeff_map, hsq]
  have hb' : φ b ≠ 0 := fun h => hb (PowerSeries.ext fun m => hRA (by
    simpa [φ] using congrArg (PowerSeries.coeff m) h))
  have hab' : (φ b).map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) * ψ x =
      (φ a).map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) := by
    rw [show (φ b).map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) =
        ψ (b.map (algebraMap R K)) from RingHom.congr_fun hcomm b,
      show (φ a).map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) =
        ψ (a.map (algebraMap R K)) from RingHom.congr_fun hcomm a, ← map_mul, hab]
  have hPx' : (P.map φ).eval₂ (PowerSeries.map (algebraMap (v.adicCompletionIntegers K)
      (v.adicCompletion K))) (ψ x) = 0 := by
    rw [Polynomial.eval₂_map, hcomm, ← Polynomial.hom_eval₂, hPx, map_zero]
  obtain ⟨y, hy⟩ := powerSeries_descend hAF hb' hab' (hP.map φ) hPx'
  have h := congrArg (PowerSeries.coeff n) hy
  simp only [PowerSeries.coeff_map, ψ, HeightOneSpectrum.algebraMap_adicCompletion,
    Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [← h]
  exact (PowerSeries.coeff n y).2

end GlobalDescent

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
