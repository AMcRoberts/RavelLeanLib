import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceReduction
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceATG
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelCentralAction

/-! The central action at the original level and its good residue places. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.MultiPrime ATG
open NumberField Matrix
open scoped Classical
noncomputable section
attribute [local instance] MultiPrime.finiteCosets PointCounts.sheets

variable (t : ℕ → GroupAt) (N : ℕ)
open Central
theorem central_translation (v : Surface.Place ℚ) (f : sections (level t N)) (g : Global ℚ) :
    adelic (level t N) f (g * (1, scalar (localUniformizer ℚ v))) =
      ((Surface.cardinal ℚ v : ℂ)^2)⁻¹ * adelic (level t N) f g := by
  obtain ⟨a,u,hu,eq⟩ := signed_prime v
  have k : scalar u ∈ level t N := by
    apply (translationLevel_iff (move t N) _).mpr
    refine ⟨scalar_level u hu,?_⟩
    intro i
    rw [mul_assoc,Central.scalar_comm,inv_mul_cancel_left]
    exact scalar_level u hu
  have commute (b : Arch ℚ) : b * archMap ℚ (scalar a) = archMap ℚ (scalar a) * b := by
    rw [archMap,scalar_change,Central.scalar_comm]
  have commute' (b : FinitePart ℚ) : b * finiteMap ℚ (scalar a) = finiteMap ℚ (scalar a) * b := by
    rw [finiteMap,scalar_change,Central.scalar_comm]
  have both : g * (1,scalar (localUniformizer ℚ v)) * ((archScalar a).val,1) =
      Betti.diagonal (archMap ℚ) (finiteMap ℚ) (scalar a) * (g * (1,scalar u)) := by
    apply Prod.ext
    · change g.1 * 1 * archMap ℚ (scalar a) = archMap ℚ (scalar a) * (g.1 * 1)
      rw [commute]
    change g.2 * scalar (localUniformizer ℚ v) * 1 =
      finiteMap ℚ (scalar a) * (g.2 * scalar u)
    have mapped : finiteMap ℚ (scalar a) = scalar (scalarMap a) := scalar_change _ _
    rw [eq,scalar_mul,← mapped,mul_one,← mul_assoc,commute',mul_assoc]
  obtain ⟨left,right,weightLaw⟩ := adelic_laws (level t N) f
  have val := weightLaw (g * (1,scalar (localUniformizer ℚ v))) (archScalar a)
  rw [arch_weight,signed_norm v a u hu eq,both,left,right _ _ k] at val
  have nz : (Surface.cardinal ℚ v : ℂ) ≠ 0 := by
    exact_mod_cast (lt_trans Nat.zero_lt_one (Surface.cardinal_gt_one ℚ v)).ne'
  rw [val,inv_mul_cancel_left₀ (pow_ne_zero 2 nz)]


theorem central_operator {bad : Finset Place} (v : Site bad) (f : sections (level t N)) :
    sectionHecke (level t N) (heckeElement ℚ 1 bad (v,0)) f =
      ((Surface.placesNorm ℚ 1 bad v : ℂ)^2)⁻¹ • f := by
  apply adelic_injective
  rw [map_smul]
  funext g
  have e := central_translation t N v.val f g
  rw [show g * (1,scalar (localUniformizer ℚ v.val)) =
      (g.1,g.2 * scalar (localUniformizer ℚ v.val)) from Prod.ext (mul_one _) rfl] at e
  exact (ATG.central_translate (level t N) _ (central_commutes 1 bad v) f
    (point g.1) g.2).trans e

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

theorem finite_divisors (d : ℤ) (ne : d ≠ 0) :
    {v : Place | (d : 𝓞 ℚ) ∈ v.val}.Finite := by
  have hn : Ideal.span ({(d : 𝓞 ℚ)} : Set (𝓞 ℚ)) ≠ 0 := by
    rw [Ideal.zero_eq_bot,Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast ne
  have inj : Function.Injective (placeSpectrum ℚ) := by
    intro a b h
    exact Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h)
  refine ((Ideal.finite_factors hn).preimage inj.injOn).subset ?_
  intro v hv
  change v.val ∣ Ideal.span ({(d : 𝓞 ℚ)} : Set (𝓞 ℚ))
  exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))

theorem outside_nonzero (d : ℤ) (ne : d ≠ 0) (v : Site (finite_divisors d ne).toFinset)
    (K : Type) [Field K] [Algebra (𝓞 ℚ ⧸ v.val.val) K] : (d : K) ≠ 0 := by
  let : v.val.val.IsMaximal := v.val.property
  let : Field (𝓞 ℚ ⧸ v.val.val) := Ideal.Quotient.field _
  have avoid : (d : 𝓞 ℚ) ∉ v.val.val :=
    fun h => v.property.2 ((finite_divisors d ne).mem_toFinset.mpr h)
  have nz : (d : 𝓞 ℚ ⧸ v.val.val) ≠ 0 := by
    rw [← map_intCast (Ideal.Quotient.mk v.val.val),Ne,Ideal.Quotient.eq_zero_iff_mem]
    exact avoid
  rw [← map_intCast (algebraMap (𝓞 ℚ ⧸ v.val.val) K)]
  intro e
  apply nz
  exact (algebraMap (𝓞 ℚ ⧸ v.val.val) K).injective (e.trans (map_zero _).symm)

/-- One set of exceptional places suffices for the residue fields and all
their finite extensions, independently of the size of the observation. -/
theorem smooth_places {A : Surface.Variety} [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (M : Model A) :
    ∃ bad : Finset Place, ∀ v : Site bad,
      ∀ (K : Type) [Field K] [Algebra (𝓞 ℚ ⧸ v.val.val) K],
        Smooth (pullback.snd M.π (Spec.map (CommRingCat.ofHom (algebraMap ℤ K)))) := by
  obtain ⟨d,ne,good⟩ := smooth_fibres M
  refine ⟨(finite_divisors d ne).toFinset,?_⟩
  intro v K inst alg
  exact good K (outside_nonzero d ne v K)

#print axioms smooth_places
#print axioms central_translation
#print axioms central_operator
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
