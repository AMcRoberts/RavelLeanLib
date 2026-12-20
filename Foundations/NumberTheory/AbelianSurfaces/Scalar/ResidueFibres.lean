/- Ravel Project, various models
Count distinct reductions of embeddings without assuming a splitting
law. The ramification sum forces every residue fibre to be full. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.WeightedEuler
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
open NumberField Ideal IsDedekindDomain Finset
open scoped Classical
noncomputable section
variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
    (v : PrimeOf F)

theorem lies {w : PrimeOf L} (h : w ∈ above L v) : w.asIdeal.LiesOver v.asIdeal :=
  ⟨(congrArg HeightOneSpectrum.asIdeal ((mem_above L v w).mp h)).symm⟩

theorem degree_sum (L : Type) [Field L] [NumberField L] [Algebra F L] :
    ∑ w ∈ above L v, degree L F w ≤ Module.finrank F L := by
  have incl (w : PrimeOf L) (h : w ∈ above L v) :
      w.asIdeal ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L) :=
    (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).mpr ⟨w.isPrime,lies v h⟩
  apply le_trans _ (Ideal.sum_ramification_inertia (𝓞 L) F L v.ne_bot).le
  let f (P : Ideal (𝓞 L)) := v.asIdeal.ramificationIdx' P * v.asIdeal.inertiaDeg' P
  apply le_trans _ (Finset.sum_le_sum_of_subset
    (show (above L v).image HeightOneSpectrum.asIdeal ⊆
      IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L) from
      fun _ h => by obtain ⟨w,hw,rfl⟩ := mem_image.mp h; exact incl w hw) (f := f))
  rw [Finset.sum_image (fun _ _ _ _ e => HeightOneSpectrum.ext e)]
  apply Finset.sum_le_sum
  intro w hw
  have lo := lies v hw
  unfold f
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot,
    Ideal.inertiaDeg'_eq_inertiaDeg]
  exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)

attribute [local instance] Ideal.Quotient.field

theorem fixed_power (w : PrimeOf L) (h : w ∈ above L v) (n : ℕ) :
    (∀ y : 𝓞 L ⧸ w.asIdeal, y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ n) = y) ↔
      degree L F w ∣ n := by
  have lo := lies v h
  let := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  rw [degree,Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal,
    ← FiniteField.orderOf_frobeniusAlgHom,orderOf_dvd_iff_pow_eq_one,Nat.card_eq_fintype_card]
  simp only [DFunLike.ext_iff,AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,
    AlgHom.one_apply]

variable {I k : Type} [Fintype I] [Field k] [Algebra (𝓞 F ⧸ v.asIdeal) k]
  (φ : I → 𝓞 L →+* k)
  (ext : ∀ i a, φ i (algebraMap (𝓞 F) (𝓞 L) a) =
    algebraMap (𝓞 F ⧸ v.asIdeal) k (Ideal.Quotient.mk v.asIdeal a))

include ext in
omit [NumberField L] [Fintype I] in
theorem ker_lies (i : I) : (RingHom.ker (φ i)).LiesOver v.asIdeal := by
  constructor
  apply Ideal.ext
  intro a
  rw [Ideal.under_def,Ideal.mem_comap,RingHom.mem_ker,ext, map_eq_zero_iff _
    (algebraMap (𝓞 F ⧸ v.asIdeal) k).injective,Ideal.Quotient.eq_zero_iff_mem]

def primeOf (ext : ∀ i a, φ i (algebraMap (𝓞 F) (𝓞 L) a) =
    algebraMap (𝓞 F ⧸ v.asIdeal) k (Ideal.Quotient.mk v.asIdeal a)) (i : I) :
    PrimeOf L :=
  ⟨RingHom.ker (φ i),RingHom.ker_isPrime _,by
    have h := ker_lies v φ ext i
    intro e
    apply v.ne_bot
    rw [Ideal.over_def (RingHom.ker (φ i)) v.asIdeal,e,Ideal.under_def]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)⟩

include ext in
theorem in_fibre (i : I) : primeOf v φ ext i ∈ above L v := by
  have e := ker_lies v φ ext i
  exact (mem_above _ _ _).mpr (HeightOneSpectrum.ext (Ideal.over_def (RingHom.ker (φ i)) v.asIdeal).symm)

include ext in
theorem fibre_le (inj : Function.Injective φ) (w : PrimeOf L) (hw : w ∈ above L v) :
    (univ.filter fun i => primeOf v φ ext i = w).card ≤ degree L F w := by
  have lo := lies v hw
  let J := {i : I // primeOf v φ ext i = w}
  have kill (i : J) (a : 𝓞 L) (ha : a ∈ w.asIdeal) : φ i.val a = 0 := by
    rw [← i.property] at ha
    exact ha
  let f : J → (𝓞 L ⧸ w.asIdeal) →ₐ[𝓞 F ⧸ v.asIdeal] k := fun i =>
    { Ideal.Quotient.lift w.asIdeal (φ i.val) (kill i) with
      commutes' := by
        intro a
        obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ext i.val x }
  have one : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    apply inj
    apply RingHom.ext; intro a
    exact DFunLike.congr_fun e (Ideal.Quotient.mk _ a)
  rw [degree,Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal]
  have h := (Nat.card_le_card_of_injective f one).trans
    (card_algHom_le_finrank (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ w.asIdeal) k)
  simpa only [J,Nat.card_eq_fintype_card,Fintype.card_subtype] using h

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
