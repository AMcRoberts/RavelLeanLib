/- Ravel Project, various models
Separate a finite family of distinct integral readings simultaneously
at all prolongations outside one finite set of base primes. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimeFibres
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
open NumberField Ideal IsDedekindDomain Filter
open scoped Classical
noncomputable section
variable {F B : Type} [Field F] [NumberField F] [CommRing B] [IsDomain B]
    [Algebra (𝓞 F) B] [Algebra.IsIntegral (𝓞 F) B]

theorem avoid_difference {a b : B} (ne : a ≠ b) :
    ∀ᶠ v : PrimeOf F in cofinite, ∀ Q : Ideal B, Q.LiesOver v.asIdeal →
      Ideal.Quotient.mk Q a ≠ Ideal.Quotient.mk Q b := by
  let I : Ideal B := Ideal.span {a-b}
  have nz : I ≠ ⊥ := by
    intro h
    have mem : a-b ∈ I := Ideal.subset_span (Set.mem_singleton _)
    rw [h,Ideal.mem_bot] at mem
    exact ne (sub_eq_zero.mp mem)
  have finite := Ideal.finite_factors (Ideal.under_ne_bot (𝓞 F) nz)
  have ev : ∀ᶠ v : PrimeOf F in cofinite, ¬ v.asIdeal ∣ I.under (𝓞 F) := by
    rw [eventually_cofinite]
    simpa using finite
  filter_upwards [ev] with v hv
  intro Q lo eq
  have le : I ≤ Q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.Quotient.eq.mp eq))
  apply hv
  rw [Ideal.dvd_iff_le,Ideal.over_def Q v.asIdeal]
  exact Ideal.comap_mono le

theorem distinct_reductions {R J : Type} [CommRing R] [Finite J] (r : J → R →+* B)
    (inj : Function.Injective r) :
    ∀ᶠ v : PrimeOf F in cofinite, ∀ Q : Ideal B, Q.LiesOver v.asIdeal →
      Function.Injective (fun i => (Ideal.Quotient.mk Q).comp (r i)) := by
  have pair (i j : J) : ∀ᶠ v : PrimeOf F in cofinite,
      ∀ Q : Ideal B, Q.LiesOver v.asIdeal →
        (Ideal.Quotient.mk Q).comp (r i) = (Ideal.Quotient.mk Q).comp (r j) → i = j := by
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ _ _ => e
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (show ⇑(r i) ≠ ⇑(r j) from
      fun h => e (inj (DFunLike.coe_injective h)))
    filter_upwards [avoid_difference (F := F) hx] with v hv
    exact fun Q lo eq => False.elim (hv Q lo (DFunLike.congr_fun eq x))
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (pair i)] with v hv
  exact fun Q lo i j => hv i j Q lo

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
