/- Ravel Project, various models
Group the absolutely converging ideal Euler product by primes of the
base field. Keep the relative degree as an explicit multiplicity. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealEuler
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
open Filter Topology NumberField Ideal IsDedekindDomain Finset
open scoped Classical
noncomputable section
variable (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]

def below (w : PrimeOf L) : PrimeOf F :=
  ⟨w.asIdeal.under (𝓞 F),inferInstance,Ideal.under_ne_bot _ w.ne_bot⟩

variable {F} (v : PrimeOf F)

def above : Finset (PrimeOf L) :=
  ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).preimage
    (show Set.InjOn (fun w : PrimeOf L => w.asIdeal)
      ((fun w : PrimeOf L => w.asIdeal) ⁻¹' v.asIdeal.primesOver (𝓞 L)) from
        fun _ _ _ _ h => HeightOneSpectrum.ext h)).toFinset

theorem mem_above (w : PrimeOf L) :
    w ∈ above L v ↔ below F L w = v := by
  rw [above,Set.Finite.mem_toFinset]
  change w.asIdeal.IsPrime ∧ w.asIdeal.LiesOver v.asIdeal ↔ _
  rw [and_iff_right w.isPrime,HeightOneSpectrum.ext_iff]
  exact ⟨fun h => (Ideal.over_def _ _).symm,fun h => ⟨h.symm⟩⟩

def localEuler (K : Type) [Field K] [NumberField K] (s : ℝ) (w : PrimeOf K) : ℂ :=
  (1-Complex.ofReal (term K s w.asIdeal))⁻¹

def groupedEuler (s : ℝ) := ∏ w ∈ above L v, localEuler L s w

variable (F) in
theorem grouped_product {s : ℝ} (hs : 1 < s) :
    HasProd (fun v : PrimeOf F => groupedEuler L v s) (dedekindZeta L s) := by
  let u := fun S : Finset (PrimeOf F) => S.biUnion (above L)
  have cofinal : Tendsto u atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [eventually_ge_atTop (B.image (below F L))] with S hS
    intro w hw
    exact mem_biUnion.mpr ⟨_,hS (mem_image_of_mem _ hw),(mem_above L _ _).mpr rfl⟩
  have hp : Tendsto (fun S : Finset (PrimeOf L) => ∏ w ∈ S, localEuler L s w)
      atTop (𝓝 (dedekindZeta L s)) := euler_product hs
  apply (hp.comp cofinal).congr
  intro S
  apply Finset.prod_biUnion
  intro a _ b _ ne
  refine Finset.disjoint_left.mpr fun w ha hb => ne ?_
  exact ((mem_above L a w).mp ha).symm.trans ((mem_above L b w).mp hb)

def degree (F : Type) [Field F] [NumberField F] [Algebra F L] (w : PrimeOf L) :=
  w.asIdeal.inertiaDeg (𝓞 F)

theorem local_power (s : ℝ) (w : PrimeOf L) (h : w ∈ above L v) :
    localEuler L s w = (1 - (Complex.ofReal (term F s v.asIdeal))^(degree L F w))⁻¹ := by
  have lies : w.asIdeal.LiesOver v.asIdeal :=
    ⟨(congrArg HeightOneSpectrum.asIdeal ((mem_above L v w).mp h)).symm⟩
  rw [localEuler,← Complex.ofReal_pow]
  unfold term degree
  rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal,Nat.cast_pow,
    ← Real.rpow_natCast_mul (by positivity),mul_comm (_:ℝ) s,
    Real.rpow_mul_natCast (by positivity),inv_pow]

def number (d : ℕ) : ℕ := ((above L v).filter (fun w => degree L F w = d)).card

theorem by_degree (s : ℝ) (D : Finset ℕ) (cover : ∀ w ∈ above L v, degree L F w ∈ D) :
    groupedEuler L v s =
      ∏ d ∈ D, ((1 - (Complex.ofReal (term F s v.asIdeal))^d)⁻¹)^number L v d := by
  rw [groupedEuler,← Finset.prod_fiberwise_of_maps_to cover]
  apply Finset.prod_congr rfl
  intro d _
  unfold number
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro w hw
  rw [local_power L v s w (mem_filter.mp hw).1,(mem_filter.mp hw).2]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
