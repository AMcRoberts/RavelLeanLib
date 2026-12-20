/- Ravel Project, various models
The weighted Dedekind product and the finite residue-degree counts.
All omitted primes contribute a function continuous at the pole. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimeFibres
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DetectorDegrees
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
open Filter Topology NumberField Ideal Finset
open scoped Classical
noncomputable section
theorem cont_product {I : Type} (S : Finset I) (f : I → ℝ → ℂ) (h : ∀ i ∈ S, ContinuousAt (f i) 1) :
    ContinuousAt (fun s => ∏ i ∈ S, f i s) 1 :=
  tendsto_finsetProd S (fun i hi => (h i hi).tendsto)

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]

variable (F) in
theorem zeta_nonzero {s : ℝ} (hs : 1 < s) : dedekindZeta F s ≠ 0 := by
  rw [zeta F hs,Complex.ofReal_ne_zero]
  have e : (1:ℝ) ≤ ∑' I, term F s I := by
    have h := (summable F hs).le_tsum (1:Ideal (𝓞 F)) (fun I _ => by unfold term; positivity)
    simpa [term] using h
  exact (lt_of_lt_of_le zero_lt_one e).ne'

variable (v : PrimeOf F)
omit [Field L] [NumberField L] [Algebra F L] in
theorem base_lt {s : ℝ} (hs : 0 < s) : term F s v.asIdeal < 1 := by
  have e : (1:ℝ) < absNorm v.asIdeal := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow e hs)

theorem euler_live {s : ℝ} (hs : 0 < s) (d : ℕ) (hd : 0 < d) :
    (1 - Complex.ofReal (term F s v.asIdeal)^d)⁻¹ ≠ 0 := by
  have a : 0 ≤ term F s v.asIdeal := by unfold term; positivity
  have b := pow_lt_one₀ a (base_lt v hs) hd.ne'
  rw [← Complex.ofReal_pow]
  exact inv_ne_zero (sub_ne_zero.mpr (by exact_mod_cast b.ne'))

theorem local_regular :
    ContinuousAt (fun t => localEuler F t v) 1 ∧ localEuler F 1 v ≠ 0 := by
  have nz := euler_live v (s := 1) zero_lt_one 1 one_pos
  rw [pow_one] at nz
  have a : (0:ℝ) < absNorm v.asIdeal :=
    lt_trans zero_lt_one (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  refine ⟨?_,nz⟩
  have c : Continuous (fun t : ℝ => term F t v.asIdeal) := by
    unfold term
    exact (continuous_const.rpow continuous_id (fun _ => Or.inl a.ne')).inv₀
      (fun _ => (Real.rpow_pos_of_pos a _).ne')
  exact (continuous_const.sub (Complex.continuous_ofReal.comp c)).continuousAt.inv₀
    (fun e => nz (by change 1 - Complex.ofReal (term F 1 v.asIdeal) = 0 at e; rw [e,inv_zero]))

variable (L) in
theorem grouped_regular :
    ContinuousAt (groupedEuler L v) 1 ∧ groupedEuler L v 1 ≠ 0 := by
  constructor
  · exact cont_product _ (fun w t => localEuler L t w) fun w _ => (local_regular w).1
  · exact prod_ne_zero_iff.mpr fun w _ => (local_regular w).2
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector
open Filter Topology NumberField Finset IdealSeries
open scoped Classical
noncomputable section
variable {G : Type} [Group G] [Fintype G] {F : Type} [Field F] [NumberField F]
  (L : Subgroup G → Type) [∀ H, Field (L H)] [∀ H, NumberField (L H)]
  [∀ H, Algebra F (L H)] (x : G) (v : PrimeOf F)

def localProduct (s : ℝ) :=
  ∏ T ∈ cuts x, groupedEuler (L (meet T)) v s ^ weight T

theorem regular : ContinuousAt (localProduct L x v) 1 := by
  apply cont_product (cuts x) (fun T t => groupedEuler (L (meet T)) v t ^ weight T)
  intro T _
  have h := grouped_regular (L (meet T)) v
  exact h.1.zpow₀ _ (Or.inl h.2)

theorem product_limit {s : ℝ} (hs : 1 < s) :
    Tendsto (fun S : Finset (PrimeOf F) => ∏ w ∈ S, localProduct L x w s)
      atTop (𝓝 (zetaQuotient L x s)) := by
  have h (T : Finset (Subgroup G)) :
      Tendsto (fun S : Finset (PrimeOf F) => (∏ w ∈ S, groupedEuler (L (meet T)) w s)^weight T)
      atTop (𝓝 (dedekindZeta (L (meet T)) s ^ weight T)) :=
    (show Tendsto (fun S : Finset (PrimeOf F) => ∏ w ∈ S, groupedEuler (L (meet T)) w s)
      atTop (𝓝 (dedekindZeta (L (meet T)) s)) from grouped_product F _ hs).zpow₀ _
        (Or.inl (zeta_nonzero _ hs))
  have lim := tendsto_finsetProd (cuts x) (fun T _ => h T)
  apply lim.congr
  intro S
  simp only [localProduct,← Finset.prod_zpow]
  rw [Finset.prod_comm]

def imbalance (d : ℕ) : ℤ :=
  ∑ T ∈ cuts x, weight T * number (L (meet T)) v d

theorem cancel_local {s : ℝ} (hs : 1 < s) (equal : ∀ d > 0, imbalance L x v d = 0) :
    localProduct L x v s = 1 := by
  let D := (cuts x).biUnion fun T =>
    (above (L (meet T)) v).image (degree (L (meet T)) F)
  let a (d : ℕ) := (1 - Complex.ofReal (term F s v.asIdeal)^d)⁻¹
  have h (T) (hT : T ∈ cuts x) :
      groupedEuler (L (meet T)) v s ^ weight T =
      ∏ d ∈ D, a d ^ (weight T * number (L (meet T)) v d) := by
    rw [by_degree _ _ _ D (fun w hw => mem_biUnion.mpr ⟨T,hT,mem_image_of_mem _ hw⟩),
      ← Finset.prod_zpow]
    apply Finset.prod_congr rfl
    intro d _
    rw [mul_comm (weight T),zpow_mul, zpow_natCast]
  unfold localProduct
  rw [Finset.prod_congr rfl h,Finset.prod_comm]
  apply Finset.prod_eq_one
  intro d hd
  obtain ⟨T,_,ht⟩ := mem_biUnion.mp hd
  obtain ⟨w,_,rfl⟩ := mem_image.mp ht
  have pos : 0 < degree (L (meet T)) F w := Ideal.inertiaDeg_pos _ _
  rw [powers _ _ _ (euler_live v (zero_lt_one.trans hs) _ pos)]
  exact (congrArg (fun k : ℤ => a _ ^ k) (equal _ pos)).trans (zpow_zero _)

theorem detects_prime (bad : Finset (PrimeOf F)) :
    ∃ v : PrimeOf F, v ∉ bad ∧ ∃ d > 0, imbalance L x v d ≠ 0 := by
  by_contra! fail
  apply no_regular_correction L x (fun s => ∏ w ∈ bad, localProduct L x w s)
    (cont_product bad (localProduct L x) fun w _ => regular L x w)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have lim := product_limit (F := F) L x (show 1 < s from hs)
  apply tendsto_nhds_unique lim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop bad] with S hS
  exact Finset.prod_subset hS (fun w _ hw => cancel_local L x w hs (fail w hw))

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector
