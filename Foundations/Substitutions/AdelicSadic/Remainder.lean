/- Ravel Project, various models
Bounded remainder sets in the actual compact group. Identify their Haar
masses by integration of the uniform symbolic discrepancy estimate. -/
import Foundations.Substitutions.AdelicSadic.Spectrum
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Subst Filter Topology MeasureTheory TopologicalSpace
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
variable (σ : ℕ → F.ι) (hd : 2 ≤ d) (j : Fin d) (hv : ctx.v = F.ell)
local notation "G" => ctx.GroupSpace

def visit (i : Fin d) (t : ℤ) (y : G) : ℝ :=
  (ctx.orbit j t ⁻¹' ctx.domain σ i).indicator (fun _ => (1:ℝ)) y

def visits (i : Fin d) (a : ℤ) (n : ℕ) (y : G) :=
  ∑ k : Fin n, ctx.visit σ j i (a+k) y

theorem visits_count (y : G) (clear : ∀ t, ctx.clear σ (ctx.orbit j t y))
    {ω : ℤ → Fin d} (h : ctx.reads σ j y ω) (i : Fin d) (a : ℤ) (n : ℕ) :
    ctx.visits σ j i a n y = ((segmentAt ω a n).count i : ℝ) := by
  let w := segmentAt ω a n
  have len : n = w.length := (List.length_ofFn).symm
  rw [← sum_fin_count_eq_count,← Equiv.sum_comp (finCongr len)]
  unfold visits
  refine Finset.sum_congr rfl fun k _ => ?_
  have t : w[finCongr len k] = ω (a+k) := by unfold w segmentAt; rw [Fin.getElem_fin,List.getElem_ofFn]; rfl
  change _ = if w[finCongr len k] = i then (1:ℝ) else 0
  rw [t]
  have eq : y ∈ ctx.orbit j (a+k) ⁻¹' ctx.domain σ i ↔ ω (a+k) = i :=
    ⟨fun e => clear _ _ _ (h _) e,fun e => by rw [← e]; exact h _⟩
  simp [visit,Set.indicator,eq]

theorem visits_mean (i : Fin d) (a : ℤ) (n : ℕ) :
    (∫ y, ctx.visits σ j i a n y ∂ctx.haar) = n * ctx.haar.real (ctx.domain σ i) := by
  have m := (ctx.domain_compact σ i).measurableSet
  have em (t) := m.preimage (ctx.move_haar j t).measurable
  have part (t) : Integrable (ctx.visit σ j i t) ctx.haar :=
    (integrable_const (1:ℝ)).indicator (em t)
  unfold visits
  rw [integral_finsetSum (Finset.univ : Finset (Fin n)) (fun k _ => part (a+k))]
  have each (t) : (∫ y, ctx.visit σ j i t y ∂ctx.haar) = ctx.haar.real (ctx.domain σ i) := by
    unfold visit
    rw [integral_indicator_const _ (em t),smul_eq_mul,mul_one,
      measureReal_def,measureReal_def,(ctx.move_haar j t).measure_preimage m.nullMeasurableSet]
  simp [each]

include hd hv in
theorem orbit_discrepancy : ∃ B : ℝ, ∀ᵐ y ∂ctx.haar, ∀ i a n,
    |ctx.visits σ j i a n y - n * ctx.frequency i| ≤ B := by
  obtain ⟨B,hB⟩ := ctx.discrepancy
  refine ⟨B,?_⟩
  filter_upwards [ctx.orbit_clear hd hv σ j] with y hy
  obtain ⟨w,hw,h⟩ := ctx.itinerary σ j y
  intro i a n
  rw [ctx.visits_count σ j y hy h]
  simpa [segmentAt] using hB σ _ (hw a n) i

include hd hv in
include j in
theorem domain_mass (i : Fin d) : ctx.haar.real (ctx.domain σ i) = ctx.frequency i := by
  obtain ⟨B,b⟩ := ctx.orbit_discrepancy σ hd j hv
  have cap (n : ℕ) : (n:ℝ) * |ctx.haar.real (ctx.domain σ i) - ctx.frequency i| ≤ B := by
    have ms := (ctx.domain_compact σ i).measurableSet
    have integr : Integrable (ctx.visits σ j i 0 n) ctx.haar := by
      unfold visits
      exact integrable_finsetSum _ fun k _ => (integrable_const (1:ℝ)).indicator
        (ms.preimage (ctx.move_haar j (0+k)).measurable)
    have t := norm_integral_le_of_norm_le_const (μ := ctx.haar)
      (f := fun y => ctx.visits σ j i 0 n y - n * ctx.frequency i) (C := B)
      (b.mono fun y h => by rw [Real.norm_eq_abs]; exact h i 0 n)
    rw [integral_sub integr (integrable_const _),ctx.visits_mean,integral_const,probReal_univ,
      one_smul,mul_one,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at t
    exact t
  by_contra ne
  have z := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,h⟩ := exists_nat_gt (B / |ctx.haar.real (ctx.domain σ i) - ctx.frequency i|)
  exact (cap n).not_gt ((div_lt_iff₀ z).mp h)

include hd hv in
theorem bounded_remainder : ∃ B : ℝ, ∀ᵐ y ∂ctx.haar, ∀ i a n,
    |ctx.visits σ j i a n y - n * ctx.haar.real (ctx.domain σ i)| ≤ B := by
  simp_rw [ctx.domain_mass σ hd j hv]
  exact ctx.orbit_discrepancy σ hd j hv
end
end PisotSpec.AdelicSadic.SadicGeomContext
