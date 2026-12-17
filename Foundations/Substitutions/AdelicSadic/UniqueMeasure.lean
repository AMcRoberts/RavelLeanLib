/- Ravel Project, various models
The canonical symbolic probability, invariant under all integer shifts,
and its uniqueness already from one step. -/
import Foundations.Substitutions.AdelicSadic.Conjugacy
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Subst Filter Topology MeasureTheory TopologicalSpace
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
variable (σ : ℕ → F.ι) (hd : 2 ≤ d) (j : Fin d) (hv : ctx.v = F.ell)
local notation "G" => ctx.GroupSpace
local notation "X" => ShiftSpace F σ
def decode (hd : 2 ≤ d) (j : Fin d) (hv : ctx.v = F.ell) :=
  (ctx.inverse_exists σ hd j hv).choose
local notation "g" => ctx.decode σ hd j hv
local notation "f" => ctx.codingMap σ hd j

theorem decode_meas : Measurable (g) := (ctx.inverse_exists σ hd j hv).choose_spec.1
theorem decode_ae : ∀ᵐ y ∂ctx.haar, (f) ((g) y) = y ∧
    ∀ w, (f) w = y → (g) y = w := (ctx.inverse_exists σ hd j hv).choose_spec.2

theorem decode_orbit (i : ℤ) : (g) ∘ ctx.orbit j i =ᵐ[ctx.haar] iterateShift σ i ∘ (g) := by
  filter_upwards [ctx.decode_ae σ hd j hv,
    (ctx.move_haar j i).quasiMeasurePreserving.ae (ctx.decode_ae σ hd j hv)] with x a b
  exact b.2 _ (by rw [Function.comp_apply,ctx.coding_equiv,a.1])

def symbolicLaw (hd : 2 ≤ d) (j : Fin d) (hv : ctx.v = F.ell) :=
  ctx.haar.map (ctx.decode σ hd j hv)
local notation "ν" => ctx.symbolicLaw σ hd j hv
instance symbolic_probability : IsProbabilityMeasure (ν) :=
  Measure.isProbabilityMeasure_map (ctx.decode_meas σ hd j hv).aemeasurable

theorem decode_preserves : MeasurePreserving (g) ctx.haar (ν) := ⟨ctx.decode_meas σ hd j hv,rfl⟩

theorem coding_preserves : MeasurePreserving (f) (ν) ctx.haar := by
  refine ⟨(ctx.coding_cont σ hd j).measurable,?_⟩
  rw [symbolicLaw,Measure.map_map (ctx.coding_cont σ hd j).measurable (ctx.decode_meas σ hd j hv)]
  exact (Measure.map_congr (show (f) ∘ (g) =ᵐ[ctx.haar] id from
    (ctx.decode_ae σ hd j hv).mono fun _ a => a.1)).trans Measure.map_id

theorem inverse_left {μ : Measure (X)} (h : μ.map (f) = ctx.haar) :
    (g) ∘ (f) =ᵐ[μ] id := by
  have e := ctx.decode_ae σ hd j hv
  rw [← h] at e
  exact (ae_of_ae_map (ctx.coding_cont σ hd j).measurable.aemeasurable e).mono fun _ a => a.2 _ rfl

theorem measure_shift (t : ℤ) : MeasurePreserving (iterateShift σ t) (ν) (ν) := by
  have c := (shift_cont σ t).measurable
  have m := ctx.decode_meas σ hd j hv
  refine ⟨c,?_⟩
  rw [symbolicLaw,Measure.map_map c m,Measure.map_congr (ctx.decode_orbit σ hd j hv t).symm,
      ← Measure.map_map m (ctx.move_haar j t).measurable,(ctx.move_haar j t).map_eq]

theorem unique_symbolic (μ : Measure (X)) [IsProbabilityMeasure μ]
    (h : μ.map (iterateShift σ 1) = μ) : μ = (ν) := by
  have cf := (ctx.coding_cont σ hd j).measurable
  have : IsProbabilityMeasure (μ.map (f)) := Measure.isProbabilityMeasure_map cf.aemeasurable
  have e : μ.map (f) = ctx.haar := by
    apply ctx.unique_rotation j
    rw [Measure.map_map (ctx.move_haar j 1).measurable cf,
      show ctx.orbit j 1 ∘ (f) = (f) ∘ iterateShift σ 1 by funext w; exact (ctx.coding_equiv σ hd j w 1).symm,
      ← Measure.map_map cf (shift_cont _ _).measurable,h]
  have t := ctx.inverse_left σ hd j hv e
  rw [symbolicLaw,← e,Measure.map_map (ctx.decode_meas σ hd j hv) cf,Measure.map_congr t,Measure.map_id]
end
end PisotSpec.AdelicSadic.SadicGeomContext
