import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVRaw
import Foundations.Substitutions.WilsonTick.RavelBlockHaar
import Foundations.Substitutions.WilsonTick.RavelWilsonSlotLaw
import Mathlib.Probability.ProductMeasure

/-! The Wilson prior, its restrictions to finite grids and the shared population. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative
open scoped Classical
noncomputable section

def nativeLaw (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  let W := ravelWilsonFamily g slope
  wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar

theorem native_mean (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (x : Site (ravelLattice g slope N p)) :
    (∫ U, cloverEnergy x U ∂nativeLaw g slope N p) = sliceMean (nativeLaw g slope N p) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  exact clover_mean W.haar (ravel_lattice_even (g := g) slope N p) (ravel_h_ge N p) x

instance native_probability (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :
    IsProbabilityMeasure (nativeLaw g slope N p) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  change IsProbabilityMeasure (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar)
  infer_instance

namespace Orbit.Cells
open Foundations.Logic.Survival.SlotBalance
namespace Refinement

abbrev Address := (Axis → ℚ) × Axis
abbrev Field (g : GaugeGroup) := Address → g.image
variable (g : GaugeGroup) (s : ℝ) (N p : ℕ)
local notation "L" => ravelLattice g s N p
local notation "W" => ravelWilsonFamily g s

def addr (e : Site L × Axis) : Address :=
  (fun a => ((e.1 a).valMinAbs : ℚ) / ((N:ℚ)+2), e.2)

theorem unique : Function.Injective (addr g s N p) := by
  intro u v h
  refine Prod.ext (funext fun a => ZMod.injective_valMinAbs ?_) (congrArg (fun x : Address => x.2) h)
  have same := congrFun (congrArg Prod.fst h) a
  simp only [addr] at same
  exact Int.cast_injective (α := ℚ) ((div_left_inj' (by positivity : (N:ℚ)+2 ≠ 0)).mp same)

def restrict (V : Field g) : Configuration g L := V ∘ addr g s N p

theorem restrict_cont : Continuous (restrict g s N p) :=
  continuous_pi fun _ => continuous_apply _

def prior := Measure.infinitePi (fun _ : Address => (W).haar)

instance prior_prob : IsProbabilityMeasure (prior g s) := by
  let : IsProbabilityMeasure (W).haar := (W).probability
  unfold prior
  infer_instance

theorem marginal : MeasurePreserving (restrict g s N p) (prior g s)
    (Measure.pi fun _ : Site L × Axis => (W).haar) := by
  let : IsProbabilityMeasure (W).haar := (W).probability
  let I := Finset.univ.image (addr g s N p)
  let f : Site L × Axis → I := fun i =>
    ⟨addr g s N p i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hf : Function.Injective f := fun _ _ h => unique g s N p (congrArg Subtype.val h)
  have mp : MeasurePreserving I.restrict (prior g s) (Measure.pi fun _ : I => (W).haar) :=
    ⟨measurable_pi_lambda _ fun i => measurable_pi_apply i.val,Measure.infinitePi_map_restrict (fun _ : Address => (W).haar)⟩
  exact (pi_comp_injective (W).haar hf).comp mp

def density (V : Field g) : ℝ :=
  Real.exp (-(W).beta N p * wilsonEnergy (restrict g s N p V)) /
    wilsonPartition L ((W).beta N p) (W).haar

theorem density_pos (V : Field g) : 0 < density g s N p V := by
  let : IsProbabilityMeasure (W).haar := (W).probability
  exact div_pos (Real.exp_pos _) (wilsonPartition_pos _ _ _)

theorem density_cont : Continuous (density g s N p) :=
  (Real.continuous_exp.comp (continuous_const.mul
    (wilsonEnergy_continuous.comp (restrict_cont g s N p)))).div_const _

theorem pull (F : Configuration g L → ℂ) (hf : Continuous F) :
    (∫ U, F U ∂nativeLaw g s N p) =
    ∫ V, (density g s N p V : ℂ) * F (restrict g s N p V) ∂prior g s := by
  let : IsProbabilityMeasure (W).haar := (W).probability
  refine (integral_wilsonLaw_complex L ((W).beta N p) (W).haar F).trans ?_
  rw [← (marginal g s N p).map_eq]
  exact integral_map (restrict_cont g s N p).measurable.aemeasurable
    ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul wilsonEnergy_continuous)).div_const _)).mul hf).aestronglyMeasurable

#print axioms pull

def step (M q : ℕ) (V : Field g) := density g s M q V / density g s N p V

theorem carry (M q : ℕ) (V : Field g) :
    density g s N p V * step g s N p M q V = density g s M q V :=
  mul_div_cancel₀ _ (density_pos g s N p V).ne'

theorem compose (M q R r : ℕ) (V : Field g) :
    step g s N p M q V * step g s M q R r V = step g s N p R r V := by
  apply mul_left_cancel₀ (density_pos g s N p V).ne'
  rw [← mul_assoc,carry,carry,carry]

variable {K : Type} [Fintype K] (m o : K → ℕ)

theorem together (I : K → Type) [∀ k, Fintype (I k)]
    (F : ∀ k, Configuration g (ravelLattice g s (m k) (o k)) → I k → ℂ)
    (cont : ∀ k, Continuous (F k)) :
    ∃ n : ℕ, ∃ w : stdSimplex ℝ (Fin n), ∃ V : Fin n → Field g,
      ∀ k, let a := fun j => w.val j * density g s (m k) (o k) (V j)
           (∑ j, a j) = 1 ∧
           ∀ i, (∫ U, F k U i ∂nativeLaw g s (m k) (o k)) =
             ∑ j, (a j : ℂ) * F k (restrict g s (m k) (o k) (V j)) i := by
  let H (k : K) (i : Option (I k)) (U : Configuration g (ravelLattice g s (m k) (o k))) :=
    i.elim (1 : ℂ) (F k U)
  have hc (k : K) (i : Option (I k)) : Continuous (H k i) := by
    cases i with
    | none => exact continuous_const
    | some i => exact (continuous_apply i).comp (cont k)
  let G (V : Field g) (a : Σ k, Option (I k)) :=
    (density g s (m a.1) (o a.1) V : ℂ) * H a.1 a.2 (restrict g s (m a.1) (o a.1) V)
  have cg : Continuous G := continuous_pi fun a =>
    (Complex.continuous_ofReal.comp (density_cont g s _ _)).mul
      ((hc a.1 a.2).comp (restrict_cont g s _ _))
  obtain ⟨n,w,V,_,h⟩ := realize G _ (prior g s).support
    (Measure.nonempty_support (μ := prior g s) (NeZero.ne _)) (support_balance (prior g s) G cg)
  refine ⟨n,w,V,?_⟩
  intro k a
  have exactH (i : Option (I k)) :
      (∫ U, H k i U ∂nativeLaw g s (m k) (o k)) =
        ∑ j, (a j : ℂ) * H k i (restrict g s (m k) (o k) (V j)) := by
    refine (pull g s _ _ _ (hc k i)).trans ((h ⟨k,i⟩).trans ?_)
    simp only [a,G,Complex.ofReal_mul,mul_assoc]
  refine ⟨?_,fun i => exactH (some i)⟩
  have mass := exactH none
  simp [H] at mass
  exact_mod_cast mass.symm
#print axioms together

end Refinement

end Orbit.Cells
end
end NativePisotInterface.Singular.Past.Wilson
