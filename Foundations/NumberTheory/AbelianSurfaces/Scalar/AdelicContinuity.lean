/- Ravel Project, various models
Continuous representatives of normalized analytic sections on the
central quotient. Open-positive measure detects every nonzero section. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicSpectrum
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiAnalytic
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
open Betti MeasureTheory Filter Topology NumberField Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem read_cont (v : InfinitePlace F) : Continuous (infiniteRead v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous.comp
    (continuous_apply v)

theorem multiplier_cont : Continuous (normMultiplier F) := by
  change Continuous (fun a : Arch F =>
    ∏ v : InfinitePlace F, infiniteRead v (multiplier _ a).val)
  apply continuous_finsetProd
  intro v _
  apply (read_cont v).comp
  change Continuous (fun a : Arch F => a.val.2.val)
  fun_prop

omit [NumberField F] in
theorem moving_cont : Continuous (movingFrame (F := F)) := by
  apply continuous_pi
  intro v
  have mat : Continuous (fun g : Arch F => atPlace (infiniteRead v) g) := by
    apply continuous_matrix
    intro i j
    apply (read_cont v).comp
    change Continuous (fun g : Arch F => g.val.1.val i j)
    fun_prop
  exact mat.matrix_mul continuous_const

variable (K : Subgroup (FinitePart F)) (u : analyticSections K)
theorem analytic_cont (b : FinitePart F) :
    Continuous (fun a : Arch F => adelic K u.val (a,b)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨g,hg,eq⟩ := u.property b (point a)
  have h : ContinuousAt g (movingFrame a) := hg.continuousAt
  have hv : ContinuousAt (fun v : Arch F => normMultiplier F v ^ 3 * g (movingFrame v)) a :=
    (multiplier_cont.continuousAt.pow 3).mul (h.comp moving_cont.continuousAt)
  apply hv.congr
  filter_upwards [moving_cont.continuousAt.eventually eq] with t ht
  exact (ht (point t) rfl).symm

theorem adelic_cont (op : IsOpen (K : Set (FinitePart F))) :
    Continuous (adelic K u.val) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,b⟩
  have c : Continuous (fun g : Global F => b⁻¹ * g.2) := by fun_prop
  have near := (c.tendsto (a,b)).eventually (op.eventually_mem (by simp))
  have h : ContinuousAt (fun g : Global F => adelic K u.val (g.1,b)) (a,b) :=
    ((analytic_cont K u b).comp continuous_fst).continuousAt
  apply h.congr
  filter_upwards [near] with g hg
  have e := (adelic_laws K u.val).2.1 (g.1,b) (b⁻¹*g.2) hg
  simpa only [Prod.mk_mul_mk,mul_one,mul_inv_cancel_left,Prod.mk.eta] using e.symm

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (L : Subgroup G) (f : G → ℂ) (χ : G →* ℂ)
    (law : ∀ l ∈ L, ∀ x, f (l*x) = χ l * f x)
theorem normalized_continuous (cf : Continuous f) (cc : Continuous χ) :
    Continuous (normalized L f χ law) := by
  apply (QuotientGroup.isQuotientMap_mk L).continuous_iff.mpr
  change Continuous (fun g : G => f g⁻¹ / χ g⁻¹)
  exact (cf.comp continuous_inv).div (cc.comp continuous_inv)
    (fun g => ((Group.isUnit g⁻¹).map χ).ne_zero)

theorem normalized_live [MeasurableSpace (G ⧸ L)]
    (μ : Measure (G ⧸ L)) [μ.IsOpenPosMeasure] (cf : Continuous f) (cc : Continuous χ)
    (nz : f ≠ 0) : ¬ normalized L f χ law =ᵐ[μ] 0 := by
  intro e
  exact normalized_ne L f χ law nz
    (Measure.eq_of_ae_eq e (normalized_continuous L f χ law cf cc) continuous_const)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
