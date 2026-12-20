import Foundations.Substitutions.WilsonTick.RavelColorSymmetry

/-! # Exact color trace and transverse energy at weak coupling -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
open scoped InnerProductSpace
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

section Operator
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

def entryOpSize {n : ℕ} (A : MatC n) := ‖A‖

private theorem entry_op_bound {n : ℕ} (A : MatC n) (i j : Fin (n+1)) :
    ‖A i j‖ ≤ entryOpSize A := by
  rw [entryOpSize, Matrix.linfty_opNorm_def]
  have h : ‖A i j‖₊ ≤ ∑ k, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  exact_mod_cast h.trans (Finset.le_sup (f := fun k => ∑ j, ‖A k j‖₊) (Finset.mem_univ i))

theorem transverse_lower {u : g.image} {r : ℝ}
    (h : ∀ Y ∈ g.lieAlgebra, r ≤ entryOpSize (gm g u - 1 - Y)) :
    r ≤ transverseSize u := by
  apply (Metric.le_infDist (Set.nonempty_of_mem g.lieAlgebra.zero_mem)).mpr
  intro Y hY
  rw [dist_eq_norm]
  exact h Y hY

end Operator

open scoped Matrix.Norms.Frobenius
attribute [local instance] YM.Gauge.frobInner

private theorem frob_op_bound {n : ℕ} (A : MatC n) :
    ‖A‖ ≤ ((n+1 : ℕ) : ℝ) * entryOpSize A := by
  have hp : 0 ≤ entryOpSize A := (norm_nonneg (A 0 0)).trans (entry_op_bound A 0 0)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,Real.sq_sqrt]
  · simp_rw [Real.rpow_two]
    calc
      _ ≤ ∑ _ : Fin (n+1), ∑ _ : Fin (n+1), entryOpSize A ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (entry_op_bound A i j) _
      _ = _ := by simp; ring
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem skew_projection (G : YM.Gauge) (u : G.El) :
    G.colorMat (G.curvature u) = G.lie.starProjection (G.mat u - 1) := by
  let A := (1/2 : ℝ) • (G.mat u - G.mat u⁻¹)
  have hs : star (G.mat u - 1 - A) = G.mat u - 1 - A := by
    simp only [A,G.mat_inv,star_sub,star_one,star_smul,star_trivial,star_star]
    module
  have orth (Y : G.Mat) (hY : Y ∈ G.lie) : inner ℝ (G.mat u - 1 - A) Y = 0 := by
    let H := G.mat u - 1 - A
    have hy := G.generates_skew hY
    have tr : (H * Y).trace.re = (star (H * Y)).trace.re := by
      rw [Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose]
      rfl
    rw [star_mul,show star H = H from hs,hy,neg_mul,Matrix.trace_neg,Complex.neg_re,
      Matrix.trace_mul_comm Y H] at tr
    change (H * star Y).trace.re = 0
    rw [hy,mul_neg,Matrix.trace_neg,Complex.neg_re]
    linarith
  change G.colorMat (G.projectColor A) = _
  rw [G.colorMat_project]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (G.lie.starProjection_apply_mem A)
  intro Y hY
  rw [show G.mat u - 1 - G.lie.starProjection A =
    (G.mat u - 1 - A) + (A - G.lie.starProjection A) by abel, inner_add_left,
    orth Y hY,Submodule.starProjection_inner_eq_zero _ _ hY,add_zero]

theorem curvature_loss (u : g.image) :
    0 ≤ 2 * holonomyEnergy u - ‖(gaugeCore g).curvature u‖^2 ∧
    2 * holonomyEnergy u - ‖(gaugeCore g).curvature u‖^2 ≤
      ((g.n+1 : ℕ) : ℝ) * transverseSize u ^ 2 := by
  let G := gaugeCore g
  let A := G.mat u - 1
  let m : ℝ := (g.n+1 : ℕ)
  have hm : 0 < m := by unfold m; positivity
  have proj : ‖A - G.lie.starProjection A‖ / m ≤ transverseSize u := by
    apply transverse_lower
    intro Y hY
    have hy : Y ∈ G.lie := by rw [show G.lie = g.lieAlgebra from gaugeCore_lie g]; exact hY
    rw [div_le_iff₀ hm,mul_comm,Submodule.starProjection_minimal]
    let y : G.lie := ⟨Y,hy⟩
    have lower : BddBelow (Set.range fun x : G.lie => ‖A - x.val‖) :=
      ⟨0,by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩
    exact (ciInf_le lower y).trans (frob_op_bound (n := g.n) (gm g u - 1 - Y))
  have sq := G.lie.norm_sq_eq_add_norm_sq_starProjection A
  rw [Submodule.starProjection_orthogonal_val, ← skew_projection G u,G.colorMat_norm,mul_pow,
    G.colorScale_sq] at sq
  have energy : ‖A‖^2 = m * (2*holonomyEnergy u) := by
    have ch := G.chord_price u
    change (‖A‖ / Real.sqrt m)^2 = 2 * holonomyEnergy u at ch
    rw [div_pow,Real.sq_sqrt hm.le] at ch
    exact (div_eq_iff hm.ne').mp ch |>.trans (mul_comm _ _)
  have e : m * (2 * holonomyEnergy u - ‖G.curvature u‖^2) = ‖A - G.lie.starProjection A‖^2 := by
    rw [mul_sub,← energy,sq]
    rw [skew_projection G u]
    change m * _ + _ - m * _ = _
    ring
  have p := (div_le_iff₀ hm).mp proj
  change 0 ≤ 2 * holonomyEnergy u - ‖G.curvature u‖^2 ∧ _ ≤ m * _
  constructor
  · exact nonneg_of_mul_nonneg_right (e.ge.trans' (sq_nonneg _)) hm
  · apply le_of_mul_le_mul_left _ hm
    rw [e]
    exact (pow_le_pow_left₀ (norm_nonneg _) p 2).trans_eq (by ring)


variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem rooted_color_trace (hg : g.IsSimple) (β : ℝ) (x : Site l) (d : Directions)
    (v : WilsonColor g) (hv : ‖v‖ = 1) :
    let μ := wilsonLaw g l β haar
    (Module.finrank ℝ g.lieAlgebra : ℝ) * (∫ U, colorProbe x d v U ^ 2 ∂μ) =
      ∫ U, ‖rootedColor x d U‖ ^ 2 ∂μ := by
  let μ := wilsonLaw g l β haar
  let G := gaugeCore g
  let b := EuclideanSpace.basisFun G.ColorIndex ℝ
  obtain ⟨c,hc⟩ := rooted_color_isotropic haar hg β x x d d
  have probe (u : WilsonColor g) (hu : ‖u‖ = 1) : (∫ U, colorProbe x d u U ^ 2 ∂μ) = c := by
    simp_rw [pow_two]
    exact (hc u u).trans (by rw [real_inner_self_eq_norm_sq,hu,one_pow,mul_one])
  have hi (i : G.ColorIndex) : Integrable (fun U => colorProbe x d (b i) U ^ 2) μ :=
    ((colorProbe_continuous _ _ _).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (U : Configuration g l) : ‖rootedColor x d U‖ ^ 2 =
      ∑ i, colorProbe x d (b i) U ^ 2 := (b.sum_sq_inner_right (rootedColor x d U)).symm
  have dim : Fintype.card G.ColorIndex = Module.finrank ℝ g.lieAlgebra := by
    rw [Fintype.card_fin]
    change Module.finrank ℝ (gaugeCore g).lie = _
    rw [gaugeCore_lie]
    rfl
  change _ * (∫ U, colorProbe x d v U ^ 2 ∂μ) = ∫ U, ‖rootedColor x d U‖ ^ 2 ∂μ
  rw [probe v hv]
  simp_rw [eq]
  rw [integral_finsetSum _ fun i _ => hi i]
  have ei (i : G.ColorIndex) := probe (b i) (b.orthonormal.1 i)
  simp_rw [ei]
  rw [Finset.sum_const,Finset.card_univ,dim,nsmul_eq_mul]

/-- The price of one Wilson face is asymptotically shared equally across
all unit color probes. The error is uniform in sites, directions and volume. -/
theorem rooted_color_equipartition (hg : g.IsSimple) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h → β ≤ (l.val : ℝ) →
      ∀ (x : Site l) (d : Directions) (v : WilsonColor g), ‖v‖ = 1 →
        let μ := wilsonLaw g l β haar
        let loss := 2 * (∫ U, plaqEnergy x d U ∂μ) -
          (Module.finrank ℝ g.lieAlgebra : ℝ) * (∫ U, colorProbe x d v U ^ 2 ∂μ)
        0 ≤ loss ∧ β * loss ≤ ε := by
  let m := ((g.n+1 : ℕ) : ℝ)
  have hm : 0 < m := by unfold m; positivity
  filter_upwards [wilson_transverse_vanishes g haar (ε/m) (by positivity),
    eventually_ge_atTop (0 : ℝ)] with β small hb l h hl hh hL x d v hv
  let μ := wilsonLaw g l β haar
  let diff (U : Configuration g l) := 2 * plaqEnergy x d U - ‖rootedColor x d U‖^2
  let transverse (U : Configuration g l) := transverseSize (framePlaquette x d U)^2
  have pt (U : Configuration g l) : 0 ≤ diff U ∧ diff U ≤ m * transverse U := by
    have e : holonomyEnergy (framePlaquette x d U) = plaqEnergy x d U :=
      plaqEnergy_gauge x d (rootFrame U) U
    have hs := curvature_loss (framePlaquette x d U)
    rw [e] at hs
    exact hs
  have i₁ : Integrable (fun U => 2 * plaqEnergy x d U) μ :=
    ((plaqEnergy_continuous _ _).const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₂ : Integrable (fun U => ‖rootedColor x d U‖^2) μ :=
    ((rootedColor_continuous _ _).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have it : Integrable transverse μ :=
    (((transverseSize_continuous g).comp (framePlaquette_continuous x d)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e : (∫ U, diff U ∂μ) = 2 * (∫ U, plaqEnergy x d U ∂μ) -
      (Module.finrank ℝ g.lieAlgebra : ℝ) * (∫ U, colorProbe x d v U ^ 2 ∂μ) := by
    unfold diff
    rw [integral_sub i₁ i₂,integral_const_mul]
    exact congrArg (_ - ·) (rooted_color_trace haar hg β x d v hv).symm
  dsimp only
  rw [← e]
  refine ⟨integral_nonneg (fun U => (pt U).1),?_⟩
  have bound : (∫ U, diff U ∂μ) ≤ ∫ U, m * transverse U ∂μ :=
    integral_mono (i₁.sub i₂) (it.const_mul _) (fun U => (pt U).2)
  rw [integral_const_mul] at bound
  apply (mul_le_mul_of_nonneg_left bound hb).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (small l h hl hh hL x d) hm.le).trans_eq
    (mul_div_cancel₀ _ hm.ne')

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.curvature_loss

#print axioms Foundations.Substitutions.WilsonTick.rooted_color_equipartition
