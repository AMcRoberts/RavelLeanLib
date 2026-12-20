import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVTimeIntegral

/-! # Uniform approximation of the bounded source and its differences by Wilson smears -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

theorem stencil_le (ht : 0 ≤ t) (u : ℝ) : stencil t u ≤ stencil 0 u := by
  unfold stencil
  gcongr

theorem stencil_integrable {X : ℝ → ℝ} (h : Integrable (sheet X) future) (ht : 0 ≤ t) :
    Integrable (fun u => stencil t u * X u) future := by
  let k := fun u => stencil t u / stencil 0 u
  have c (a : ℝ) : Continuous (stencil a) := by unfold stencil; fun_prop
  have m : Measurable k := (c t).measurable.div (c 0).measurable
  have e : (fun u => k u * sheet X u) =ᵐ[future] fun u => stencil t u * X u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u up
    have p : 0 < stencil 0 u := by
      change 0 < u at up
      rw [stencil,sub_zero,max_eq_left up.le]
      positivity
    unfold k sheet
    rw [← mul_assoc,div_mul_cancel₀ _ p.ne']
  refine h.mono ((m.aestronglyMeasurable.mul h.aestronglyMeasurable).congr e) ?_
  filter_upwards with u
  rw [sheet,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (stencil_nn t u),
    abs_of_nonneg (stencil_nn 0 u)]
  exact mul_le_mul_of_nonneg_right (stencil_le ht u) (abs_nonneg _)

theorem inserted_cost {X Y : ℝ → ℝ} (x : Integrable (sheet X) future)
    (y : Integrable (sheet Y) future) (ht : 0 ≤ t) :
    |inserted X t - inserted Y t| ≤ sourceError X Y := by
  have a := stencil_integrable x ht
  have b := stencil_integrable y ht
  rw [inserted,inserted,← integral_sub a b,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (a.sub b).norm (x.sub y).abs
  intro u
  simp only [Pi.sub_apply,Real.norm_eq_abs,sheet,← mul_sub,abs_mul,abs_of_nonneg (stencil_nn _ _)]
  exact mul_le_mul_of_nonneg_right (stencil_le ht u) (abs_nonneg _)

theorem difference_cost {X Y : ℝ → ℝ} (x : Integrable (sheet X) future)
    (y : Integrable (sheet Y) future) (ht : 0 ≤ t) {d : ℝ} (hd : 0 ≤ d) (j : ℕ) :
    |difference (inserted X) d j t - difference (inserted Y) d j t| ≤
      2^j * sourceError X Y := by
  induction j generalizing t with
  | zero => simpa [difference] using inserted_cost x y ht
  | succ k ih =>
    simp only [difference,pow_succ]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (ih ht) (ih (add_nonneg ht hd))).trans_eq (by ring))

theorem uniform_source (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ a in nested, ∀ t : ℝ, 0 ≤ t →
      |inserted (finiteRead g slope m o a) t - sourceRead ρ t| < ε := by
  obtain ⟨y,i,e⟩ := sheet_convergence hg hs L
  filter_upwards [i,e.eventually (gt_mem_nhds ep)] with a x high t ht
  rw [← (source_inserted (critical_energy hg hs L R) R ht).2]
  exact (inserted_cost x y ht).trans_lt high

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.uniform_source
