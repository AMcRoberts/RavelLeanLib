import Foundations.Substitutions.WilsonTick.RavelSlabPropagation

/-! # Strict transmission between separated Wilson trace cells -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

open scoped Matrix.Norms.Frobenius in
theorem positive_price (G : YM.Gauge) (hg : G.Simple) :
    ∃ u : G.El, 0 < G.price u := by
  obtain ⟨X,hx,Y,_,hne⟩ := hg.1
  let v := G.colorIso.symm ⟨X,hx⟩
  have hv : G.colorMat v = X := congrArg Subtype.val (G.colorIso.apply_symm_apply ⟨X,hx⟩)
  have nx : X ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  have nv : v ≠ 0 := by
    intro h
    rw [h,map_zero] at hv
    exact nx hv.symm
  obtain ⟨δ,hd,h⟩ := uniform_orbit_interval hg
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nv)]
  obtain ⟨u,hu⟩ := h w hw δ ⟨hd.le,le_rfl⟩
  have ne : G.mat u ≠ 1 := by
    intro e
    have r : u = 1 := G.mat_injective (e.trans G.mat_one.symm)
    rw [r,G.adjoint_one,dist_self] at hu
    exact hd.ne hu
  have cp : 0 < G.chord u := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr G.dimPos))
  refine ⟨u,?_⟩
  linarith [G.chord_price u,pow_pos cp 2]

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem cell_mean_scale :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val:ℝ) → ∀ x : Site l,
        β * (∫ U, cellEnergy x U ∂wilsonLaw g l β haar) ≤ K := by
  obtain ⟨D,_,m⟩ := wilson_plaquette_inverse_coupling_moments g haar
  refine ⟨12*Real.exp D,by positivity,fun l h hl hh β hb hL x => ?_⟩
  let μ := wilsonLaw g l β haar
  let a (d : Directions) (b : Corner) := plaqEnergy (g := g) (x + cellOffset d b) d
  have ia (d b) : Integrable (a d b) μ :=
    (plaqEnergy_continuous _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have row (d : Directions) : Integrable (fun U => (∑ b, a d b U) / 16) μ :=
    (integrable_finsetSum _ fun b _ => ia d b).div_const _
  have bound (d b) : β * (∫ U, a d b U ∂μ) ≤ 2 * Real.exp D := by
    have e := m l h hl hh β hb hL (x+cellOffset d b) d 1
    simp only [pow_one,integral_const_mul,Nat.factorial_one,Nat.cast_one,one_mul] at e
    change β / 2 * (∫ U, a d b U ∂μ) ≤ Real.exp D at e
    linarith
  change β * (∫ U, ∑ d, (∑ b, a d b U) / 16 ∂μ) ≤ _
  rw [integral_finsetSum _ fun d _ => row d,Finset.mul_sum]
  have one (d : Directions) :
      β * (∫ U, (∑ b, a d b U) / 16 ∂μ) ≤ 2 * Real.exp D := by
    rw [integral_div,integral_finsetSum _ fun b _ => ia d b,← mul_div_assoc,Finset.mul_sum,
      div_le_iff₀ (by norm_num : (0:ℝ) < 16)]
    apply (Finset.sum_le_sum fun b _ => bound d b).trans_eq
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
      show Fintype.card Axis = 4 from Fintype.card_fin _,nsmul_eq_mul]
    push_cast
    ring
  apply (Finset.sum_le_sum fun d _ => one d).trans_eq
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Directions = 6 by decide,nsmul_eq_mul]
  push_cast
  ring

/-- The threshold is chosen once per gauge group and Haar law, independently
of the box and of the separation. No lower bound on a cell correlation is
among the hypotheses. -/
theorem separated_signal (hg : g.IsSimple) :
    ∀ᶠ β : ℝ in atTop, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h → β ≤ (l.val:ℝ) →
      ∀ n : ℕ, 2 ≤ n → n < l.val →
        0 < cellPair (wilsonLaw g l β haar) (tsite l n) 0 := by
  obtain ⟨u,hu⟩ := positive_price (gaugeCore g) (gaugeCore_simple hg)
  have e : 0 < holonomyEnergy (g := g) u / 16 := div_pos hu (by norm_num)
  obtain ⟨K,_,hk⟩ := cell_mean_scale haar
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_gt_atTop (K/(holonomyEnergy (g := g) u/16))]
    with β hb hβ
  intro l h hl hh hL n hn fit
  let μ := wilsonLaw g l β haar
  have bp : 0 < β := by linarith
  have small : (∫ U, cellEnergy 0 U ∂μ) < holonomyEnergy (g := g) u/16 :=
    lt_of_mul_lt_mul_left ((hk l h hl hh β hb hL 0).trans_lt ((div_lt_iff₀ e).mp hβ)) bp.le
  have seed := strict_cell_two haar hl hh bp u small
  have p := slab_propagate haar hl hh bp.le _ seed hn fit
  have eq := cellPoint_profile (β := β) (l := l) haar 1 n
  rw [← eq,one_pow,one_mul] at p
  exact p

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.separated_signal
