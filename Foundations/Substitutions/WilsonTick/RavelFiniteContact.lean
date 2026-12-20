import Foundations.Substitutions.WilsonTick.RavelContactCells

/-! # The finite response is carried off the identity neighborhood -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module Topology
noncomputable section

section Algebra
open scoped Matrix.Norms.Frobenius
attribute [local instance] YM.Gauge.frobInner

namespace ContactSplit
variable {G : YM.Gauge} (S : ContactSplit G)

def finiteDefect (P : G.El) := inner ℝ (G.mat P - 1) S.Q

theorem finiteDefect_channels (P : G.El) :
    S.finiteDefect P = ∑ i : Fin S.m, (S.contact (.inr i) P - S.contact (.inr i) 1) := by
  rw [finiteDefect,S.finite]
  apply Finset.sum_congr rfl
  intro i _
  rw [contact,contact,G.mat_one,← inner_sub_left,← mul_sub]
  rfl

theorem fixed_exp (v : G.Color) :
    star S.Q * NormedSpace.exp (G.colorMat v) = star S.Q := by
  have h := congrArg star (S.fixed v)
  rw [star_mul,G.colorMat_skew,mul_neg,star_zero,neg_eq_zero] at h
  let f (t : ℝ) := star S.Q * NormedSpace.exp (t • G.colorMat v)
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have a := (hasDerivAt_exp_smul_const' (G.colorMat v) t).const_mul (star S.Q)
    rw [← mul_assoc,h,zero_mul] at a
    exact a
  have eq := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simpa [f] using eq

theorem finiteDefect_exp_mul (v : G.Color) (P : G.El) :
    S.finiteDefect (G.lieExp v * P) = S.finiteDefect P := by
  change ((G.mat (G.lieExp v * P) - 1) * star S.Q).trace.re =
    ((G.mat P - 1) * star S.Q).trace.re
  rw [Matrix.trace_mul_comm,Matrix.trace_mul_comm (G.mat P - 1),G.mat_mul,
    G.mat_lieExp,mul_sub,mul_sub,← mul_assoc,S.fixed_exp]

theorem finiteDefect_exp (v : G.Color) : S.finiteDefect (G.lieExp v) = 0 := by
  have h := S.finiteDefect_exp_mul v 1
  rw [mul_one,finiteDefect,finiteDefect,G.mat_one,sub_self,inner_zero_left] at h
  exact h

theorem finiteDefect_continuous : Continuous S.finiteDefect :=
  (G.continuous_mat.sub continuous_const).inner continuous_const


private theorem fixed_pair (B : G.Mat) : inner ℝ (S.Q*B) (1-S.Q) = 0 := by
  rw [inner_sub_right,S.infinitesimal]
  simp only [← mul_assoc,S.fixed,zero_mul,inner_zero_left,Finset.sum_const_zero,zero_add,sub_self]

theorem projection_law : star S.Q * S.Q = S.Q := by
  let A := (1 - star S.Q) * S.Q
  have e := S.fixed_pair (star A)
  change (S.Q * star A * star (1-S.Q)).trace.re = 0 at e
  rw [star_sub,star_one,Matrix.trace_mul_comm,← mul_assoc] at e
  have z : A = 0 := inner_self_eq_zero.mp (show inner ℝ A A = 0 from e)
  unfold A at z
  rw [sub_mul,one_mul,sub_eq_zero] at z
  exact z.symm

theorem selfadjoint : star S.Q = S.Q := by
  have h := congrArg star S.projection_law
  rw [star_mul,star_star,S.projection_law] at h
  exact h.symm

theorem finiteDefect_energy (P : G.El) :
    -2 * S.finiteDefect P = ‖G.mat P * S.Q - S.Q‖^2 := by
  have q : S.Q*S.Q = S.Q := by simpa only [S.selfadjoint] using S.projection_law
  have e (B : G.Mat) : inner ℝ (B*S.Q) S.Q = inner ℝ B S.Q := by
    change (B*S.Q*star S.Q).trace.re = (B*star S.Q).trace.re
    rw [S.selfadjoint,mul_assoc,q]
  have h := e 1
  rw [one_mul,real_inner_self_eq_norm_sq] at h
  rw [finiteDefect,inner_sub_left,← h,norm_sub_sq_real,
    YM.Gauge.mul_frob_eq _ _ (G.mat_star_mul P),e]
  ring

theorem finiteDefect_bound (P : G.El) :
    |S.finiteDefect P| ≤ (G.repDim:ℝ) * G.price P := by
  let A := G.mat P - 1
  have e := S.finiteDefect_energy P
  rw [show G.mat P * S.Q - S.Q = A*S.Q by unfold A; rw [sub_mul,one_mul]] at e
  have b : ‖A*S.Q‖^2 ≤ ‖A‖^2 := by
    have h : inner ℝ A (A*S.Q) = ‖A*S.Q‖^2 := by
      rw [← real_inner_self_eq_norm_sq]
      change (A * star (A*S.Q)).trace.re = (A*S.Q * star (A*S.Q)).trace.re
      rw [star_mul,← mul_assoc,← mul_assoc,mul_assoc A S.Q (star S.Q),
        S.selfadjoint,show S.Q*S.Q = S.Q by simpa only [S.selfadjoint] using S.projection_law]
    have r := sq_nonneg ‖A - A*S.Q‖
    rw [norm_sub_sq_real,h] at r
    linarith
  have c := G.chord_price P
  change (‖A‖ / Real.sqrt G.repDim)^2 = 2 * G.price P at c
  have hp : (0:ℝ) < G.repDim := by exact_mod_cast G.dimPos
  rw [div_pow,Real.sq_sqrt hp.le,div_eq_iff hp.ne'] at c
  rw [abs_of_nonpos (by linarith [sq_nonneg ‖A*S.Q‖] : S.finiteDefect P ≤ 0)]
  linarith

end ContactSplit
end Algebra

variable {g : GaugeGroup} {l : ℕ+}
section Local
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem finiteDefect_threshold (g : GaugeGroup) :
    ∃ δ > 0, ∀ P : g.image, holonomyEnergy P < δ →
      ∀ S : ContactSplit (gaugeCore g), S.finiteDefect P = 0 := by
  obtain ⟨A,hA,he⟩ := group_near_one g
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hA
  let c := 2 * (((g.n + 1 : ℕ) : ℝ) ^ 2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨r^2/c,by positivity,fun P hp S => ?_⟩
  have w := (lt_div_iff₀ hc).mp hp
  rw [mul_comm] at w
  have bound := (opNorm_sq_le_holonomyEnergy P).trans_lt w
  have h : gm g P ∈ Metric.ball (1 : MatC g.n) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    nlinarith [norm_nonneg (gm g P - 1)]
  obtain ⟨X,hX,eq⟩ := he (gm g P) ⟨P,rfl⟩ (hs h)
  let G := gaugeCore g
  have mem : X ∈ G.lie := by rw [show G.lie = g.lieAlgebra from gaugeCore_lie g]; exact hX
  let v := G.colorIso.symm ⟨X,mem⟩
  have ex : G.lieExp v = P := by
    apply G.mat_injective
    rw [G.mat_lieExp,show G.colorMat v = X from congrArg Subtype.val (G.colorIso.apply_symm_apply ⟨X,mem⟩)]
    exact eq
  exact ex ▸ S.finiteDefect_exp v

end Local

def residualPrice (S : ContactSplit (gaugeCore g)) (u : g.image) :=
  -S.finiteDefect u / ((gaugeCore g).repDim : ℝ)

open scoped Matrix.Norms.Frobenius in
theorem residualPrice_bounds (S : ContactSplit (gaugeCore g)) (u : g.image) :
    0 ≤ residualPrice S u ∧ residualPrice S u ≤ holonomyEnergy u := by
  have hp : (0:ℝ) < (gaugeCore g).repDim := Nat.cast_pos.mpr (gaugeCore g).dimPos
  have h : S.finiteDefect u ≤ 0 := by
    have a := S.finiteDefect_energy u
    have b := sq_nonneg ‖(gaugeCore g).mat u * S.Q - S.Q‖
    linarith
  have k := S.finiteDefect_bound u
  rw [abs_of_nonpos h,mul_comm] at k
  exact ⟨div_nonneg (neg_nonneg.mpr h) hp.le,(div_le_iff₀ hp).mpr k⟩

/-- Unconditional exponential suppression of the price in the part fixed by
the Lie algebra. The constants are uniform over all choices of dual probes. -/
theorem residualPrice_mean (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ δ > 0, ∃ D > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val:ℝ) → ∀ (x : Site l) (d : Directions)
        (S : ContactSplit (gaugeCore g)),
        (∫ U, residualPrice S (plaquette U x d.val.1 d.val.2) ∂wilsonLaw g l β haar) ≤
          2 * Real.exp (D - β/2 * δ) := by
  obtain ⟨δ,hδ,cut⟩ := finiteDefect_threshold g
  obtain ⟨D,hD,h⟩ := wilson_plaquette_exponential_moment g haar
  refine ⟨δ,hδ,D,hD,fun l m hl hm β hb hL x d S => ?_⟩
  let μ := wilsonLaw g l β haar
  let P (U : Configuration g l) := plaquette U x d.val.1 d.val.2
  let c := 2 / Real.exp (β/2 * δ)
  have cp : 0 < c := by unfold c; positivity
  have a : Continuous (fun U => residualPrice S (P U)) :=
    (S.finiteDefect_continuous.comp (plaquette_continuous x d.val.1 d.val.2)).neg.div_const _
  have b : Continuous (fun U : Configuration g l => c * Real.exp (β/2 * plaqEnergy x d U)) :=
    (Real.continuous_exp.comp ((plaqEnergy_continuous _ _).const_mul _)).const_mul _
  have pt (U : Configuration g l) : residualPrice S (P U) ≤ c * Real.exp (β/2 * plaqEnergy x d U) := by
    rcases lt_or_ge (holonomyEnergy (P U)) δ with small|large
    · have z : residualPrice S (P U) = 0 := by
        unfold residualPrice
        erw [cut (P U) small S,neg_zero,zero_div]
      rw [z]
      positivity
    have hle : residualPrice S (P U) ≤ 2 :=
      (residualPrice_bounds S (P U)).2.trans ((gaugeCore g).price_range (P U)).2
    apply hle.trans
    have eq : c * Real.exp (β/2 * δ) = 2 := div_mul_cancel₀ _ (Real.exp_pos _).ne'
    exact eq.ge.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left large (by linarith : 0 ≤ β/2))) cp.le)
  apply (integral_mono (a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) pt).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (h l m hl hm β hb hL x d) cp.le).trans_eq
  unfold c
  rw [Real.exp_sub]
  ring

section Orbit
open scoped Matrix.Norms.Frobenius
variable (S : ContactSplit (gaugeCore g))

def finiteOrbit (P : g.image) := (gaugeCore g).mat P * S.Q

theorem finiteOrbit_local : IsLocallyConstant (finiteOrbit S) := by
  obtain ⟨δ,hδ,h⟩ := finiteDefect_threshold g
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro P
  let G := gaugeCore g
  have hc : Continuous (fun V : g.image => G.price (P⁻¹ * V)) :=
    G.continuous_price.comp (continuous_const.mul continuous_id)
  have small : ∀ᶠ V : g.image in 𝓝 P, G.price (P⁻¹ * V) < δ := by
    apply hc.continuousAt.eventually (gt_mem_nhds _)
    change G.price (P⁻¹ * P) < δ
    rw [inv_mul_cancel]
    exact G.price_one.trans_lt hδ
  filter_upwards [small] with V hv
  have hz := h (P⁻¹ * V) hv S
  have he := S.finiteDefect_energy (P⁻¹ * V)
  rw [hz,mul_zero] at he
  have e : G.mat (P⁻¹ * V) * S.Q = S.Q :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm))
  have eq : G.mat P * G.mat (P⁻¹ * V) = G.mat V :=
    (G.mat_mul P (P⁻¹ * V)).symm.trans (congrArg G.mat (mul_inv_cancel_left P V))
  change G.mat V * S.Q = G.mat P * S.Q
  rw [← eq,mul_assoc,e]

theorem finiteOrbit_finite : (Set.range (finiteOrbit S)).Finite :=
  (finiteOrbit_local S).range_finite

theorem connected_defect_zero [PreconnectedSpace g.image] (P : g.image) :
    S.finiteDefect P = 0 := by
  have eq := (finiteOrbit_local S).apply_eq_of_preconnectedSpace P 1
  have h : finiteOrbit S 1 = S.Q := by
    change (gaugeCore g).mat 1 * S.Q = _
    rw [(gaugeCore g).mat_one,one_mul]
  have z := S.finiteDefect_energy P
  change -2 * S.finiteDefect P = ‖finiteOrbit S P - S.Q‖^2 at z
  rw [eq,h,sub_self,norm_zero] at z
  linarith

end Orbit

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.finiteDefect_threshold
#print axioms Foundations.Substitutions.WilsonTick.residualPrice_mean

#print axioms Foundations.Substitutions.WilsonTick.finiteOrbit_finite
#print axioms Foundations.Substitutions.WilsonTick.connected_defect_zero
