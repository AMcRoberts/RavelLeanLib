import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodSaturation

/-! # How the thermal scale interacts with the target short-distance law -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


theorem axial_ceiling (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > 0, ∀ᶠ N in atTop, ∀ p t, 0 < t → t ≤ traceRadius →
      atTime g slope N p t ≤ (C * factorRatio g slope N p)^2 := by
  obtain ⟨C,cp,bd⟩ := moment_ceiling hg hs
  refine ⟨C,cp,?_⟩
  filter_upwards [bd,axial_eq hg hs] with N cap eq p t tp tr
  let l := ravelLattice g slope N p
  let k := oddAddress N t
  have kp : 0 < k := Nat.succ_pos _
  have small : k < l.val := by
    have le : k ≤ N+2 := address_fit tp tr
    have u : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (by omega) (by omega)
    rw [show l.val = _ from ravel_lattice_even (g := g) slope N p]
    omega
  have ne : tsite l k ≠ 0 := by
    intro e
    have q := siteTime_tsite small
    rw [e] at q
    have z : siteTime (0 : Site l) = 0 := by simp [siteTime]
    omega
  have inj : Function.Injective (![tsite l k,0] : Fin 2 → Site l) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [ne,Ne.symm ne]
  have a := (Complex.re_le_norm _).trans (cap p 2 _ inj)
  change axial g slope 1 N p k ≤ _ at a
  rw [eq,one_pow,one_mul,cost_factor] at a
  exact a

theorem bounded_axis (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (h : ¬ Tendsto (fun a : ℕ × ℕ => factorRatio g slope (m a.2) (o a.1)) nested atTop) :
    ∃ B : ℝ, ∀ t, 0 < t → t ≤ traceRadius → G t ≤ B := by
  obtain ⟨C,cp,bd⟩ := axial_ceiling hg hs
  rw [tendsto_atTop] at h
  obtain ⟨b,bad⟩ := not_forall.mp h
  refine ⟨(C*b)^2,fun t tp tr => ?_⟩
  by_contra! gt
  apply bad
  filter_upwards [(L.meshMono.tendsto_atTop.comp nested_mesh).eventually bd,
    (time_limit L t tp).eventually (lt_mem_nhds gt)] with a cap big
  apply le_of_not_gt
  intro lt
  exact big.not_ge ((cap _ t tp tr).trans
    (pow_le_pow_left₀ (mul_nonneg cp.le (ratio_nn g hs _ _))
      (mul_le_mul_of_nonneg_left lt.le cp.le) _))

theorem thermal_alternative (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (h : ¬ Tendsto (fun a : ℕ × ℕ => factorRatio g slope (m a.2) (o a.1)) nested atTop) :
    (∃ t, 0 < t ∧ G t ≠ 0) ∧
    Tendsto (fun t => zoomWeight t * G t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have tiny : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ traceRadius :=
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds radius_pos))
  have decay : Tendsto zoomWeight (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have z := (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<4 by norm_num)).pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at z
    refine z.congr fun r => ?_
    rw [zoomWeight,Real.log_inv,Real.rpow_ofNat]
    ring
  constructor
  · by_contra! zero
    obtain ⟨r,hr,one,_⟩ := normalized_escape hg hs L zero
    obtain ⟨C,cp,bd⟩ := axial_ceiling hg hs
    apply h
    apply tendsto_atTop.mpr
    intro b
    have low := (decay.comp hr).mul_const ((C*b)^2)
    rw [zero_mul] at low
    filter_upwards [hr.eventually tiny,(L.meshMono.tendsto_atTop.comp nested_mesh).eventually bd,
      (low.eventually_lt one zero_lt_one)] with a ht cap big
    apply le_of_not_gt
    intro lt
    have le := (cap (o a.1) _ ht.1 ht.2).trans
      (pow_le_pow_left₀ (mul_nonneg cp.le (ratio_nn g hs _ _))
        (mul_le_mul_of_nonneg_left lt.le cp.le) _)
    exact big.not_ge (mul_le_mul_of_nonneg_left le
      (zoomWeight_pos ht.1 (ht.2.trans_lt radius_lt)).le)
  · obtain ⟨B,b⟩ := bounded_axis hg hs L h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using decay.mul_const B) ?_ ?_
    · filter_upwards [tiny] with t ht
      exact mul_nonneg (zoomWeight_pos ht.1 (ht.2.trans_lt radius_lt)).le
        (limit_order L hs ht.1 le_rfl).1
    · filter_upwards [tiny] with t ht
      exact mul_le_mul_of_nonneg_left (b t ht.1 ht.2)
        (zoomWeight_pos ht.1 (ht.2.trans_lt radius_lt)).le

theorem required_ratio (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {a : ℝ} (pos : 0 < a)
    (h : Tendsto (fun t => zoomWeight t * G t) (𝓝[>] (0:ℝ)) (𝓝 a)) :
    Tendsto (fun z : ℕ × ℕ => factorRatio g slope (m z.2) (o z.1)) nested atTop := by
  by_contra bad
  exact pos.ne (tendsto_nhds_unique (thermal_alternative hg hs L bad).2 h)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.required_ratio
