import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVConvergence

/-! # The unmatched Wilson integral controls comparison at a physical cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

theorem error_triangle {X Y Z : ℝ → ℝ} (x : Integrable (critical X) timeLaw)
    (y : Integrable (critical Y) timeLaw) (z : Integrable (critical Z) timeLaw) :
    errorMass X Y ≤ errorMass X Z + errorMass Y Z := by
  unfold errorMass
  have a : Integrable (fun t => |critical X t-critical Z t|) timeLaw := (x.sub z).abs
  have b : Integrable (fun t => |critical Y t-critical Z t|) timeLaw := (y.sub z).abs
  rw [← integral_add a b]
  apply integral_mono (x.sub y).abs (a.add b)
  intro t
  change |critical X t-critical Y t| ≤ |critical X t-critical Z t| + |critical Y t-critical Z t|
  rw [abs_sub_comm (critical Y t) (critical Z t)]
  exact abs_sub_le _ _ _

theorem matched_grids (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    Tendsto (fun z => errorMass (sample g slope m o z.1) (sample g slope m o z.2))
      (nested ×ˢ nested) (𝓝 0) := by
  obtain ⟨z,intg,lim⟩ := critical_convergence hg hs L
  have h := (lim.comp (tendsto_fst (g := nested))).add (lim.comp tendsto_snd)
  rw [zero_add] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _
  filter_upwards [tendsto_fst.eventually intg,tendsto_snd.eventually intg] with a x y
  exact error_triangle x y z

theorem matched_cut (hs : 0 < slope)
    (left : Regular g slope N p) (right : Regular g slope A B) (le : N ≤ A)
    (i₁ : Integrable (critical (atTime g slope N p)) timeLaw)
    (i₂ : Integrable (critical (atTime g slope A B)) timeLaw)
    (sm : s ∈ Ioc (0:ℝ) traceRadius) {d : ℝ} (dp : 0 < d) (fit : s+s*d ≤ traceRadius)
    (wide : 8 ≤ s*((N:ℝ)+2)) :
    |pairedRead g slope N p A B s s| ≤
      1024*d + 2048*(s*((N:ℝ)+2))⁻¹ +
      (Real.log s⁻¹)^2 * errorMass (atTime g slope N p) (atTime g slope A B) / d := by
  let X := atTime g slope N p
  let Y := atTime g slope A B
  let L := (Real.log s⁻¹)^2
  let P := pairedRead g slope N p A B s
  let T := s+s*d
  have sp := sm.1
  have st : s ≤ T := le_add_of_nonneg_right (mul_pos sp dp).le
  let c := |P s|-driftPrice N s T
  have ln : 0 ≤ L := sq_nonneg _
  have point (x) (hx : x ∈ Ioc s T) :
      c ≤ s*L*|critical X x-critical Y x| := by
    have a : |P s-P x| ≤ driftPrice N s T := by
      apply (paired_shift hs left right le sm hx.1.le (hx.2.trans fit) wide).trans
      unfold driftPrice
      gcongr
      exact hx.2
    apply le_trans (b := |P x|)
    · unfold c
      linarith only [a,abs_sub_abs_le_abs_sub (P s) (P x)]
    change |zoomWeight s*(X x-Y x)| ≤ s*L*|x^7*X x-x^7*Y x|
    have xp := sp.trans hx.1
    rw [← mul_sub,abs_mul,abs_mul,abs_of_pos (zoomWeight_pos sp (sm.2.trans_lt radius_lt)),
      abs_of_pos (pow_pos xp _),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    change s^8*L ≤ _
    rw [show s^8*L=s*L*s^7 by ring]
    gcongr
    exact hx.1.le
  have sub : Ioc s T ⊆ Ioc 0 traceRadius := Ioc_subset_Ioc sp.le fit
  have h : IntegrableOn (fun x => |critical X x-critical Y x|) (Ioc 0 traceRadius) :=
    (i₁.sub i₂).abs
  have pay := setIntegral_mono_set h (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall sub)
  have e := setIntegral_mono_on (μ := volume) (integrableOn_const (C := c) measure_Ioc_lt_top.ne)
    ((h.mono_set sub).const_mul (s*L)) measurableSet_Ioc point
  rw [setIntegral_const,Real.volume_real_Ioc_of_le st,smul_eq_mul,integral_const_mul] at e
  have u := e.trans (mul_le_mul_of_nonneg_left pay (mul_nonneg sp.le ln))
  have v : c*d ≤ L*errorMass X Y := by
    apply le_of_mul_le_mul_left _ sp
    rw [← mul_assoc s L]
    exact le_trans (by unfold T; ring_nf; exact le_rfl : s*(c*d) ≤ (T-s)*c) u
  have w : driftPrice N s T = 1024*d+2048*(s*((N:ℝ)+2))⁻¹ := by
    unfold T driftPrice
    field_simp
    ring
  rw [← w,add_comm,← sub_le_iff_le_add]
  exact (le_div_iff₀ dp).mpr v

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.matched_cut
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.matched_grids
