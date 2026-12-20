import Foundations.Substitutions.WilsonTick.RavelFaceExcess

/-! # Necessary orientation and scale of an escaping trace normalization -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m : ℕ → ℕ}

def axisCharge (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (d : Site (ravelLattice g slope N p)) (i : Axis) :=
  stripWidth N (axisTicks d i)^8 *
    |traceDisplacement g slope (traceNormalization g slope) N p d|

theorem fixed_ticks_bound (hg : g.IsSimple) (hs : 0 < slope) (k : ℕ) :
    ∃ B ≥ 0, ∀ᶠ N in atTop, ∀ p d i, axisTicks d i ≤ k →
      axisCharge g slope N p d i ≤ B := by
  obtain ⟨K,kp,b⟩ := normalization_upper hg hs
  refine ⟨(k:ℝ)^8*K*24^2,by positivity,?_⟩
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  filter_upwards [b] with N h p d i le
  have w : stripWidth N (axisTicks d i) ≤ (k:ℝ)/((N:ℝ)+2) :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by positivity))
  unfold axisCharge traceDisplacement
  dsimp only
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),← mul_assoc]
  apply mul_le_mul _ (uniform_slice_abs _ _ _) (abs_nonneg _) (by positivity)
  apply (mul_le_mul (pow_le_pow_left₀ (width_bounds _ _).1 w 8) h
    (sq_nonneg _) (by positivity)).trans_eq
  field_simp

theorem cost_escape (loss : Tendsto (fun n => pairRatio g slope (m n)) atTop (𝓝 0)) :
    Tendsto (fun n => boxCost g slope (m n)) atTop atTop := by
  have a : Tendsto (fun n => pairRatio g slope (m n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨loss,Eventually.of_forall fun _ => (ratio_range _ _ _).1⟩
  simpa only [Function.comp_def,pairRatio,inv_inv] using tendsto_inv_nhdsGT_zero.comp a

theorem spatial_escape (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (loss : Tendsto (fun n => pairRatio g slope (m n)) atTop (𝓝 0))
    (k : ℕ) {ε B : ℝ} (he : 0 < ε) (_hb : 0 < B) :
    ∀ᶠ u in atTop, ∃ p : ℕ, ∃ d : Site (ravelLattice g slope (m u) p), ∃ i : Axis,
      i ≠ timeAxis ∧ k < axisTicks d i ∧
      stripWidth (m u) (axisTicks d timeAxis) < ε * stripWidth (m u) (axisTicks d i) ∧
      B < axisCharge g slope (m u) p d i := by
  obtain ⟨T,tp,a⟩ := time_axis_cap hg hs
  obtain ⟨S,_,b⟩ := fixed_ticks_bound hg hs k
  let C := max (max T S) (max B (T/ε^8))
  filter_upwards [hm.tendsto_atTop.eventually a,hm.tendsto_atTop.eventually b,
    (cost_escape loss).eventually_gt_atTop (max 1 (4*C))] with u t s h
  obtain ⟨p,d,i,hi⟩ := axis_peak h
  change C < axisCharge g slope (m u) p d i at hi
  have l := (max_lt_iff.mp hi)
  have t' := max_lt_iff.mp l.1
  have b' := max_lt_iff.mp l.2
  refine ⟨p,d,i,?_,?_,?_,b'.1⟩
  · rintro rfl
    exact (not_lt_of_ge (t p d)) t'.1
  · exact lt_of_not_ge fun le => (not_lt_of_ge (s p d i le)) t'.2
  · by_contra! le
    have c := (div_lt_iff₀ (pow_pos he 8)).mp b'.2
    apply (not_lt_of_ge (t p d)) (c.trans_le ?_)
    unfold axisCharge
    rw [mul_comm _ (ε^8),← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg he.le (width_bounds _ _).1) le 8) (abs_nonneg _)

theorem axial_excess_required (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (loss : Tendsto (fun n => pairRatio g slope (m n)) atTop (𝓝 0))
    (k : ℕ) {ε B : ℝ} (he : 0 < ε) (hb : 0 < B) :
    ∀ᶠ u in atTop, ∃ p : ℕ, ∃ d : Site (ravelLattice g slope (m u) p), ∃ i : Axis,
      i ≠ timeAxis ∧ k < axisTicks d i ∧
      stripWidth (m u) (axisTicks d timeAxis) < ε * stripWidth (m u) (axisTicks d i) ∧
      ∃ f j, k < j ∧ axisTicks d i ≤ j+2 ∧ j ≤ axisTicks d i+2 ∧
        PlacedFace ((p+1)*(m u+2)) f j ∧ B * (1 + axisCharge g slope (m u) p (tsite _ j) timeAxis) <
          axialFace g slope (m u) p j f := by
  obtain ⟨T,tp,a⟩ := time_axis_cap hg hs
  let A := 18432 * (B * (1+T))
  have ap : 0 < A := by unfold A; positivity
  filter_upwards [hm.tendsto_atTop.eventually a,spatial_escape hg hs hm loss (k+4) he ap] with u t h
  obtain ⟨p,d,i,hi,dk,w,c⟩ := h
  obtain ⟨f,j,x,y,q,v⟩ := broad_to_face hs d i hi (by omega) (ap.trans c)
  refine ⟨p,d,i,hi,by omega,w,f,j,by omega,x,y,q,?_⟩
  have b : axisCharge g slope (m u) p (tsite _ j) timeAxis ≤ T := t _ _
  have e := c.trans_le v
  unfold A at e
  linarith [mul_le_mul_of_nonneg_left (add_le_add le_rfl b : 1 + _ ≤ 1 + T) hb.le]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.axial_excess_required
