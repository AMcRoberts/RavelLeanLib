import Foundations.Substitutions.WilsonTick.RavelMovingSlowSpan

/-! # Resolution required to retain a nonvanishing normalized trace pairing -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {s : ℝ} {r : ℕ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (S : ContactSplit (gaugeCore g))

def carrierPair (L : ℕ+) (s : ℝ) (t m M : ℕ) :=
  ∫ U, fineTrace g L s haar (fun _ => t) M U *
    movingPrice S (dyadicDown L m M U) ∂fineLaw haar L s M

section
open scoped Matrix.Norms.Frobenius
attribute [local instance] YM.Gauge.frobInner

theorem moving_ordered_slow (hg : g.IsSimple) (hs : 0 < s)
    (len : ∀ j, 1 < (dyadicLen L j).val) (t m : ℕ → ℕ) (hr : 0 < r)
    (sep : SeparatedLevels m r) :
    Tendsto (fun M => carrierPair haar S L s (t M) (m M) M) atTop (𝓝 0) := by
  let d := ((gaugeCore g).repDim : ℝ)
  let c := inner ℝ (1-S.Q) (1:(gaugeCore g).Mat)
  let F := nativeFineRead haar hg hs L t
  have h := (moving_scale_slow hs len hr sep F S).div_const (-d)
  rw [zero_div] at h
  refine h.congr fun M => ?_
  let μ := fineLaw haar L s M
  let H := fun U : Configuration g (dyadicLen L M) => movingPrice S (dyadicDown L (m M) M U)
  let X := fineTrace g L s haar t M
  have cx : Continuous X := fineTrace_cont _ _ _ _
  have ch : Continuous H := (movingPrice_cont S).comp (dyadicDown_continuous _ _ _)
  have a : Integrable (fun U => c*X U) μ := (wilsonRealInt cx).const_mul _
  have b : Integrable (fun U => d*(X U*H U)) μ := (wilsonRealInt (cx.mul ch)).const_mul _
  have eq (U) : F.value M U * linkProbe g (dyadicLen L (m M)) (1-S.Q) (dyadicDown L (m M) M U) =
      c * X U - d * (X U * H U) := by
    rw [price_probe]
    change X U * (c - d * H U) = _
    ring
  have z : (∫ U, X U ∂μ) = 0 := fineTrace_zero _ _ _ _
  unfold finePair carrierPair
  simp_rw [eq]
  rw [integral_sub a b,integral_const_mul,integral_const_mul,z,mul_zero,zero_sub]
  have dp : d ≠ 0 := Nat.cast_ne_zero.mpr (gaugeCore g).dimPos.ne'
  change -(d*(∫ U, X U*H U ∂μ))/(-d) = ∫ U, X U*H U ∂μ
  field_simp


end

theorem uniform_moving_loss (hg : g.IsSimple) (hs : 0 < s)
    (len : ∀ j, 1 < (dyadicLen L j).val) (hr : 2 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ t m, M ≤ r*(M-m-40*r) →
      |carrierPair haar S L s t m M| < ε := by
  classical
  let bad := fun M => ∃ t m, M ≤ r*(M-m-40*r) ∧ ε ≤ |carrierPair haar S L s t m M|
  let t := fun M => if h : bad M then h.choose else 0
  let m := fun M => if h : bad M then h.choose_spec.choose else 0
  have evil (M) (h : bad M) :
      M ≤ r*(M-m M-40*r) ∧ ε ≤ |carrierPair haar S L s (t M) (m M) M| := by
    simpa only [t,m,dif_pos h] using h.choose_spec.choose_spec
  have sep : SeparatedLevels m r := by
    filter_upwards [eventually_ge_atTop (80*r)] with M hM
    by_cases h : bad M
    · exact (evil M h).1
    · rw [show m M = 0 by simp [m,h],Nat.sub_zero]
      exact le_trans (by omega : M ≤ 2*(M-40*r)) (Nat.mul_le_mul_right _ hr)
  have h := moving_ordered_slow haar S hg hs len t m (by omega) sep
  filter_upwards [h.abs.eventually (gt_mem_nhds (by simpa using he : |(0:ℝ)| < ε))]
    with M small u j fit
  by_contra! hi
  exact (not_le_of_gt small) (evil M ⟨u,j,fit,hi⟩).2

theorem fractional_loss (hg : g.IsSimple) (hs : 0 < s)
    (len : ∀ j, 1 < (dyadicLen L j).val) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ t m : ℕ, (m:ℝ) ≤ (1-δ)*M →
      |carrierPair haar S L s t m M| < ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 2 (2/δ))
  have h2 : 2 ≤ r := by exact_mod_cast (le_max_left _ _).trans hr.le
  have hq := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hr.le)
  filter_upwards [uniform_moving_loss haar S hg hs len h2 he,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (40*r*r)] with M b hM t m h
  apply b
  have hm : 40*(r:ℝ)*r ≤ M := hM
  have k : (M:ℝ) ≤ r * ((M:ℝ)-m-40*r) := by
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) M)]
  have z : (M:ℝ) ≤ r * (((M-m-40*r:ℕ):ℝ)) := by
    apply k.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have a : M ≤ M-m-40*r+ m+40*r := by omega
    have a' := Nat.cast_le (α := ℝ) |>.mpr a
    push_cast at a'
    linarith
  exact_mod_cast z

/-- A surviving pairing must track the full refinement depth, uniformly
in the placement of the fine trace. Depth is logarithmic in the inverse mesh. -/
theorem carrier_speed (hg : g.IsSimple) (hs : 0 < s)
    (len : ∀ j, 1 < (dyadicLen L j).val) {t m : ℕ → ℕ} {ε : ℝ} (he : 0 < ε)
    (keep : ∀ᶠ M : ℕ in atTop, m M ≤ M ∧ ε ≤ |carrierPair haar S L s (t M) (m M) M|) :
    Tendsto (fun M => (m M : ℝ)/M) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [fractional_loss haar S hg hs len (sub_pos.mpr ha) he,
      keep,eventually_gt_atTop (0:ℕ)] with M b h hp
    rw [lt_div_iff₀ (by positivity)]
    by_contra! le
    exact (not_lt_of_ge h.2) (b (t M) (m M) (by simpa using le))
  · intro a ha
    filter_upwards [keep,eventually_gt_atTop (0:ℕ)] with M h hp
    exact lt_of_le_of_lt ((div_le_one (by positivity : (0:ℝ)<M)).mpr
      (Nat.cast_le.mpr h.1)) ha

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.fractional_loss
#print axioms Foundations.Substitutions.WilsonTick.carrier_speed
