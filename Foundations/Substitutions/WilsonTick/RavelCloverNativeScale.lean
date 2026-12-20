import Foundations.Substitutions.WilsonTick.RavelCloverLatticeBand
import Foundations.Substitutions.WilsonTick.RavelNestedSquare

/-! # Normalizing the retained observable before the choice of a volume order -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Set Topology YangMills
open CloverSplit
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def raw (g : GaugeGroup) (slope : ℝ) (N p n : ℕ) :=
  let W := ravelWilsonFamily g slope
  cloverF (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar) n

def levels (g : GaugeGroup) (slope : ℝ) (N p : ℕ) : Set ℝ :=
  {z | ∃ s : ℝ, 0 < s ∧ s ≤ traceRadius ∧ 1 ≤ oddScale s N ∧
    z = zoomWeight s * raw g slope N p (oddAddress N s)}

def envelope (g : GaugeGroup) (slope : ℝ) (N p : ℕ) := sSup (levels g slope N p)

def scale (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  (Real.sqrt (envelope g slope N p))⁻¹

def read (g : GaugeGroup) (slope : ℝ) (N p n : ℕ) :=
  scale g slope N p ^ 2 * raw g slope N p n

def signal (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (r : ℝ) :=
  zoomWeight r * read g slope N p (oddAddress N r)

theorem dominated (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p, ∀ z ∈ levels g slope N p, z ≤ traceEnvelope g slope N := by
  obtain ⟨_,_,e⟩ := envelope_control hg hs
  filter_upwards [e] with N h p
  rintro _ ⟨s,h0,h1,hj,rfl⟩
  have a := address_fit (N := N) h0 h1
  have fit : oddScale s N+2 ≤ (p+1)*(N+2) := by
    unfold oddAddress at a
    have : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (by omega) (by omega)
    omega
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have nn := corr_nonneg false W.haar (ravel_lattice_even (g := g) slope N p)
    (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs.le N p) hj fit
  simp only [part,Bool.false_eq_true,if_false] at nn
  have le : raw g slope N p (oddAddress N s) ≤ ravelTwoPoint g slope N p (oddAddress N s) :=
    sub_nonneg.mp nn
  exact (mul_le_mul_of_nonneg_left le (zoomWeight_pos h0 (h1.trans_lt radius_lt)).le).trans
    (le_csSup h.1 (show _ ∈ traceLevels g slope N from ⟨p,s,h0,h1,hj,rfl⟩))

private theorem first_weight {D : ℝ} (hd : 9 ≤ D) :
    Real.log D ^ 2 ≤ D^8 * zoomWeight (3/D) := by
  have dp : 0 < D := by linarith
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 3^2)
    (by linarith : (3:ℝ)^2 ≤ D)
  rw [Real.log_pow] at h
  norm_num at h
  have b : Real.log D ≤ 2 * Real.log (3/D)⁻¹ := by
    rw [inv_div, Real.log_div dp.ne' (by norm_num)]
    linarith
  rw [zoomWeight,← mul_assoc,← mul_pow,mul_div_cancel₀ _ dp.ne']
  have l := Real.log_pos (by linarith : 1 < D)
  nlinarith [pow_le_pow_left₀ l.le b 2,sq_nonneg (Real.log (3/D)⁻¹)]


theorem scale_bounds (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ p,
      BddAbove (levels g slope N p) ∧ 0 < envelope g slope N p ∧
      traceNormalization g slope N ≤ scale g slope N p ∧
      scale g slope N p ^ 2 ≤ K * ((N:ℝ)+2)^8 := by
  obtain ⟨_,_,b,hb,lo⟩ := lattice_bounds hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have shrink : Tendsto (fun i : ℕ => 3/((i:ℝ)+2)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨slope^2/b,by positivity,?_⟩
  filter_upwards [lo,env,dominated hg hs,shrink.eventually (gt_mem_nhds radius_pos),
    eventually_ge_atTop (7:ℕ)] with N low top dom small hn p
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have hd : 9 ≤ D := by unfold D; exact_mod_cast (show 9 ≤ N+2 by omega)
  have idx : oddScale (3/D) N = 1 := by
    change ⌊3/D * D / 2⌋₊ = 1
    rw [div_mul_cancel₀ _ dp.ne']
    norm_num
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have fit : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (by omega) (by omega)
  have mono : raw g slope N p 5 ≤ raw g slope N p 3 :=
    corr_antitone true W.haar (ravel_lattice_even (g := g) slope N p)
      (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs.le N p)
      (k := 1) (m := 2) le_rfl (by decide) (by omega)
  have seed : b ≤ (slope * Real.log D)^2 * raw g slope N p 5 := by
    simpa only [pow_zero,mul_one] using! ((low p).2 0 (by omega)).1
  have seed' := seed.trans (mul_le_mul_of_nonneg_left mono (sq_nonneg _))
  have pp := pos_of_mul_pos_right (hb.trans_le seed') (sq_nonneg _)
  have bd : BddAbove (levels g slope N p) := ⟨_,dom p⟩
  have mem : zoomWeight (3/D) * raw g slope N p 3 ∈ levels g slope N p :=
    ⟨3/D,by positivity,small.le,idx.ge,by rw [oddAddress,idx]⟩
  have le : zoomWeight (3/D) * raw g slope N p 3 ≤ envelope g slope N p := le_csSup bd mem
  have ep := (mul_pos (zoomWeight_pos (by positivity) (small.trans radius_lt)) pp).trans_le le
  have cap : envelope g slope N p ≤ traceEnvelope g slope N := csSup_le ⟨_,mem⟩ (dom p)
  refine ⟨bd,ep,inv_anti₀ (Real.sqrt_pos.mpr ep) (Real.sqrt_le_sqrt cap),?_⟩
  have w := (mul_le_mul_of_nonneg_right (first_weight hd) pp.le)
  have e := mul_le_mul_of_nonneg_left le (pow_nonneg dp.le 8)
  rw [mul_pow] at seed'
  rw [scale,inv_pow,Real.sq_sqrt ep.le,inv_le_iff_one_le_mul₀ ep]
  change 1 ≤ slope^2/b * D^8 * envelope g slope N p
  field_simp
  linarith [mul_le_mul_of_nonneg_left (show Real.log D^2 * raw g slope N p 3 ≤
    D^8 * envelope g slope N p by linarith) (sq_nonneg slope)]

theorem scale_exact (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p,
      (∀ s, 0 < s → s ≤ traceRadius → 1 ≤ oddScale s N → signal g slope N p s ≤ 1) ∧
      (∀ r < (1:ℝ), ∃ s, 0 < s ∧ s ≤ traceRadius ∧ 1 ≤ oddScale s N ∧
        r < signal g slope N p s) := by
  obtain ⟨_,_,h⟩ := scale_bounds hg hs
  filter_upwards [h] with N hi p
  obtain ⟨bd,pe,_⟩ := hi p
  have eq (s) : signal g slope N p s =
      (zoomWeight s * raw g slope N p (oddAddress N s)) / envelope g slope N p := by
    rw [signal,read,scale,inv_pow,Real.sq_sqrt pe.le]
    ring
  constructor
  · intro s h0 h1 hj
    rw [eq,div_le_iff₀ pe,one_mul]
    exact le_csSup bd ⟨s,h0,h1,hj,rfl⟩
  · intro r hr
    have ne : (levels g slope N p).Nonempty := by
      by_contra hn
      rw [envelope,Set.not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty] at pe
      exact lt_irrefl _ pe
    obtain ⟨z,⟨s,h0,h1,hj,rfl⟩,hz⟩ := exists_lt_of_lt_csSup ne
      (show r * envelope g slope N p < sSup (levels g slope N p) from
        mul_lt_of_lt_one_left pe hr)
    exact ⟨s,h0,h1,hj,by rw [eq,lt_div_iff₀ pe]; exact hz⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.scale_exact
