import Foundations.Substitutions.WilsonTick.RavelTraceUnwrap

/-! # Common normalization for the renormalized trace on every volume -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology
open scoped NNReal ENNReal
noncomputable section

def traceRadius := Real.exp (-1)

theorem radius_pos : 0 < traceRadius := Real.exp_pos _

theorem radius_lt : traceRadius < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

def traceLevels (g : GaugeGroup) (slope : ℝ) (N : ℕ) : Set ℝ :=
  {z | ∃ p : ℕ, ∃ s : ℝ, 0 < s ∧ s ≤ traceRadius ∧ 1 ≤ oddScale s N ∧
    z = zoomWeight s * ravelTwoPoint g slope N p (2*oddScale s N+1)}

def traceEnvelope (g : GaugeGroup) (slope : ℝ) (N : ℕ) :=
  sSup (traceLevels g slope N)

def traceNormalization (g : GaugeGroup) (slope : ℝ) (N : ℕ) :=
  (Real.sqrt (traceEnvelope g slope N))⁻¹

variable {g : GaugeGroup} {slope : ℝ}

theorem uniform_raw_bound (g : GaugeGroup) (hs : 0 < slope) :
    ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ p n,
      (slope * Real.log ((N:ℝ)+2)/2)^2 * ravelTwoPoint g slope N p n ≤ K := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  obtain ⟨K, hK, bound⟩ := wilson_trace_action_covariance_bound g C.haar
  refine ⟨K,hK,?_⟩
  have hmesh : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hcoupling : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hmesh).const_mul_atTop hs
  have hsmall : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hratio : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero, Function.comp_apply] using (hsmall.comp hmesh).const_mul slope
  filter_upwards [hcoupling.eventually_ge_atTop 2, hratio.eventually (gt_mem_nhds zero_lt_one)] with
    N hN hr p n
  have hβ : slope * Real.log ((N : ℝ) + 2) ≤ (N : ℝ) + 2 :=
    (div_le_one (by positivity)).1 hr.le
  let l := ravelLattice g slope N p
  have hlen : (N : ℝ) + 2 ≤ (l.val : ℝ) := by
    change (N : ℝ) + 2 ≤ ((C.period p * C.denominator N).val : ℝ)
    have hcp : 1 ≤ (C.period p).val := (C.period p).pos
    have hdn : (C.denominator N).val = N + 2 := rfl
    rw [PNat.mul_coe, hdn]
    exact_mod_cast le_mul_of_one_le_left (Nat.zero_le (N + 2)) hcp
  have h := bound l ((p + 1) * (N + 2)) (ravel_lattice_even slope N p) (ravel_h_ge N p)
    (slope * Real.log ((N : ℝ) + 2)) hN (hβ.trans hlen) 0 (tsite l n)
  exact h


theorem envelope_control (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ K > 0, ∀ᶠ N : ℕ in atTop,
      BddAbove (traceLevels g slope N) ∧ 0 < traceEnvelope g slope N ∧
      0 < traceNormalization g slope N ∧
      (slope * Real.log ((N:ℝ)+2)/2)^2 ≤ K * traceNormalization g slope N ^ 2 := by
  obtain ⟨K,hk,b⟩ := uniform_raw_bound g hs
  have hw := zoomWeight_pos radius_pos radius_lt
  refine ⟨zoomWeight traceRadius*K,mul_pos hw hk,?_⟩
  filter_upwards [b,ravel_trace_strict hg hs,
    oddScale_eventually radius_pos (p := 0) (by simpa using radius_lt)] with N h hp hn
  let D := slope * Real.log ((N:ℝ)+2)/2
  have hd : 0 < D := half_pos (mul_pos hs (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])))
  have ub : ∀ z ∈ traceLevels g slope N, z ≤ zoomWeight traceRadius*K/D^2 := by
    rintro z ⟨p,s,h0,h1,_,rfl⟩
    have ws := zoomWeight_pos h0 (h1.trans_lt radius_lt)
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    rw [mul_assoc,mul_comm _ (D^2)]
    exact (mul_le_mul_of_nonneg_left (h p _) ws.le).trans
      (mul_le_mul_of_nonneg_right (zoomWeight_mono h0 h1 le_rfl) hk.le)
  have bd : BddAbove (traceLevels g slope N) := ⟨_,ub⟩
  let j := 2*oddScale traceRadius N + 1
  have fit : j+2 ≤ (ravelLattice g slope N 0).val := by
    rw [show (ravelLattice g slope N 0).val = _ from ravel_lattice_even slope N 0]
    unfold j
    omega
  have pos := mul_pos hw (hp 0 j (by unfold j; omega) fit).1
  have mem : zoomWeight traceRadius * ravelTwoPoint g slope N 0 j ∈ traceLevels g slope N :=
    ⟨0,traceRadius,radius_pos,le_rfl,hn.1,rfl⟩
  have pe : 0 < traceEnvelope g slope N := pos.trans_le (le_csSup bd mem)
  have up : traceEnvelope g slope N ≤ zoomWeight traceRadius*K/D^2 := csSup_le ⟨_,mem⟩ ub
  refine ⟨bd,pe,by unfold traceNormalization; positivity,?_⟩
  rw [traceNormalization,inv_pow,Real.sq_sqrt pe.le,← div_eq_mul_inv,le_div_iff₀ pe]
  rw [mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos hd)).mp up

theorem envelope_exact (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N : ℕ in atTop,
      (∀ p s, 0 < s → s ≤ traceRadius → 1 ≤ oddScale s N →
        zoomWeight s * ravelTraceSample g slope (traceNormalization g slope) N p s ≤ 1) ∧
      (∀ r < (1:ℝ), ∃ p s, 0 < s ∧ s ≤ traceRadius ∧ 1 ≤ oddScale s N ∧
        r < zoomWeight s * ravelTraceSample g slope (traceNormalization g slope) N p s) := by
  obtain ⟨_,_,e⟩ := envelope_control hg hs
  filter_upwards [e] with N h
  have pe := h.2.1
  have eq (p s) : zoomWeight s * ravelTraceSample g slope (traceNormalization g slope) N p s =
      (zoomWeight s * ravelTwoPoint g slope N p (2*oddScale s N+1)) / traceEnvelope g slope N := by
    rw [ravelTraceSample,traceNormalization,inv_pow,Real.sq_sqrt pe.le]
    ring
  constructor
  · intro p s h0 h1 hj
    rw [eq,div_le_iff₀ pe,one_mul]
    exact le_csSup h.1 ⟨p,s,h0,h1,hj,rfl⟩
  · intro r hr
    have ne : (traceLevels g slope N).Nonempty := by
      by_contra hn
      rw [traceEnvelope,Set.not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty] at pe
      exact lt_irrefl _ pe
    obtain ⟨z,⟨p,s,h0,h1,hj,rfl⟩,hz⟩ := exists_lt_of_lt_csSup ne
      (show r * traceEnvelope g slope N < sSup (traceLevels g slope N) from
        mul_lt_of_lt_one_left pe hr)
    exact ⟨p,s,h0,h1,hj,by rw [eq,lt_div_iff₀ pe]; exact hz⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.envelope_exact
