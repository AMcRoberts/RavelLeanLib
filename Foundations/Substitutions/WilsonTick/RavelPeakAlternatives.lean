import Foundations.Substitutions.WilsonTick.RavelPeakTangent

/-! # A scale alternative for the original Wilson trace -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology
noncomputable section

variable {g : GaugeGroup} {slope : ℝ}

theorem peak_sequence (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ (p : ℕ → ℕ) (r : ℕ → ℝ),
      (∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius ∧ 1 ≤ oddScale (r i) i) ∧
      Tendsto (fun i => peakValue g slope i (p i) (r i)) atTop (𝓝 1) := by
  classical
  let b (i : ℕ) := 1 - 1/((i:ℝ)+2)
  have e := envelope_exact hg hs
  let good i := ∃ p : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧ 1 ≤ oddScale r i ∧
    b i < peakValue g slope i p r
  have h : ∀ᶠ i in atTop, good i := e.mono fun i hi =>
    hi.2 (b i) (sub_lt_self _ (by positivity))
  let p (i : ℕ) := if a : good i then a.choose else 0
  let r (i : ℕ) := if a : good i then a.choose_spec.choose else 1
  have event : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius ∧ 1 ≤ oddScale (r i) i ∧
      b i < peakValue g slope i (p i) (r i) := by
    filter_upwards [h] with i hi
    simpa only [p,r,dif_pos hi] using hi.choose_spec.choose_spec
  refine ⟨p,r,event.mono (fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩),?_⟩
  have lim : Tendsto b atTop (𝓝 1) := by
    have z : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [b,one_div,sub_zero,Pi.inv_apply] using z.inv_tendsto_atTop.const_sub (1:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    (event.mono fun _ hi => hi.2.2.2.le) ?_
  filter_upwards [event,e] with i hi he
  exact he.1 _ _ hi.1 hi.2.1 hi.2.2.1

private theorem bound_resolution {D s Z r C M K : ℝ}
    (hd : 1 < D) (hs : 0 < s) (hr : 0 < r) (lt : r < 1) (hf : 1 ≤ r*D)
    (hm : r*D ≤ M) (hk : 0 < K)
    (cost : (s*Real.log D/2)^2 * C ≤ K)
    (peak : 1/2 < zoomWeight r * (Z^2 * C)) :
    s^2/(8*M^8*K) * D^8 ≤ Z^2 := by
  have dp : 0 < D := by linarith
  have mp : 0 < M := lt_of_lt_of_le zero_lt_one (hf.trans hm)
  have wp := zoomWeight_pos hr lt
  have cp := pos_of_mul_pos_right (pos_of_mul_pos_right
    ((by norm_num : (0:ℝ) < 1/2).trans peak) wp.le) (sq_nonneg _)
  have lg := Real.log_le_log (inv_pos.mpr hr) ((inv_le_iff_one_le_mul₀ hr).mpr (by rw [mul_comm]; exact hf))
  have hlog := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr,lt⟩)
  have p : D^8 * zoomWeight r ≤ M^8 * Real.log D ^ 2 := by
    rw [zoomWeight,← mul_assoc,mul_comm (D^8),← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm 8)
      (pow_le_pow_left₀ hlog.le lg 2) (sq_nonneg _) (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (s^2*D^8) * (2 * (zoomWeight r * (Z^2*C))) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    _ = (D^8*zoomWeight r)*(2*s^2*Z^2*C) := by ring
    _ ≤ (M^8*Real.log D^2)*(2*s^2*Z^2*C) := mul_le_mul_of_nonneg_right p (by positivity)
    _ = (Z^2*(8*M^8))*((s*Real.log D/2)^2*C) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ Z^2*(8*M^8))).trans_eq (by ring)

theorem microscopic_scale (hs : 0 < slope)
    {p : ℕ → ℕ} {r : ℕ → ℝ}
    (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius ∧ 1 ≤ oddScale (r i) i)
    (peak : Tendsto (fun i => peakValue g slope i (p i) (r i)) atTop (𝓝 1))
    {M : ℝ} (bounded : ∀ᶠ i in atTop, resolution i (r i) ≤ M) :
    ∃ c > 0, ∀ᶠ i : ℕ in atTop, c * ((i:ℝ)+2)^8 ≤ traceNormalization g slope i ^ 2 := by
  obtain ⟨K,hk,raw⟩ := uniform_raw_bound g hs
  have mp : 0 < M := by
    obtain ⟨i,hi,hb⟩ := (hr.and bounded).exists
    exact lt_of_lt_of_le (mul_pos hi.1 (by positivity)) hb
  refine ⟨slope^2/(8*M^8*K),by positivity,?_⟩
  filter_upwards [hr,raw,bounded,peak.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with i hi a b c
  have h := Nat.floor_le (by have := hi.1; positivity : 0 ≤ r i * ((i:ℝ)+2) / 2)
  have h' : (1:ℝ) ≤ oddScale (r i) i := by exact_mod_cast hi.2.2
  unfold oddScale at h'
  exact bound_resolution (by linarith [Nat.cast_nonneg (α := ℝ) i]) hs hi.1
    (hi.2.1.trans_lt radius_lt) (by linarith) b hk (a (p i) (oddAddress i (r i))) c

/-- Either every sufficiently fine lattice requires at least the engineering
dimension-four normalization, or a sequence of resolved peaks has nonzero
spectral mass in peak units. -/
theorem wilson_scale_alternative (hg : g.IsSimple) (hs : 0 < slope) :
    (∃ c > 0, ∀ᶠ i : ℕ in atTop, c * ((i:ℝ)+2)^8 ≤ traceNormalization g slope i ^ 2) ∨
    ∃ (N p : ℕ → ℕ) (r : ℕ → ℝ) (ρ : Measure ℝ), StrictMono N ∧
      (∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius) ∧
      Tendsto (fun i => resolution (N i) (r i)) atTop atTop ∧
      Tendsto (fun i => peakValue g slope (N i) (p i) (r i)) atTop (𝓝 1) ∧
      PeakLimit g slope hs N p r ρ ∧ 1/2 ≤ energyRead ρ 1 ∧ ρ ≠ 0 ∧
      (Tendsto r atTop (𝓝 0) → energyRead ρ 1 = 1 ∧
        ∀ t : ℝ, 0 < t → t^8 * energyRead ρ t ≤ 1) := by
  obtain ⟨p,r,hr,hp⟩ := peak_sequence hg hs
  by_cases h : ∃ M : ℝ, ∀ᶠ i in atTop, resolution i (r i) ≤ M
  · obtain ⟨_,hm⟩ := h
    exact Or.inl (microscopic_scale hs hr hp hm)
  right
  have ex (n : ℕ) : ∃ i, n ≤ i ∧ (n:ℝ) < resolution i (r i) := by
    by_contra! hn
    exact h ⟨n,eventually_atTop.2 ⟨n,hn⟩⟩
  choose f hf hf' using ex
  have ft : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  obtain ⟨j,hj,hfj⟩ := strictMono_subseq_of_tendsto_atTop ft
  let N := f ∘ j
  have hn : StrictMono N := hfj
  have res : Tendsto (fun i => resolution (N i) (r (N i))) atTop atTop :=
    tendsto_atTop_mono (fun i => (hf' (j i)).le) (tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop)
  have rad : ∀ᶠ i in atTop, 0 < r (N i) ∧ r (N i) ≤ traceRadius := by
    filter_upwards [hn.tendsto_atTop.eventually hr] with i hi
    exact ⟨hi.1,hi.2.1⟩
  obtain ⟨φ,hφ,ρ,L⟩ := extract_peak_law hg hs hn.tendsto_atTop rad res (p ∘ N)
  have mono := hn.comp hφ
  have a := hφ.tendsto_atTop.eventually rad
  have b := res.comp hφ.tendsto_atTop
  have c := hp.comp mono.tendsto_atTop
  have nz := L.nonvanishing mono.tendsto_atTop a b c
  exact ⟨N ∘ φ,p ∘ N ∘ φ,r ∘ N ∘ φ,ρ,mono,a,b,c,L,nz.1,nz.2,
    fun zero => L.touch hg mono.tendsto_atTop a b zero c⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_scale_alternative
