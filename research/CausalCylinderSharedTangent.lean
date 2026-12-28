import research.CausalCylinderMeanAxis

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverNative.UV (Physical blowup)
open scoped Classical InnerProductSpace ENNReal
noncomputable section
section Energy
variable {ρ : Measure ℝ} {U : Ultrafilter ℝ}

theorem positive_form (cut : HasEnergyCutoffs ρ) {k : ℕ} (t : Fin k → ℝ)
    (v : Fin k → ℝ) (pos : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, v i*v j*energyRead ρ (t i+t j) := by
  let z (i : Fin k) := (v i : ℂ) • traceState cut (pos i)
  have eq (i j : Fin k) : ⟪z i,z j⟫_ℂ =
      ((v i*v j*energyRead ρ (t i+t j) : ℝ) : ℂ) := by
    unfold z
    rw [inner_smul_left,inner_smul_right,traceState_gram,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc]
  have h : ⟪∑ i, z i,∑ j, z j⟫_ℂ =
      ((∑ i, ∑ j, v i*v j*energyRead ρ (t i+t j) : ℝ) : ℂ) := by
    rw [sum_inner]
    simp only [inner_sum,eq,Complex.ofReal_sum]
  have a := congrArg Complex.re h
  rw [Complex.ofReal_re] at a
  exact (show 0 ≤ (⟪∑ i, z i,∑ j, z j⟫_ℂ).re from inner_self_nonneg (𝕜 := ℂ) (x := ∑ i, z i)).trans_eq a

theorem extract (cut : HasEnergyCutoffs ρ) (shape : UV.Shape (energyRead ρ))
    (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ ν : Measure ℝ, Physical (energyRead ρ) U ν := by
  obtain ⟨H,lim,down,bd⟩ := UV.physical_profile shape fine
  have gram {k : ℕ} (t : Fin k → ℝ) (v : Fin k → ℝ) (pos : ∀ i, 0 < t i) :
      0 ≤ ∑ i, ∑ j, v i*v j*H (t i+t j) := by
    apply ge_of_tendsto (tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ =>
        (lim _ (add_pos (pos i) (pos j))).const_mul (v i*v j))
    filter_upwards [fine self_mem_nhdsWithin] with r rp
    change 0 < r at rp
    have h := positive_form cut (fun i => t i*r) v (fun i => mul_pos (pos i) rp)
    refine (mul_nonneg (by unfold zoomWeight; positivity : 0 ≤ zoomWeight r) h).trans_eq ?_
    simp only [Finset.mul_sum,blowup,add_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hh (s a : ℝ) (sp : 0 < s) (ap : 0 < a) :
      HankelPositive (fun n => H (s+(n:ℝ)*a)) := by
    intro n k v
    let t := fun i : Fin k => (s+(n:ℝ)*a)/2 + i.val*a
    have pos (i) : 0 < t i := by unfold t; positivity
    have eq (i j : Fin k) : t i + t j = s + ((n + i.val + j.val:ℕ):ℝ)*a := by
      unfold t
      push_cast
      ring
    simpa only [eq] using gram t v pos
  obtain ⟨ν,vc,vn,eq⟩ := trace_kernel_laplace_measure H (fun t ht => (bd t ht).1) down hh
  have finite : HasEnergyCutoffs ν := by
    intro t ht
    rw [eq t ht]
    exact ENNReal.ofReal_lt_top
  have read (t : ℝ) (ht : 0 < t) : H t = energyRead ν t := by
    rw [energyRead_eq finite ht,eq t ht,ENNReal.toReal_ofReal (bd t ht).1]
  refine ⟨ν,vc,vn,finite,fun t ht => ?_,fun t ht => ?_⟩
  · rw [← read t ht]
    exact (bd t ht).2
  rw [← read t ht]
  exact lim t ht
end Energy
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


variable (hg : g.IsSimple) (hs : 0 < slope)
  {U : Ultrafilter ℝ} (fine : (U : Filter ℝ) ≤ 𝓝[>] 0)

include hg hs fine B in
theorem component {μ : Measure ℝ} (sub : μ ≤ S.spectrum) :
    ∃ ν : Measure ℝ, Physical (energyRead μ) U ν := by
  have cut : HasEnergyCutoffs μ := fun t ht =>
    (lintegral_mono' sub le_rfl).trans_lt (B.E.cut t ht)
  have positive : μ (Set.Iio 0) = 0 := le_antisymm ((sub _).trans_eq B.E.hn) bot_le
  refine extract cut ⟨fun t ht => (energyRead_continuous positive cut ht).continuousWithinAt,
    ?_,fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le,?_⟩ fine
  · intro x hx y hy xy
    apply integral_mono_ae (energyRead_integrable cut hy) (energyRead_integrable cut hx)
    have pos : ∀ᵐ e ∂μ, 0 ≤ e := by
      rw [ae_iff,show {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 from Set.ext fun _ => not_le]
      exact positive
    filter_upwards [pos] with e he
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg xy) he)
  intro t tp fit
  have cap := (UV.trace_shape hg hs S.pair.axial S.pair.spectral).2.2.2 t tp fit
  rw [S.pair.spectral.2.2.2.2.1 t tp] at cap
  refine le_trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (pow_nonneg tp.le _) (sq_nonneg _))) cap
  exact integral_mono_measure sub (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (energyRead_integrable B.E.cut tp)

include fine in
theorem shared :
    ∃ μ ν : Measure ℝ, Physical (Source.observed B Q hg hs) U μ ∧
      Physical (Source.omitted B Q hg hs) U ν ∧ Physical S.timeRead U (μ+ν) := by
  have eq := Source.spectrum B Q hg hs
  obtain ⟨μ,obs⟩ := component B hg hs fine
    (show Source.restore (Source.marginal B Q hg hs) ≤ S.spectrum by
      rw [← eq]; exact le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
  obtain ⟨ν,miss⟩ := component B hg hs fine
    (show Source.restore (Source.unresolved B Q hg hs) ≤ S.spectrum by
      rw [← eq]; exact Measure.le_add_left le_rfl)
  obtain ⟨τ,full⟩ := UV.physical_measure hg hs S.pair.axial S.pair.spectral fine
  have same : τ = μ + ν := by
    apply CloverSplit.energy_ext full.2.2.1 (UV.common_cut obs.2.2.1 miss.2.2.1)
      full.2.1 (UV.common_support obs.2.1 miss.2.1)
    intro n
    have pos : 0 < (n:ℝ)+1 := by positivity
    rw [UV.common_read obs.2.2.1 miss.2.2.1 pos]
    have zero := (uv_dilate (Source.constant_limit (Source.stationaryWeight B Q hg hs)) pos).mono_left fine
    rw [zero_div] at zero
    have lim := ((obs.2.2.2.2 _ pos).add zero).add (miss.2.2.2.2 _ pos)
    rw [add_zero] at lim
    refine tendsto_nhds_unique (full.2.2.2.2 _ pos) (lim.congr' ?_)
    filter_upwards [fine self_mem_nhdsWithin] with r rp
    simp only [blowup]
    rw [← Source.clock_identity B Q hg hs (mul_pos pos (show 0 < r from rp)),
      mul_add,mul_add]
    rfl
  exact ⟨μ,ν,obs,miss,same ▸ full⟩

#print axioms shared

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

