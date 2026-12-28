import research.CausalCylinderDirectJoint
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverSplit (nested nested_mesh nested_volume)
open scoped Classical InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
variable {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)


open PhaseDifference (local_test_exists)
open Orbit Bands.Wordwise

open Hierarchy
open UV.Recut (radius radius_positive)
def diagonalSites (n k : ℕ) : Points 2 :=
  WithLp.toLp 2 ![event 0 (-(radius n / 2)),event (approach k) (radius n / 2)]

theorem diagonalSites_limit (n : ℕ) :
    Tendsto (diagonalSites n) atTop (𝓝 (timePair (radius n))) := by
  apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · have eq : event 0 (-(radius n / 2)) = timePair (radius n) 0 := by
      ext j
      refine Fin.lastCases ?_ (fun l => ?_) j <;>
        simp only [event,Fin.snoc_last,Fin.snoc_castSucc,map_zero,timePair] ; rfl
    exact tendsto_const_nhds.congr (fun _ => eq.symm)
  have h := approach_zero.add_const (event 0 (radius n / 2))
  rw [zero_add] at h
  have e : event 0 (radius n / 2) = timePair (radius n) 1 := by
    ext j
    refine Fin.lastCases ?_ (fun l => ?_) j <;>
      simp only [event,Fin.snoc_last,Fin.snoc_castSucc,map_zero,timePair,WithLp.ofLp_toLp] ; rfl
  rw [e] at h
  exact h.congr fun k => by rw [← e,← event_add,add_zero,zero_add];rfl

variable (hg : g.IsSimple) {N : ℕ → ℕ} {hN : StrictMono N} {u : ℝ}
    (T : Hierarchy (model g slope N hN))
    (recon : T.Reconstructed)
    (matchWords : Matched T (centeredAnswers (scaledAnswers S.answers u)))


theorem gap_match (i k : ℕ) (d : Axis) :
    axisGap (diagonalSites i k) d = axisGap (positions 0 (approach k) (2*i) (2*i)) d := by
  change |event (approach k) (radius i/2) d - event 0 (-(radius i/2)) d| =
    |event (approach k) (-(times (2*i)).val) d - event 0 (times (2*i)).val d|
  rw [show times (2*i) = probes i by simp [times]]
  refine Fin.lastCases ?_ (fun j => ?_) d <;>
    simp only [event,Fin.snoc_last,Fin.snoc_castSucc]
  exact abs_sub_comm _ _

include recon matchWords in
theorem mean_axis (i : ℕ) :
    (meanPair T (timePair (radius i))).re = limitPair S i := by
  have sep : timePair (radius i) ∈ WilsonFamily.separated 2 :=
    fun _ _ eq => (ordered (radius_positive i)).injective (congrArg time eq)
  have ct : ContinuousOn (meanPair T) (WilsonFamily.separated 2) :=
    (recon.smooth none (T.project ∘ labels 1)).continuousOn
  have lim := (Complex.continuous_re.tendsto _).comp ((ct.continuousAt
    ((WilsonFamily.separated 2).isOpen.mem_nhds sep)).tendsto.comp (diagonalSites_limit i))
  have e (k : ℕ) : meanPair T (diagonalSites i k) =
      S.kernel (positions 0 (approach k) (2*i) (2*i)) := by
    have gen : genericPair (diagonalSites i k) := by
      intro d
      rw [gap_match]
      exact generic_approach (2*i) (2*i) k d
    exact (pin S _ ct (tested (S := S) T recon matchWords) gen).trans
      (S.pair.symmetry _ (diagonalSites i k) (generic_approach (2*i) (2*i) k)
        (Equiv.refl _) (gap_match i k)).symm
  unfold limitPair
  exact (lim.congr (fun k => congrArg Complex.re (e k))).limUnder_eq.symm

def calibratedBy (S : Row g slope m o hm F) (c : ℝ) :=
  0 < c ∧ Tendsto (price S) atTop (𝓝 (target g / c^2))

theorem unique_factor {c d : ℝ} (h : calibratedBy S c) (k : calibratedBy S d)
    (simple : g.IsSimple) : c = d := by
  have tp : 0 < target g := Wick.amplitude_positive simple
  have e := (div_eq_div_iff (pow_pos h.1 2).ne' (pow_pos k.1 2).ne').mp
    (tendsto_nhds_unique h.2 k.2)
  exact (sq_eq_sq₀ h.1.le k.1.le).mp (mul_left_cancel₀ tp.ne' e).symm

theorem calibrated_iff {c : ℝ} :
    calibratedBy S c ↔ 0 < c ∧ UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) := by
  refine and_congr_right fun cp => ?_
  rw [direct B Q hs hg]
  have nz := (pow_pos cp 2).ne'
  constructor
  · intro h
    have lim := h.const_mul (c^2)
    rw [mul_div_cancel₀ _ nz] at lim
    exact lim.congr fun t => mul_left_comm _ _ _
  intro h
  exact (h.div_const (c^2)).congr fun t => by rw [mul_left_comm, mul_div_cancel_left₀ _ nz]


include recon matchWords in
theorem calibration_from_mean {c : ℝ} :
    calibratedBy S c ↔ 0 < c ∧
      Tendsto (fun i => zoomWeight (radius i) * (meanPair T
        (timePair (radius i))).re) atTop (𝓝 (target g / c^2)) := by
  simp only [mean_axis (S := S) T recon matchWords,calibratedBy]
  rfl

include B Q hs hg recon matchWords in
theorem trace_iff {c : ℝ} {b : ℂ} (link : PhaseLink T c b) :
    T.TraceTest ↔ Wick.Centered T ∧ calibratedBy S |c| := by
  have sel := select (S := S) T recon matchWords link
  rw [calibrated_iff B Q hs hg, sq_abs]
  constructor
  · intro test
    have uv : UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) := by
      let k := ((c:ℂ)^2 * Source.stationaryWeight B Q hg hs + b).re
      have steady := Source.constant_limit k
      have lim := ((Complex.continuous_re.tendsto _).comp test.shortDistance).sub steady
      rw [sub_zero] at lim
      refine lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Function.comp_apply,read_axis B Q hs hg T c b sel recon (show 0 < t from ht),
        Complex.real_smul,Complex.re_ofReal_mul]
      change zoomWeight t * _ - zoomWeight t * k = _
      unfold k
      rw [Complex.ofReal_add,mul_add,add_assoc,Complex.add_re,← Complex.ofReal_pow,
        ← Complex.ofReal_mul,Complex.ofReal_re]
      ring
    have nz : c ≠ 0 := by
      intro zero
      rw [zero] at uv
      simp only [zero_pow (by decide : 2 ≠ 0),zero_mul] at uv
      exact (Wick.amplitude_positive hg).ne (tendsto_nhds_unique (Source.constant_limit 0) uv)
    exact ⟨test.centered,abs_pos.mpr nz,uv⟩
  · rintro ⟨center,_,uv⟩
    exact trace_from_pairs B Q hs hg T c b sel recon center uv

#print axioms calibration_from_mean
#print axioms trace_iff
#print axioms unique_factor

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull

