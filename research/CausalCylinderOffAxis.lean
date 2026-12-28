import research.CausalCylinderJumpMeasure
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

local notation "G" => native B Q

open UV.Recut (radius radius_positive radius_small radius_anti)

theorem steps :
    Tendsto (fun i => radius (i+1) / radius i) atTop (𝓝 1) := by
  have lim := (radius_small.comp (tendsto_add_atTop_nat 1)).const_sub 1
  rw [sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [Function.comp_apply,radius,radius]
  push_cast
  field_simp
  ring

def limitPair (S : Row g slope m o hm F) (i : ℕ) :=
  limUnder atTop (fun n => (S.kernel (positions 0 (approach n) (2*i) (2*i))).re)

def price (S : Row g slope m o hm F) (i : ℕ) :=
  zoomWeight (radius i) * limitPair S i

variable (hg : g.IsSimple)

theorem physical_pair (i : ℕ) :
    limitPair S i = Source.observed B Q hg hs (radius i) + Source.stationaryWeight B Q hg hs := by
  have e := (jump_formula B Q hs hg i).const_sub (S.timeRead (radius i))
  simp only [sub_sub_cancel] at e
  rw [limitPair,e.limUnder_eq,← Source.clock_identity B Q hg hs (radius_positive i),
    add_sub_cancel_right]

include hs in
theorem modal (i : ℕ) : limitPair S i = ‖physical B Q 0 (2*i)‖^2 := by
  have lim := (Complex.continuous_re.tendsto _).comp (observed_limit B Q hs (2*i) (2*i))
  refine lim.limUnder_eq.trans ?_
  rw [inner_self_eq_norm_sq_to_K]
  exact congrArg Complex.re (Complex.ofReal_pow _ _).symm

theorem monotone : AntitoneOn (Source.observed B Q hg hs) (Set.Ioi 0) := by
  let μ := Source.restore (Source.marginal B Q hg hs)
  have sub : μ ≤ S.spectrum := by
    rw [← Source.spectrum B Q hg hs]
    exact le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)
  intro x hx y hy xy
  have int {t : ℝ} (pos : 0 < t) := (energyRead_integrable B.E.cut pos).mono_measure sub
  apply integral_mono_ae (int hy) (int hx)
  have pos : ∀ᵐ e ∂μ, 0 ≤ e := by
    rw [ae_iff,show {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 from Set.ext fun _ => not_le]
    exact (sub _).trans_eq B.E.hn |>.antisymm bot_le
  filter_upwards [pos] with e he
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg xy) he)

theorem direct {b : ℝ} :
    Tendsto (price S) atTop (𝓝 b) ↔ UVRead (Source.observed B Q hg hs) b := by
  let A := Source.observed B Q hg hs
  let c := Source.stationaryWeight B Q hg hs
  have cut : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small,Eventually.of_forall radius_positive⟩
  have steady := (Source.constant_limit c).comp cut
  have eq (i : ℕ) : price S i = zoomWeight (radius i) * A (radius i) +
      zoomWeight (radius i) * c := by
    rw [price,physical_pair B Q hs hg,mul_add]
  constructor
  · intro lim
    have main := lim.sub steady
    rw [sub_zero] at main
    apply short_distance_of_scales A (monotone B Q hs hg)
      (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) radius radius_positive
      (fun i => radius_anti (Nat.le_succ i)) radius_small steps
    exact main.congr fun i => by rw [eq]; exact add_sub_cancel_right _ _
  intro uv
  have lim := (uv.comp cut).add steady
  rw [add_zero] at lim
  exact lim.congr fun i => (eq i).symm

include B Q hs hg in
theorem direct_limit {b : ℝ} (lim : Tendsto (price S) atTop (𝓝 b)) (pos : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) := by
  have uv := (direct B Q hs hg).mp lim
  let c := Real.sqrt (target g / b)
  have tp : 0 < target g := Wick.amplitude_positive hg
  refine ⟨c,Real.sqrt_pos.mpr (div_pos tp pos),?_⟩
  have e : c^2 * b = target g := by
    unfold c
    rw [Real.sq_sqrt (div_pos tp pos).le,div_mul_cancel₀ _ pos.ne']
  have h := uv.const_mul (c^2)
  rw [e] at h
  exact h.congr fun t => mul_left_comm _ _ _

#print axioms direct
#print axioms direct_limit

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull

