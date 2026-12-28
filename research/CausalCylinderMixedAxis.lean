import research.CausalCylinderOffAxis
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

variable (hg : g.IsSimple)
local notation "X" => TraceSpace S.spectrum

theorem ratio (x y : ℝ) (e : ℝ) :
    timeFactor x e = (Real.exp ((y-x)*e) : ℂ) • timeFactor y e := by
  rw [timeFactor,timeFactor,smul_eq_mul,← Complex.ofReal_mul,← Real.exp_add,
    show (y-x)*e + -y*e = -x*e by ring]

include hs in
theorem average_loss {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let u := traceState B.E.cut hx
    let v := traceState B.E.cut hy
    let m := traceState B.E.cut (half_pos (add_pos hx hy))
    ⟪lost B Q u,lost B Q v⟫_ℂ = ⟪lost B Q m,lost B Q m⟫_ℂ := by
  intro u v m
  have inner (a b : X) : ⟪lost B Q a,lost B Q b⟫_ℂ =
      ∫ e, ⟪pull B Q a e,b e⟫_ℂ ∂S.spectrum := by
    have eq := mixed B Q hs MeasurableSet.univ a b
    rw [setIntegral_univ,Energy.band_full B hs,ContinuousLinearMap.id_apply] at eq
    exact eq.symm
  rw [inner,inner]
  apply integral_congr_ae
  filter_upwards [pointwise B Q hs u v,pointwise B Q hs m v,
      traceState_ae B.E.cut hx,traceState_ae B.E.cut hy,
      traceState_ae B.E.cut (half_pos (add_pos hx hy))] with e cross half a b d
  let c : ℂ := Real.exp (((x+y)/2-x)*e)
  have l : u e = c • m e := by
    change traceState _ hx e = c • traceState _ _ e
    rw [a,d]
    exact ratio _ _ _
  have r : m e = c • v e := by
    change traceState _ _ e = c • traceState _ hy e
    rw [b,d,ratio ((x+y)/2) y,show y-(x+y)/2=(x+y)/2-x by ring]
  have real : starRingEnd ℂ c = c := Complex.conj_ofReal _
  rw [cross,l,inner_smul_left,real,← half,r,inner_smul_right]

private theorem decompose {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (R : GridAction V) (x y : V) :
    ⟪Source.continuousPart R x,Source.continuousPart R y⟫_ℂ +
      ⟪Source.remainder R x,Source.remainder R y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let a := Source.continuousPart R x
  let b := Source.continuousPart R y
  have left := Source.orth R y a
  have right : ⟪Source.remainder R x,b.val⟫_ℂ = 0 :=
    (inner_conj_symm _ _).symm.trans ((congrArg star (Source.orth R x b)).trans (star_zero ℂ))
  conv_rhs =>
    rw [← Source.exact_split R x,← Source.exact_split R y,inner_add_left,inner_add_right,
      inner_add_right,left,right,zero_add,add_zero]
  rfl

theorem orig (i j : ℕ) : ⟪placed B 0 i,placed B 0 j⟫_ℂ = (S.timeRead ((times i).val + (times j).val):ℂ) := by
    rw [placed,placed,LinearIsometry.inner_map_map]
    have gram := B.E.gram _ _ (times i).property (times j).property
    rw [B.E.U.inner_map_map] at gram
    exact gram

theorem loss (i j : ℕ) : ⟪Source.remainder G (placed B 0 i),Source.remainder G (placed B 0 j)⟫_ℂ =
      (Source.omitted B Q hg hs ((times i).val + (times j).val):ℂ) := by
    have tp : 0 < (times i).val + (times j).val := add_pos (times i).property (times j).property
    rw [heat_loss B Q hs hg tp,Complex.ofReal_pow]
    exact (average_loss B Q hs (times i).property (times j).property).trans
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (lost B Q (traceState B.E.cut (half_pos tp))))

theorem mixed_pair (i j : ℕ) :
    let t := (times i).val + (times j).val
    ⟪physical B Q 0 i,physical B Q 0 j⟫_ℂ =
      ((Source.observed B Q hg hs t + Source.stationaryWeight B Q hg hs : ℝ):ℂ) := by
  intro t
  have tp : 0 < t := add_pos (times i).property (times j).property
  have eq := Source.clock_identity B Q hg hs tp
  suffices ⟪physical B Q 0 i,physical B Q 0 j⟫_ℂ + (Source.omitted B Q hg hs t:ℂ) =
      ((Source.observed B Q hg hs t + Source.stationaryWeight B Q hg hs:ℝ):ℂ) +
      (Source.omitted B Q hg hs t:ℂ) from add_right_cancel this
  calc
    _ = ⟪placed B 0 i,placed B 0 j⟫_ℂ :=
      (congrArg (fun z => ⟪physical B Q 0 i,physical B Q 0 j⟫_ℂ + z) (loss B Q hs hg i j).symm).trans
        (decompose G (placed B 0 i) (placed B 0 j))
    _ = _ := (orig B i j).trans ((congrArg Complex.ofReal eq.symm).trans (Complex.ofReal_add _ _))

theorem sample_limit (n : ℕ) :
    Tendsto (fun k => S.kernel (positions 0 (approach k) (2*n) 0)) atTop
      (𝓝 ((Source.observed B Q hg hs (sampleTime n) +
        Source.stationaryWeight B Q hg hs : ℝ):ℂ)) := by
  have e := observed_limit B Q hs (2*n) 0
  rw [mixed_pair B Q hs hg,show times (2*n) = probes n by simp [times]] at e
  exact e

#print axioms mixed_pair
#print axioms sample_limit

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull

