import research.CausalCylinderPairPositions
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverSplit (nested nested_mesh nested_volume)
open scoped Classical InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}

def approach (n : ℕ) : Moves := Wilson.move (fun _ => 1/((n:ℚ)+1))

theorem approach_at (n : ℕ) (i : SpaceAxis) :
    displacement i (approach n) = rad n := by
  simp [displacement,approach,Wilson.move,rad]

theorem approach_zero : Tendsto (fun n => event (approach n) 0) atTop (𝓝 0) := by
  rw [← event_zero]
  apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro k
  refine Fin.lastCases ?_ (fun i => ?_) k <;>
    simp only [Fin.snoc_last,Fin.snoc_castSucc,map_zero,approach_at]
  · exact tendsto_const_nhds
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem generic_approach (i j n : ℕ) : genericPair (positions 0 (approach n) i j) := by
  intro d
  change 0 < |event (approach n) (-(times j).val) d - event 0 (times i).val d|
  refine Fin.lastCases ?_ (fun h => ?_) d <;>
    simp only [event,Fin.snoc_last,Fin.snoc_castSucc,map_zero,approach_at]
  · exact abs_pos.mpr (sub_ne_zero.mpr ((neg_neg_of_pos (times j).property).trans
      (times i).property).ne)
  rw [sub_zero,abs_of_pos (positive _)]
  exact positive _

variable {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)

local notation "G" => native B Q
local notation "R" => SpaceTime.translations G

theorem translated (i j : ℕ) (a : Moves) :
    ⟪physical B Q 0 i,(R).operator (event a 0) (physical B Q 0 j)⟫_ℂ =
      ⟪physical B Q 0 i,physical B Q a j⟫_ℂ := by
  refine (Source.restricted_pair G (physical B Q 0 i) (placed B 0 j) a 0).trans ?_
  have eq : (G).op a 0 (placed B 0 j) = placed B a j := by
    change Q.op a 0 (includeAt B 0 _) = _
    rw [Q.placed,zero_add,RealTime.identity]
    rfl
  rw [eq]
  have z := Source.orth G (placed B a j) (physical B Q 0 i)
  rw [Source.remainder,inner_sub_right] at z
  exact sub_eq_zero.mp z

include hs in
theorem observed_limit (i j : ℕ) :
    Tendsto (fun n => S.kernel (positions 0 (approach n) i j)) atTop
      (𝓝 ⟪physical B Q 0 i,physical B Q 0 j⟫_ℂ) := by
  have lim := (((R).stronglyContinuous (physical B Q 0 j)).tendsto 0).comp approach_zero
  rw [(R).identity,ContinuousLinearMap.id_apply] at lim
  exact ((innerSL ℂ (physical B Q 0 i)).continuous.continuousAt.tendsto.comp lim).congr
    fun n => (translated B Q i j _).trans (projected B Q hs (generic_approach i j n))


open UV.Recut (radius radius_positive)

theorem trace_sample (i : ℕ) :
    placed B 0 (2*i) = includeAt B 0 (traceState B.E.cut (half_pos (radius_positive i))) := by
  have eq : times (2*i) = probes i := by simp [times]
  exact congrArg (fun t : Times => includeAt B 0 (traceState B.E.cut t.property)) eq

theorem gap (i : ℕ) :
    ‖physical B Q 0 (2*i)‖^2 + ‖Source.remainder G (placed B 0 (2*i))‖^2 =
      S.timeRead (radius i) := by
  have e := B.E.gram _ _ (half_pos (radius_positive i)) (half_pos (radius_positive i))
  rw [inner_self_eq_norm_sq_to_K,B.E.U.norm_map,add_halves] at e
  have split := Source.pythagoras (V := ↥(CrossTime.sectorSpace B))
    _ _ _ (Source.orth G (placed B 0 (2*i)) (physical B Q 0 (2*i)))
    (Source.exact_split G (placed B 0 (2*i)))
  refine split.trans ?_
  rw [trace_sample,LinearIsometry.norm_map]
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans e)

include hs in
theorem diagonal_jump (i : ℕ) :
    Tendsto (fun n => S.timeRead (radius i) -
        (S.kernel (positions 0 (approach n) (2*i) (2*i))).re) atTop
      (𝓝 (‖Source.remainder G (placed B 0 (2*i))‖^2)) := by
  have h := ((Complex.continuous_re.tendsto _).comp
    (observed_limit B Q hs (2*i) (2*i))).const_sub (S.timeRead (radius i))
  have eq : (⟪physical B Q 0 (2*i),physical B Q 0 (2*i)⟫_ℂ).re = ‖physical B Q 0 (2*i)‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    exact congrArg Complex.re (Complex.ofReal_pow _ _).symm
  rw [eq,← gap B Q i,add_sub_cancel_left] at h
  rw [gap B Q i] at h
  exact h

#print axioms observed_limit
#print axioms diagonal_jump

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull

