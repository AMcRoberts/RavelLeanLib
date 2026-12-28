import research.CausalCylinderPairAxis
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

open UV.Recut (radius radius_positive)
local notation "E" => CrossTime.sectorSpace B

theorem propagate (x : TraceSpace S.spectrum) (nz : ∀ᵐ t ∂S.spectrum, x t ≠ 0)
    (h : includeAt B 0 x ∈ sector G) : sector G = ⊤ := by
  have orbit (a : Moves) (t : ℝ) : includeAt B a (RealTime.act t x) ∈ sector G := by
    let w : sector G := ⟨includeAt B 0 x,h⟩
    have e := translates B Q a t w
    change ((SpaceTime.translations G).operator (event a t) w).val = Q.op a t (includeAt B 0 x) at e
    rw [Q.placed,zero_add] at e
    exact e ▸ Subtype.property ((SpaceTime.translations G).operator (event a t) w)
  apply top_unique
  intro z _
  rw [← Source.full_iff]
  let v := Source.remainder G z
  have each (a : Moves) (y : TraceSpace S.spectrum) : ⟪v,includeAt B a y⟫_ℂ = 0 := by
    let J := (includeAt B a).toContinuousLinearMap
    have zero : J.adjoint v = 0 := by
      refine Source.time_total _ x nz ?_
      intro t
      rw [ContinuousLinearMap.adjoint_inner_left]
      have eq := Source.orth G z ⟨_,orbit a t⟩
      exact (inner_conj_symm _ _).symm.trans ((congrArg star eq).trans (star_zero ℂ))
    exact (ContinuousLinearMap.adjoint_inner_left J y v).symm.trans
      (by rw [zero,inner_zero_left])
  have all (y : E) : ⟪v,y⟫_ℂ = 0 := by
    refine (points_dense B).induction_on (p := fun u => ⟪v,u⟫_ℂ = 0) y
      (isClosed_eq (innerSL ℂ v).continuous continuous_const) ?_
    intro f
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,inner_smul_right,
      points,each,mul_zero,Finset.sum_const_zero]
  exact inner_self_eq_zero.mp (all v)

def agrees (S : Row g slope m o hm F) (i : ℕ) :=
  Tendsto (fun n => (S.kernel (positions 0 (approach n) (2*i) (2*i))).re)
    atTop (𝓝 (S.timeRead (radius i)))

include hs in
theorem one_probe (i : ℕ) : agrees S i ↔ sector G = ⊤ := by
  have jump := diagonal_jump B Q hs i
  constructor
  · intro e
    have lim := (show Tendsto _ _ _ from e).const_sub (S.timeRead (radius i))
    rw [sub_self] at lim
    have z := norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique jump lim))
    rw [Source.full_iff,trace_sample] at z
    refine propagate B Q _ ?_ z
    filter_upwards [traceState_ae B.E.cut (half_pos (radius_positive i))] with t ht
    rw [ht,timeFactor]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  intro all
  have z := (Source.full_iff G (placed B 0 (2*i))).mpr (by rw [all];trivial)
  rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)] at jump
  have back := jump.const_sub (S.timeRead (radius i))
  simp only [sub_zero,sub_sub_cancel] at back
  exact back

include B Q hs in
theorem all_or_none :
    (∀ i, agrees S i) ∨
    ∀ i, ∃ d : ℝ, 0 < d ∧ Tendsto (fun n => S.timeRead (radius i) -
      (S.kernel (positions 0 (approach n) (2*i) (2*i))).re) atTop (𝓝 d) := by
  by_cases h : sector G = ⊤
  · exact Or.inl fun i => (one_probe B Q hs i).mpr h
  refine Or.inr fun i => ⟨_,sq_pos_of_pos (norm_pos_iff.mpr ?_),diagonal_jump B Q hs i⟩
  intro z
  have jump := diagonal_jump B Q hs i
  rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)] at jump
  have back := jump.const_sub (S.timeRead (radius i))
  simp only [sub_zero,sub_sub_cancel] at back
  exact h ((one_probe B Q hs i).mp back)

theorem no_loss (hg : g.IsSimple) {i : ℕ} (agree : agrees S i) :
    Source.omitted B Q hg hs = fun _ => 0 := by
  have mem : Source.origin B hg hs ∈ sector G := by rw [(one_probe B Q hs i).mp agree];trivial
  have z : Source.unresolved B Q hg hs = 0 := by
    apply Measure.ext
    intro s h
    rw [Source.unresolved,(Source.full_iff G _).mpr mem,Energy.law_apply B hs _ h]
    simp
  funext t
  simp [Source.omitted,z,Source.restore,energyRead]

#print axioms one_probe
#print axioms all_or_none
#print axioms no_loss

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull

