import research.CausalCylinderBoost

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency
open MeasureTheory Filter Topology YangMills
open scoped InnerProductSpace
noncomputable section

section Geometry

def negative (A : ProperLorentz) : Set Spacetime :=
  Boost.dual A ⁻¹' (YangMills.time ⁻¹' Set.Iio 0)

theorem open_negative (A : ProperLorentz) : IsOpen (negative A) :=
  isOpen_lt ((show Continuous YangMills.time by unfold YangMills.time; fun_prop).comp
    (Boost.dual A).continuous) continuous_const

theorem countable_frames : ∃ F : Set ProperLorentz, F.Countable ∧
    forwardConeᶜ ⊆ ⋃ A ∈ F, negative A := by
  obtain ⟨F,count,eq⟩ := TopologicalSpace.isOpen_iUnion_countable negative open_negative
  refine ⟨F,count,?_⟩
  rw [eq]
  intro p hp
  obtain ⟨A,esc⟩ := Boost.escape p hp
  exact Set.mem_iUnion.mpr ⟨A,esc⟩

variable {H : HilbertSpace} (T : TranslationAction H)
    {L : FieldLabels} (P : PoincareAction H L)
    (compat : ∀ a, P.onStates (P.pureTranslation a) = T.operator a)

include compat in
theorem forward (positive : (joint T).projection (YangMills.time ⁻¹' Set.Iio 0) = 0) :
    (joint T).projection forwardConeᶜ = 0 := by
  have frames (A : ProperLorentz) : (joint T).projection (negative A) = 0 := by
    have h := frame_zero T P compat (P.coordinates.symm (A,0)) _
      (Energy.time_measurable measurableSet_Iio) positive
    rw [inverseFrame,P.coordinates.apply_symm_apply] at h
    exact h
  have null (x : H.carrier) (A : ProperLorentz) : law T x (negative A) = 0 := by
    have h := (joint T).diagonalIdentity (open_negative A).measurableSet x
    rw [frames,zero_apply,inner_zero_right] at h
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    exact Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm)
  have closed : IsClosed forwardCone :=
    Foundations.Substitutions.YangMills.Spectral.cone_closed
  apply vanishes T closed.measurableSet.compl
  intro x
  obtain ⟨F,count,cover⟩ := countable_frames
  exact measure_mono_null cover ((measure_biUnion_null_iff count).mpr (fun A _ => null x A))

include compat in
theorem cone_iff :
    (joint T).projection forwardConeᶜ = 0 ↔
      (joint T).projection (YangMills.time ⁻¹' Set.Iio 0) = 0 := by
  refine ⟨fun zero => ?_,forward T P compat⟩
  have closed : IsClosed forwardCone :=
    Foundations.Substitutions.YangMills.Spectral.cone_closed
  have sub : YangMills.time ⁻¹' Set.Iio 0 ⊆ forwardConeᶜ :=
    fun p hp h => (show YangMills.time p < 0 from hp).not_ge ((norm_nonneg _).trans h)
  have id := (joint T).intersection (right := YangMills.time ⁻¹' Set.Iio 0) closed.measurableSet.compl
    (Energy.time_measurable measurableSet_Iio)
  rw [Set.inter_eq_self_of_subset_right sub,zero] at id
  exact id.symm.trans (by ext; simp)

def theory (fields : FieldSystem H L) (adj : L.carrier →ₛₗ[starRingEnd ℂ] L.carrier) :
    WightmanTheory H L := ⟨fields,adj,T,joint T,P,compat⟩

theorem w0 (fields : FieldSystem H L) (adj : L.carrier →ₛₗ[starRingEnd ℂ] L.carrier)
    (positive : (joint T).projection (YangMills.time ⁻¹' Set.Iio 0) = 0)
    (unique : ∀ x, (∀ a, T.operator a x = x) → ∃ c : ℂ, c • fields.vacuum.val = x) :
    (theory T P compat fields adj).W0 :=
  ⟨representation T,forward T P compat positive,unique⟩

end Geometry

open Connected
theorem connected_w0 {H : HilbertSpace} (T : TranslationAction H)
    {L : FieldLabels} (P : PoincareAction (Connected.space T) L)
    (compat : ∀ a, P.onStates (P.pureTranslation a) = (dynamics T).operator a)
    (fields : FieldSystem (Connected.space T) L) (adj : L.carrier →ₛₗ[starRingEnd ℂ] L.carrier)
    (vac : fields.vacuum.val = unitWord T)
    (positive : (joint (dynamics T)).projection (YangMills.time ⁻¹' Set.Iio 0) = 0) :
    (theory (dynamics T) P compat fields adj).W0 := by
  refine w0 _ _ _ _ _ positive ?_
  rw [vac]
  exact Connected.unique T

open Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime Connected

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


local notation "R" => translations (native B Q)
local notation "D" => dynamics R
variable (hs : 0 < slope)

include hs in
theorem native_W0 {L : FieldLabels} (P : PoincareAction (Connected.space R) L)
    (compat : ∀ a, P.onStates (P.pureTranslation a) = (D).operator a)
    (fields : FieldSystem (Connected.space R) L) (adj : L.carrier →ₛₗ[starRingEnd ℂ] L.carrier)
    (vac : fields.vacuum.val = unitWord R) :
    (theory D P compat fields adj).W0 :=
  connected_w0 R P compat fields adj vac (no_negative B Q hs)

#print axioms countable_frames
#print axioms forward
#print axioms native_W0

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency

