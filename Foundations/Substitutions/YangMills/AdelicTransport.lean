import Foundations.Substitutions.YangMills.AdelicVacuum

/-! Transport of continuous observables on the full common-matrix quotient.
The input is a phase and an ambient displacement. The spacetime test is
paired with the resulting trajectory, before passage to physical L². -/
namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Model Model.PisotMassGap Filter
open PisotSpec.AdelicSadic SadicGeomContext
open scoped Topology InnerProductSpace ENNReal Classical
noncomputable section

namespace Direct
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [AddCommGroup G]
    [IsTopologicalAddGroup G]
local notation "Obs" => ContinuousMap G ℂ
local notation "Test" => SchwartzMap Momentum ℂ

def travel (z : G) (a : Obs) : Obs :=
  ⟨fun x => a (x + z), a.continuous.comp (continuous_id.add_const z)⟩

omit [CompactSpace G] in
theorem travel_add (z w : G) (a : Obs) :
    travel z (travel w a) = travel (z+w) a := by
  ext x
  change a (x + z + w) = a (x + (z + w))
  rw [add_assoc]

variable (ρ : ContinuousMap Momentum G)

def trajectory (a : Obs) : ContinuousMap Momentum Obs :=
  let Q : ContinuousMap (Momentum × G) ℂ :=
    ⟨fun p => a (p.2 + ρ p.1),
      a.continuous.comp (continuous_snd.add (ρ.continuous.comp continuous_fst))⟩
  Q.curry

omit [CompactSpace G] in
theorem trajectory_zero (h : ρ 0 = 0) (a : Obs) : trajectory ρ a 0 = a := by
  ext x
  change a (x + ρ 0) = a x
  rw [h,add_zero]

theorem trajectory_bound (a : Obs) (t : Momentum) : ‖trajectory ρ a t‖ ≤ ‖a‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
    a.norm_coe_le_norm (x + ρ t)

theorem integrable (a : Obs) (f : Test) : Integrable (fun t => f t • trajectory ρ a t) := by
  refine (f.integrable.norm.mul_const ‖a‖).mono'
    (f.continuous.smul (trajectory ρ a).continuous).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => (norm_smul (f t) (trajectory ρ a t)).trans_le
    (mul_le_mul_of_nonneg_left (trajectory_bound ρ a t) (norm_nonneg _))

def sample (a : Obs) : Test →ₗ[ℂ] Obs where
  toFun f := ∫ t, f t • trajectory ρ a t
  map_add' f g := by
    simp only [add_apply,add_smul]
    exact integral_add (integrable ρ a f) (integrable ρ a g)
  map_smul' c f := by simp only [smul_apply,smul_assoc,integral_smul,RingHom.id_apply]

theorem sample_apply (a : Obs) (f : Test) (x : G) :
    sample ρ a f x = ∫ t, f t * a (x + ρ t) :=
  ContinuousMap.integral_apply (integrable ρ a f) x

theorem sample_star (a : Obs) (f g : Test) (h : ∀ x, g x = starRingEnd ℂ (f x)) :
    sample ρ (star a) g = star (sample ρ a f) := by
  ext x
  rw [ContinuousMap.star_apply,sample_apply,sample_apply]
  change _ = starRingEnd ℂ _
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simp only [h,map_mul,ContinuousMap.star_apply]; rfl

theorem sample_continuous (a : Obs) : Continuous (sample ρ a) := by
  let B := SchwartzMap.toLpCLM ℂ (E := Momentum) ℂ 1 volume
  have bound (f : Test) : ‖sample ρ a f‖ ≤ ‖B f‖ * ‖a‖ := by
    have eq : ‖B f‖ = ∫ x, ‖f x‖ := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae ((f.coeFn_toLp 1 volume).mono fun _ h => congrArg norm h)
    rw [eq,← integral_mul_const]
    apply norm_integral_le_of_norm_le (f.integrable.norm.mul_const _)
    exact Eventually.of_forall fun t => (norm_smul (f t) (trajectory ρ a t)).trans_le
      (mul_le_mul_of_nonneg_left (trajectory_bound ρ a t) (norm_nonneg _))
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun g => ?_)
    (show Tendsto (fun g => ‖B (g-f)‖ * ‖a‖) (𝓝 f) (𝓝 0) from ?_)
  · rw [dist_eq_norm,← map_sub]
    exact bound (g-f)
  · have h := (((B.continuous.comp (continuous_id.sub (continuous_const (y := f)))).norm.mul
      (continuous_const (y := ‖a‖))).continuousAt (x := f)).tendsto
    simpa only [Function.comp_apply,id_eq,sub_self,map_zero,norm_zero,zero_mul,Pi.mul_apply,
      Pi.sub_apply] using! h

section Native

variable (F : Family 4)

def lift (z : Ambient F.mat) : ContinuousMap Momentum (GroupSpace (canonicalCtx F)) :=
  ⟨fun t => (canonicalCtx F).project ((t.ofLp,0) + z),
    (canonicalCtx F).project_cont.comp
      (((PiLp.continuous_ofLp 2 _).prodMk continuous_const).add_const z)⟩

theorem lift_zero : lift F 0 0 = 0 := by
  change (canonicalCtx F).project (0+0) = 0
  rw [zero_add,map_zero]

theorem lift_tick (i : Fin 4) (t : Momentum) :
    lift F ((canonicalCtx F).tick i) t =
      (canonicalCtx F).orbit i 1 (lift F 0 t) := by
  change (canonicalCtx F).project ((t.ofLp,0) + _) =
    (canonicalCtx F).project ((t.ofLp,0) + 0) + (1:ℤ) • _
  rw [one_zsmul,add_zero,map_add]

end Native
end Direct
end
end Foundations.Substitutions.YangMills.Spectral

namespace Foundations.Substitutions.YangMills.Spectral.Direct
open MeasureTheory Set Model Model.PisotMassGap Filter
open scoped Topology InnerProductSpace ENNReal Classical
noncomputable section

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G)
local notation "Obs" => ContinuousMap G ℂ
local notation "H" => Lp ℂ 2 μ

private theorem product_mem (a : Obs) (v : H) :
    MemLp (fun x => a x * v x) 2 μ :=
  (Lp.memLp v).of_le_mul (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (c := ‖a‖) (Eventually.of_forall fun x => (norm_mul (a x) (v x)).trans_le
      (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)))

def multiply (a : Obs) : H →L[ℂ] H := by
  let op (v : H) := (product_mem μ a v).toLp _
  have read (v : H) : ⇑(op v) =ᵐ[μ] fun x => a x * v x := MemLp.coeFn_toLp _
  let L : Module.End ℂ H :=
    { toFun := op
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [read (v+w),read v,read w,Lp.coeFn_add v w,Lp.coeFn_add (op v) (op w)]
          with x h e k t u
        rw [h,u,Pi.add_apply,e,k,t,Pi.add_apply,mul_add]
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [read (c • v),read v,Lp.coeFn_smul c v,Lp.coeFn_smul c (op v)]
          with x h e t u
        change op (c • v) x = (c • op v : H) x
        rw [h,u,Pi.smul_apply,e,t,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  refine L.mkContinuous ‖a‖ (fun v => Lp.norm_le_mul_norm_of_ae_le_mul ?_)
  filter_upwards [read v] with x h
  change ‖op v x‖ ≤ _
  rw [h,norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)

theorem multiply_ae (a : Obs) (v : H) : ⇑(multiply μ a v) =ᵐ[μ] fun x => a x * v x :=
  (product_mem μ a v).coeFn_toLp

theorem multiply_mul (a b : Obs) (v : H) :
    multiply μ a (multiply μ b v) = multiply μ (a*b) v := by
  apply Lp.ext
  filter_upwards [multiply_ae μ a (multiply μ b v), multiply_ae μ b v, multiply_ae μ (a*b) v]
    with x h g e
  rw [h,g,e,ContinuousMap.mul_apply,mul_assoc]

theorem multiply_star (a : Obs) (v w : H) :
    ⟪multiply μ a v,w⟫_ℂ = ⟪v,multiply μ (star a) w⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiply_ae μ a v,multiply_ae μ (star a) w] with x h g
  rw [h,g,ContinuousMap.star_apply,← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right]
  rfl

def multiplyOn (v : H) : Obs →L[ℂ] H := by
  let L : Obs →ₗ[ℂ] H :=
    { toFun := fun a => multiply μ a v
      map_add' := by
        intro a b
        apply Lp.ext
        filter_upwards [multiply_ae μ (a+b) v, multiply_ae μ a v, multiply_ae μ b v,
          Lp.coeFn_add (multiply μ a v) (multiply μ b v)] with x h g f e
        rw [h,e,Pi.add_apply,g,f,ContinuousMap.add_apply,add_mul]
      map_smul' := by
        intro c a
        apply Lp.ext
        filter_upwards [multiply_ae μ (c • a) v,multiply_ae μ a v,Lp.coeFn_smul c (multiply μ a v)]
          with x h g e
        change multiply μ (c • a) v x = (c • multiply μ a v : H) x
        rw [h,e,Pi.smul_apply,g,ContinuousMap.smul_apply,smul_mul_assoc] }
  refine L.mkContinuous ‖v‖ (fun a => ?_)
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_ae μ a v] with x h
  change ‖multiply μ a v x‖ ≤ _
  rw [h,norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)

end
end Foundations.Substitutions.YangMills.Spectral.Direct

namespace Foundations.Substitutions.YangMills.Spectral.Direct
open MeasureTheory Set Model Model.PisotMassGap Filter
open scoped Topology InnerProductSpace ENNReal Classical
noncomputable section
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp μ)

local notation "Obs" => ContinuousMap G ℂ
local notation "Test" => SchwartzMap Momentum ℂ

def field (a : Obs) : Physical C →L[ℂ] Physical C :=
  J.embed.toContinuousLinearMap.comp
    ((multiply μ a).comp J.embed.toContinuousLinearMap.adjoint)

def fieldOn (v : Physical C) : Obs →L[ℂ] Physical C :=
  J.embed.toContinuousLinearMap.comp (multiplyOn μ (J.embed.toContinuousLinearMap.adjoint v))

theorem field_apply (a : Obs) (x : Lp ℂ 2 μ) :
    field J a (J.embed x) = J.embed (multiply μ a x) := by
  have h : J.embed.toContinuousLinearMap.adjoint (J.embed x) = x :=
    DFunLike.congr_fun J.embed.adjoint_comp_self x
  simp only [field,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,h]

theorem field_commute (a b : Obs) (v : Physical C) :
    field J a (field J b v) = field J b (field J a v) := by
  let u := J.embed.toContinuousLinearMap.adjoint v
  change field J a (J.embed (multiply μ b u)) = field J b (J.embed (multiply μ a u))
  rw [field_apply,field_apply,multiply_mul,multiply_mul,mul_comm]

theorem field_adjoint (a : Obs) (v w : Physical C) :
    ⟪field J a v,w⟫_ℂ = ⟪v,field J (star a) w⟫_ℂ := by
  let E := J.embed.toContinuousLinearMap
  change ⟪E (multiply μ a (E.adjoint v)),w⟫_ℂ =
    ⟪v,E (multiply μ (star a) (E.adjoint w))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_left E,
      multiply_star]

theorem field_vacuum (a : Obs) :
    field J a (vacuum C hp) = J.embed (ContinuousMap.toLp 2 μ ℂ a) := by
  rw [← J.initial,field_apply]
  apply congrArg J.embed
  apply Lp.ext
  filter_upwards [multiply_ae μ a (constantVacuum μ),Lp.coeFn_const 2 μ (1:ℂ),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ a] with x h g e
  rw [h,constantVacuum,g,Function.const_apply,mul_one,e]

variable [AddCommGroup G] [IsTopologicalAddGroup G] (ρ : ContinuousMap Momentum G)

/-- The closed span of test readings contains every incoming phase
observable. The quotient tests equality on the same Hilbert space. -/
theorem recover (hρ : ρ 0 = 0) (a : Obs) (D : Submodule ℂ (Physical C))
    (all : ∀ f : Test, field J (sample ρ a f) (vacuum C hp) ∈ D) :
    field J a (vacuum C hp) ∈ D.topologicalClosure := by
  let K := D.topologicalClosure
  let _ : IsClosed (K : Set (Physical C)) := D.isClosed_topologicalClosure
  let Q := K.mkQL.comp (fieldOn J (vacuum C hp))
  let g := fun t => Q (trajectory ρ a t)
  have cg : Continuous g := Q.continuous.comp (trajectory ρ a).continuous
  have null : ∀ᵐ t ∂volume, g t = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero cg.locallyIntegrable
    intro f smooth compact
    let h : Test := (compact.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp smooth)
    have eq : Q (sample ρ a h) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr
      (D.le_topologicalClosure (all h))
    change Q (∫ t, h t • trajectory ρ a t) = 0 at eq
    rw [← Q.integral_comp_comm (integrable ρ a h)] at eq
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) eq
    change f t • _ = Q ((f t : ℂ) • _)
    rw [map_smul]
    exact (Complex.coe_smul (f t) (g t)).symm
  have z : g = fun _ => 0 := Measure.eq_of_ae_eq null cg continuous_const
  have e : Q (trajectory ρ a 0) = 0 := congrFun z 0
  rw [trajectory_zero ρ hρ] at e
  exact (Submodule.Quotient.mk_eq_zero K).mp e

theorem dense [NormalSpace G] [μ.WeaklyRegular] (onto : Function.Surjective J.embed)
    (hρ : ρ 0 = 0) (D : Submodule ℂ (Physical C))
    (all : ∀ (a : Obs) (f : Test), field J (sample ρ a f) (vacuum C hp) ∈ D) :
    Dense (D : Set (Physical C)) := by
  have dr := onto.denseRange.comp
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (by simp : (2:ℝ≥0∞) ≠ ⊤)) J.embed.continuous
  intro x
  refine D.isClosed_topologicalClosure.closure_subset_iff.mpr ?_ (dr x)
  rintro _ ⟨a,rfl⟩
  have h := recover J ρ hρ a D (all a)
  rw [field_vacuum] at h
  exact h

end
end Foundations.Substitutions.YangMills.Spectral.Direct
#print axioms Foundations.Substitutions.YangMills.Spectral.Direct.field_commute
#print axioms Foundations.Substitutions.YangMills.Spectral.Direct.field_adjoint
#print axioms Foundations.Substitutions.YangMills.Spectral.Direct.dense

namespace Foundations.Substitutions.YangMills.Spectral.Direct
open MeasureTheory Set Model Model.PisotMassGap
open PisotSpec.AdelicSadic SadicGeomContext
open scoped InnerProductSpace Classical
noncomputable section
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [SecondCountableTopology G] {μ : Measure G} [IsProbabilityMeasure μ]
    [μ.IsAddRightInvariant]
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp μ)

/-- Pull back an entire history by an Adelic group displacement. -/
def pullPhase (μ : Measure G) [μ.IsAddRightInvariant] (z : G) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  ⟨Lp.compMeasurePreservingₗ ℂ _ (measurePreserving_add_right μ z),
    fun v => Lp.norm_compMeasurePreserving v _⟩

omit [CompactSpace G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
theorem pullPhase_read (z : G) (v : Lp ℂ 2 μ) :
    ⇑(pullPhase μ z v) =ᵐ[μ] fun x => v (x+z) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right μ z)

def shiftPhase (z : G) : Physical C →L[ℂ] Physical C :=
  J.embed.toContinuousLinearMap.comp
    ((pullPhase μ z).toContinuousLinearMap.comp J.embed.toContinuousLinearMap.adjoint)

omit [SecondCountableTopology G] in
omit [CompactSpace G] in
theorem shiftPhase_apply (z : G) (v : Lp ℂ 2 μ) :
    shiftPhase J z (J.embed v) = J.embed (pullPhase μ z v) := by
  have h : J.embed.toContinuousLinearMap.adjoint (J.embed v) = v :=
    DFunLike.congr_fun J.embed.adjoint_comp_self v
  simp only [shiftPhase,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,h]

omit [SecondCountableTopology G] in
omit [CompactSpace G] in
theorem shiftPhase_vacuum (z : G) : shiftPhase J z (vacuum C hp) = vacuum C hp := by
  rw [← J.initial,shiftPhase_apply]
  apply congrArg J.embed
  apply Lp.ext
  filter_upwards [pullPhase_read z (constantVacuum μ), Lp.coeFn_const 2 μ (1:ℂ),
    (measurePreserving_add_right μ z).quasiMeasurePreserving.ae (Lp.coeFn_const 2 μ (1:ℂ))]
    with x h a b
  rw [h,constantVacuum,a,b]
  rfl

omit [SecondCountableTopology G] in
omit [CompactSpace G] in
theorem shiftPhase_add (onto : Function.Surjective J.embed) (z w : G) (v : Physical C) :
    shiftPhase J z (shiftPhase J w v) = shiftPhase J (z+w) v := by
  obtain ⟨u,rfl⟩ := onto v
  rw [shiftPhase_apply,shiftPhase_apply,shiftPhase_apply]
  apply congrArg J.embed
  apply Lp.ext
  filter_upwards [pullPhase_read z (pullPhase μ w u),pullPhase_read (z+w) u,
    (measurePreserving_add_right μ z).quasiMeasurePreserving.ae (pullPhase_read w u)]
    with x h a b
  rw [h,a,b,add_assoc]

omit [SecondCountableTopology G] in
theorem native_covariance (ρ : ContinuousMap Momentum G) (z : G) (a : ContinuousMap G ℂ)
    (f : SchwartzMap Momentum ℂ) (v : Physical C) :
    shiftPhase J z (field J (sample ρ a f) v) =
      field J (sample ρ (travel z a) f) (shiftPhase J z v) := by
  let u := J.embed.toContinuousLinearMap.adjoint v
  change shiftPhase J z (J.embed (multiply μ (sample ρ a f) u)) =
    field J _ (J.embed (pullPhase μ z u))
  rw [shiftPhase_apply,field_apply]
  apply congrArg J.embed
  apply Lp.ext
  filter_upwards [pullPhase_read z (multiply μ (sample ρ a f) u),pullPhase_read z u,
    (measurePreserving_add_right μ z).quasiMeasurePreserving.ae (multiply_ae μ (sample ρ a f) u),
    multiply_ae μ (sample ρ (travel z a) f) (pullPhase μ z u)] with x h a1 a2 a3
  rw [h,a2,a3,a1,sample_apply,sample_apply]
  apply congrArg (fun b : ℂ => b * u (x+z))
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  change f t * a (x + z + ρ t) = f t * a (x + ρ t + z)
  rw [add_right_comm]

end
end Foundations.Substitutions.YangMills.Spectral.Direct
#print axioms Foundations.Substitutions.YangMills.Spectral.Direct.native_covariance

namespace Foundations.Substitutions.YangMills.Spectral.Direct
open MeasureTheory Set Model Model.PisotMassGap Filter
open PisotSpec.AdelicSadic SadicGeomContext
open scoped Topology InnerProductSpace ENNReal Classical
noncomputable section

variable {G : Type} [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp μ)

local notation "Obs" => ContinuousMap G ℂ
local notation "Test" => SchwartzMap Momentum ℂ

omit [MeasurableSpace G] [BorelSpace G] [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] in
/-- Testing in any nonempty open region separates all continuous phase
observations. This uses the invertibility of the phase shift at a single
point of the region. -/
theorem local_separation (ρ : ContinuousMap Momentum G)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (Q : Obs →L[ℂ] Y) {U : Set Momentum} (op : IsOpen U) (ne : U.Nonempty)
    (h : ∀ (a : Obs) (f : Test), tsupport f ⊆ U → Q (sample ρ a f) = 0)
    (b : Obs) : Q b = 0 := by
  obtain ⟨x,hx⟩ := ne
  let a := travel (-(ρ x)) b
  let g := fun t => Q (trajectory ρ a t)
  have cg : Continuous g := Q.continuous.comp (trajectory ρ a).continuous
  have zero : ∀ᵐ t ∂volume, t ∈ U → g t = 0 := by
    apply op.ae_eq_zero_of_integral_contDiff_smul_eq_zero (cg.locallyIntegrable.locallyIntegrableOn U)
    intro r smooth compact sub
    let f : Test := (compact.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp smooth)
    have supp : tsupport f ⊆ U := by
      apply Subset.trans (closure_mono _) sub
      intro t ht h0
      exact ht ((congrArg Complex.ofReal h0).trans Complex.ofReal_zero)
    have eq := h a f supp
    change Q (∫ t, f t • trajectory ρ a t) = 0 at eq
    rw [← Q.integral_comp_comm (integrable ρ a f)] at eq
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) eq
    rw [map_smul]
    exact (Complex.coe_smul (r t) (g t)).symm
  have eq : g =ᵐ[volume.restrict U] fun _ => 0 := (ae_restrict_iff' op.measurableSet).mpr zero
  have atx := Measure.eqOn_of_ae_eq eq cg.continuousOn continuousOn_const
    (by rw [op.interior_eq]; exact subset_closure) hx
  have inv : trajectory ρ a x = b := by
    ext y
    change b (y + ρ x + -ρ x) = b y
    rw [add_neg_cancel_right]
  exact (congrArg Q inv).symm.trans atx

omit [μ.IsAddRightInvariant] in
theorem commute_from_open (ρ : ContinuousMap Momentum G) (B : Physical C →L[ℂ] Physical C)
    (v : Physical C) {U : Set Momentum} (op : IsOpen U) (ne : U.Nonempty)
    (h : ∀ (a : Obs) (f : Test), tsupport f ⊆ U →
      B (field J (sample ρ a f) v) = field J (sample ρ a f) (B v))
    (b : Obs) : B (field J b v) = field J b (B v) := by
  let Q := B.comp (fieldOn J v) - fieldOn J (B v)
  exact sub_eq_zero.mp (local_separation ρ Q op ne
    (fun a f supp => sub_eq_zero.mpr (h a f supp)) b)

omit [CompactSpace G] in
theorem reverse_shift (onto : Function.Surjective J.embed) (z : G) (v : Physical C) :
    shiftPhase J (-z) (shiftPhase J z v) = v := by
  rw [shiftPhase_add J onto,neg_add_cancel]
  obtain ⟨u,rfl⟩ := onto v
  rw [shiftPhase_apply]
  apply congrArg J.embed
  apply Lp.ext
  exact (pullPhase_read 0 u).mono fun x h => h.trans (congrArg u (add_zero x))

omit [CompactSpace G] in
theorem reverse_inner (onto : Function.Surjective J.embed) (z : G) (x y : Physical C) :
    ⟪shiftPhase J z x,y⟫_ℂ = ⟪x,shiftPhase J (-z) y⟫_ℂ := by
  have unit (v w : Physical C) :
      ⟪shiftPhase J z v,shiftPhase J z w⟫_ℂ = ⟪v,w⟫_ℂ := by
    obtain ⟨v,rfl⟩ := onto v
    obtain ⟨w,rfl⟩ := onto w
    rw [shiftPhase_apply,shiftPhase_apply,J.embed.inner_map_map,J.embed.inner_map_map,
      (pullPhase μ z).inner_map_map]
  have e := unit x (shiftPhase J (-z) y)
  have back := reverse_shift J onto (-z) y
  rw [neg_neg] at back
  rwa [back] at e

theorem shift_response [T2Space G] [NormalSpace G] [μ.IsOpenPosMeasure]
    (ρ : ContinuousMap Momentum G) (z : G) (nz : z ≠ 0)
    {U : Set Momentum} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ (a : Obs) (f : Test), tsupport f ⊆ U ∧
      shiftPhase J z (field J (sample ρ a f) (vacuum C hp)) ≠
        field J (sample ρ a f) (shiftPhase J z (vacuum C hp)) := by
  by_contra none
  obtain ⟨r,left,right,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := (0:G))) (isClosed_singleton (x := z)) (disjoint_singleton.mpr nz.symm)
  let b : Obs := ⟨fun x => (r x : ℂ),Complex.continuous_ofReal.comp r.continuous⟩
  have c := commute_from_open J ρ (shiftPhase J z) (vacuum C hp) op ne
    (fun a f supp => Classical.byContradiction fun h => none ⟨a,f,supp,h⟩) b
  rw [shiftPhase_vacuum,field_vacuum,shiftPhase_apply] at c
  have e := J.embed.injective c
  let v := ContinuousMap.toLp 2 μ ℂ b
  have read : ⇑v =ᵐ[μ] ⇑b := ContinuousMap.coeFn_toLp μ b
  have same : (fun x => b (x+z)) =ᵐ[μ] ⇑b := by
    filter_upwards [pullPhase_read z v, read,
      (measurePreserving_add_right μ z).quasiMeasurePreserving.ae read,
      Lp.ext_iff.mp e] with x a h g k
    exact g.symm.trans (a.symm.trans (k.trans h))
  have eq := Measure.eq_of_ae_eq same (b.continuous.comp (continuous_id.add_const z)) b.continuous
  have at0 : b (0+z) = b 0 := congrFun eq 0
  rw [zero_add] at at0
  exact one_ne_zero ((show r z = (1:ℝ) from right (mem_singleton _)).symm.trans
    ((Complex.ofReal_injective at0).trans (show r 0 = 0 from left (mem_singleton _))))

end
end Foundations.Substitutions.YangMills.Spectral.Direct

namespace Foundations.Substitutions.YangMills.Spectral.Direct
open Set Model Model.PisotMassGap
open PisotSpec.AdelicSadic SadicGeomContext
open scoped InnerProductSpace Classical
noncomputable section

variable (F : Family 4)

theorem tick_nonzero (i : Fin 4) :
    (canonicalCtx F).project ((canonicalCtx F).tick i) ≠ 0 := by
  intro zero
  let seq : ℕ → F.ι := fun _ => Classical.arbitrary F.ι
  let h : 2 ≤ 4 := by decide
  let G := canonicalCtx F
  obtain ⟨x,hx⟩ := (G.decode_orbit seq h i rfl (1 : ℕ)).exists
  have same : G.orbit i (1 : ℕ) x = x := by
    change x + ((1 : ℕ) : ℤ) • (canonicalCtx F).project ((canonicalCtx F).tick i) = x
    rw [zero,smul_zero]
    exact add_zero x
  rw [Function.comp_apply,same,Function.comp_apply] at hx
  let w := G.decode seq h i rfl x
  exact G.subshift_aperiodic h seq w.val w.property 1 Nat.one_pos (congrArg Subtype.val hx.symm)

/-- The same pair of decoded observations has the same Haar probability
when computed by pulling either window back along the opposite shift. -/
theorem reverse_history (seq : ℕ → F.ι) (i : Fin 4) (t : ℤ)
    (A B : Set (ShiftSpace F seq)) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    let G := canonicalCtx F
    let read := G.decode seq (by decide) i rfl
    G.haar (read ⁻¹' A ∩ G.orbit i t ⁻¹' (read ⁻¹' B)) =
      G.haar (G.orbit i (-t) ⁻¹' (read ⁻¹' A) ∩ read ⁻¹' B) := by
  intro G read
  have meas : MeasurableSet (G.orbit i (-t) ⁻¹' (read ⁻¹' A) ∩ read ⁻¹' B) :=
    ((G.move_haar i (-t)).measurable (G.decode_meas seq (by decide) i rfl ha)).inter
      (G.decode_meas seq (by decide) i rfl hb)
  rw [← (G.move_haar i t).measure_preimage meas.nullMeasurableSet]
  apply congrArg G.haar
  ext x
  have inv : G.orbit i (-t) (G.orbit i t x) = x := by
    have cancel {D : Type} [AddCommGroup D] (a b : D) : a + t • b + (-t) • b = a := by
      rw [neg_zsmul,add_neg_cancel_right]
    exact cancel x (G.project (G.tick i))
  simp only [mem_inter_iff,mem_preimage,inv]

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp (canonicalCtx F).haar)

theorem tick_response (i : Fin 4) {U : Set Momentum} (op : IsOpen U) (ne : U.Nonempty) :
    let z := (canonicalCtx F).project ((canonicalCtx F).tick i)
    ∃ (a : ContinuousMap (GroupSpace (canonicalCtx F)) ℂ) (f : SchwartzMap Momentum ℂ),
      tsupport f ⊆ U ∧
      shiftPhase J z (field J (sample (lift F 0) a f) (vacuum C hp)) ≠
        field J (sample (lift F 0) a f) (shiftPhase J z (vacuum C hp)) :=
  shift_response J (lift F 0) _ (tick_nonzero F i) op ne

end
end Foundations.Substitutions.YangMills.Spectral.Direct

#print axioms Foundations.Substitutions.YangMills.Spectral.Direct.reverse_inner
#print axioms Foundations.Substitutions.YangMills.Spectral.Direct.reverse_history
#print axioms Foundations.Substitutions.YangMills.Spectral.Direct.tick_response
