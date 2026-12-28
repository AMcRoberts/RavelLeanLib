import Foundations.Substitutions.YangMills.PortTransport

/-! The two-clock transport during a live input. The receiver is fixed
in space while its own clock runs. We integrate in local time, with the
incidence dilation used only in the spacetime chart. -/
namespace Foundations.Substitutions.YangMills.Spectral
open Set Filter MeasureTheory Model Model.PisotMassGap
open Evolution Evolution.HistorySupport Evolution.BoundaryClock Evolution.CausalSectors
open Evolution.LorentzChart PisotSpec PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical ENNReal Topology
noncomputable section

namespace Direct

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [AddCommGroup G] [IsTopologicalAddGroup G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [μ.InnerRegularCompactLTTop]
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp μ)

theorem shift_continuous (z : ℝ → G) (hz : Continuous z) (v : Physical C) :
    Continuous fun t => shiftPhase J (z t) v := by
  let m : ContinuousMap (ℝ × G) G :=
    ⟨fun p => p.2 + z p.1,continuous_snd.add (hz.comp continuous_fst)⟩
  have h (t : ℝ) : MeasurePreserving (m.curry t) μ μ := measurePreserving_add_right μ (z t)
  let u := J.embed.toContinuousLinearMap.adjoint v
  exact J.embed.continuous.comp ((continuous_const (y := u)).compMeasurePreservingLp
    m.curry.continuous h (by simp : (2:ℝ≥0∞) ≠ ⊤))

omit [CompactSpace G] [T2Space G] [μ.InnerRegularCompactLTTop] in
theorem shift_norm (onto : Function.Surjective J.embed) (z : G) (v : Physical C) :
    ‖shiftPhase J z v‖ = ‖v‖ := by
  obtain ⟨x,rfl⟩ := onto v
  rw [shiftPhase_apply,J.embed.norm_map,J.embed.norm_map,LinearIsometry.norm_map]

end Direct

namespace Gate
variable {F : Family 4} {seq : ℕ → F.ι} {base : Addr 4} {D : Finset (Addr 4)}
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp (canonicalCtx F).haar) (axis : Fin 4)
    (i : F.ι) (k : ℕ) (M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3)
local notation "Input" => Gate seq base D F.ell

def interval (a : Input) : Set ℝ := Icc a.arrival.port.atTime a.consumption.port.atTime

def track (a : Input) (t : ℝ) : Momentum :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (spatial (M (real (CausalSectors.chart (F.subst i) k 0 a.port.site)))).ofLp (F.beta^k * t))

theorem track_cont (a : Input) : Continuous (a.track i k M) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun r => ?_) j
  · simp only [Fin.snoc_last]
    exact continuous_const.mul continuous_id
  · simp only [Fin.snoc_castSucc]
    exact continuous_const

theorem track_clock (a : Input) (t : ℝ) : energy (a.track i k M t) / F.beta^k = t := by
  have h : energy (a.track i k M t) = F.beta^k * t :=
    Fin.snoc_last (α := fun _ : Fin 4 => ℝ) (F.beta^k * t)
      (spatial (M (real (CausalSectors.chart (F.subst i) k 0 a.port.site)))).ofLp
  rw [h,mul_div_cancel_left₀ _ (pow_ne_zero _ (zero_lt_one.trans F.pisot.2.1).ne')]

/-- Use the project's ambient lift for the displacement relative to
the receiver's scheduled consumption. The finite coordinate remains the
actual step throughout. -/
def live (a : Input) (t : ℝ) : Input :=
  {a with step := ((a.track i k M t - a.track i k M a.consumption.port.atTime).ofLp,0) + a.step}

theorem live_end (a : Input) : a.live i k M a.consumption.port.atTime = a := by
  unfold live
  rw [sub_self,show ((0 : Momentum).ofLp,(0 : Internal F.mat)) = (0 : Ambient F.mat) from rfl,zero_add]

theorem live_transport (a : Input) (t : ℝ) :
    (canonicalCtx F).project (a.live i k M t).step =
      Direct.lift F a.step (a.track i k M t - a.track i k M a.consumption.port.atTime) := rfl

theorem live_advance (a : Input) (s t : ℝ) :
    (a.live i k M t).step =
      ((a.track i k M t - a.track i k M s).ofLp,0) + (a.live i k M s).step := by
  let q (r : ℝ) : Ambient F.mat := ((a.track i k M r).ofLp,0)
  change q t - q a.consumption.port.atTime + a.step = q t - q s + (q s - q a.consumption.port.atTime + a.step)
  abel

def directed (a : Input) (back : Bool) (t : ℝ) : Input :=
  if back then (a.live i k M t).reverse else a.live i k M t

def kernel (a : Input) (back : Bool) (t : ℝ) :=
  (a.directed i k M back t).actionAt J axis

theorem kernel_adjoint (onto : Function.Surjective J.embed) (a : Input) (back : Bool)
    (t : ℝ) (x y : Physical C) :
    ⟪a.kernel J axis i k M back t x,y⟫_ℂ =
      ⟪x,a.kernel J axis i k M (!back) t y⟫_ℂ := by
  cases back
  · exact (a.live i k M t).reverse_inner J axis onto x y
  · exact (a.live i k M t).reverse.reverse_inner J axis onto x y |>.trans
      (by simp only [kernel,directed,reverse,neg_neg,Bool.not_true,if_false,Bool.false_eq_true])

theorem kernel_cont (a : Input) (back : Bool) (v : Physical C) :
    Continuous (fun t => a.kernel J axis i k M back t v) := by
  let l := J.event (decoded seq (by decide) axis a.left)
  let r := J.event (decoded seq (by decide) axis a.right)
  let z := fun t => (canonicalCtx F).project (a.live i k M t).step
  have hz : Continuous z := (Direct.lift F a.step).continuous.comp
    ((a.track_cont i k M).sub continuous_const)
  cases back
  · exact l.continuous.comp (Direct.shift_continuous J z hz (r v))
  · have hn : Continuous (fun t => (canonicalCtx F).project (-(a.live i k M t).step)) := by
      simp only [map_neg]
      exact hz.neg
    exact r.continuous.comp (Direct.shift_continuous J _ hn (l v))

end Gate
end
end Foundations.Substitutions.YangMills.Spectral

namespace Foundations.Substitutions.YangMills.Spectral.Gate
open Set Filter MeasureTheory Model Model.PisotMassGap
open Evolution Evolution.HistorySupport Evolution.BoundaryClock Evolution.CausalSectors
open Evolution.LorentzChart PisotSpec PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical ENNReal Topology
noncomputable section

variable {F : Family 4} {seq : ℕ → F.ι} {base : Addr 4} {D : Finset (Addr 4)}
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp (canonicalCtx F).haar) (axis : Fin 4)
    (i : F.ι) (k : ℕ) (M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3)
local notation "Input" => Gate seq base D F.ell
local notation "Test" => SchwartzMap Momentum ℂ

def rate (a : Input) : ℝ :=
  ‖J.event (decoded seq (by decide) axis a.left)‖ *
  ‖J.event (decoded seq (by decide) axis a.right)‖

theorem action_bound (onto : Function.Surjective J.embed) (a : Input) (v : Physical C) :
    ‖a.actionAt J axis v‖ ≤ a.rate J axis * ‖v‖ := by
  let R := J.event (decoded seq (by decide) axis a.right)
  let A := J.event (decoded seq (by decide) axis a.left)
  let z := (canonicalCtx F).project a.step
  refine (A.le_opNorm (Direct.shiftPhase J z (R v))).trans ?_
  rw [Direct.shift_norm J onto]
  change _ ≤ ‖A‖ * ‖R‖ * ‖v‖
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (R.le_opNorm v) (norm_nonneg _)

theorem kernel_bound (onto : Function.Surjective J.embed) (a : Input) (back : Bool)
    (t : ℝ) (v : Physical C) : ‖a.kernel J axis i k M back t v‖ ≤ a.rate J axis * ‖v‖ := by
  have e : (a.directed i k M back t).rate J axis = a.rate J axis := by
    cases back
    · rfl
    · exact mul_comm _ _
  exact ((a.directed i k M back t).action_bound J axis onto v).trans_eq (congrArg (· * ‖v‖) e)

theorem waiting_integrable (a : Input) (back : Bool) (f : Test) (v : Physical C) :
    IntegrableOn (fun t => f (a.track i k M t) • a.kernel J axis i k M back t v)
      a.interval volume :=
  ((f.continuous.comp (a.track_cont i k M)).smul
    (a.kernel_cont J axis i k M back v)).integrableOn_Icc

/-- A strong operator integral in receiver time. A tight port contributes
zero because its waiting interval has zero length. -/
def waiting (onto : Function.Surjective J.embed) (a : Input) (back : Bool) (f : Test) :
    Physical C →L[ℂ] Physical C := by
  let T : Module.End ℂ (Physical C) := {
    toFun := fun v => ∫ t in a.interval, f (a.track i k M t) • a.kernel J axis i k M back t v
    map_add' := by
      intro v w
      simp only [map_add,smul_add]
      exact integral_add (a.waiting_integrable J axis i k M back f v)
        (a.waiting_integrable J axis i k M back f w)
    map_smul' := by
      intro c v
      simp only [map_smul,RingHom.id_apply]
      rw [← integral_smul]
      exact integral_congr_ae (Eventually.of_forall fun t => smul_comm _ _ _) }
  refine T.mkContinuous ((∫ t in a.interval, ‖f (a.track i k M t)‖) * a.rate J axis) ?_
  intro v
  rw [mul_assoc,← integral_mul_const]
  have h : IntegrableOn (fun t => ‖f (a.track i k M t)‖) a.interval volume :=
    (f.continuous.comp (a.track_cont i k M)).norm.integrableOn_Icc
  apply norm_integral_le_of_norm_le (Integrable.mul_const h _)
  exact Eventually.of_forall fun t =>
    (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left
      (a.kernel_bound J axis i k M onto back t v) (norm_nonneg _))

variable (onto : Function.Surjective J.embed)

theorem waiting_apply (a : Input) (back : Bool) (f : Test) (v : Physical C) :
    a.waiting J axis i k M onto back f v =
      ∫ t in a.interval, f (a.track i k M t) • a.kernel J axis i k M back t v := rfl

theorem waiting_add (a : Input) (back : Bool) (f g : Test) (v : Physical C) :
    a.waiting J axis i k M onto back (f+g) v =
      a.waiting J axis i k M onto back f v + a.waiting J axis i k M onto back g v := by
  simp only [waiting_apply,add_apply,add_smul]
  exact integral_add (a.waiting_integrable J axis i k M back f v)
    (a.waiting_integrable J axis i k M back g v)

theorem waiting_scale (a : Input) (back : Bool) (c : ℂ) (f : Test) (v : Physical C) :
    a.waiting J axis i k M onto back (c • f) v = c • a.waiting J axis i k M onto back f v := by
  simp only [waiting_apply,smul_apply,smul_assoc,integral_smul]

theorem waiting_adjoint (a : Input) (back : Bool) (f g : Test)
    (conj : ∀ x, g x = starRingEnd ℂ (f x)) (x y : Physical C) :
    ⟪a.waiting J axis i k M onto back f x,y⟫_ℂ =
    ⟪x,a.waiting J axis i k M onto (!back) g y⟫_ℂ := by
  rw [waiting_apply,waiting_apply,← inner_conj_symm,
    ← integral_inner (a.waiting_integrable J axis i k M back f x),← integral_conj,
    ← integral_inner (a.waiting_integrable J axis i k M (!back) g y)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [inner_conj_symm,inner_smul_left,inner_smul_right,conj,a.kernel_adjoint J axis i k M onto]

theorem tight_zero (a : Input) (h : a.arrival.port.atTime = a.consumption.port.atTime)
    (back : Bool) (f : Test) : a.waiting J axis i k M onto back f = 0 := by
  ext1 v
  rw [waiting_apply,interval,h,Icc_self]
  simp

end
end Foundations.Substitutions.YangMills.Spectral.Gate
#print axioms Foundations.Substitutions.YangMills.Spectral.Gate.waiting_adjoint

namespace Foundations.Substitutions.YangMills.Spectral.Gate
open Set Filter MeasureTheory Model Model.PisotMassGap
open Evolution Evolution.HistorySupport Evolution.BoundaryClock Evolution.CausalSectors
open Evolution.LorentzChart PisotSpec PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical ENNReal Topology
noncomputable section

variable {F : Family 4} {seq : ℕ → F.ι} {base : Addr 4} {D : Finset (Addr 4)}
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp (canonicalCtx F).haar) (axis : Fin 4)
    (i : F.ι) (k : ℕ) (M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3)
    (onto : Function.Surjective J.embed)
local notation "Input" => Gate seq base D F.ell
local notation "Test" => SchwartzMap Momentum ℂ

def portAt (a : Input) (t : ℝ) (ht : t ∈ a.interval) : Port D F.ell :=
  {a.port with atTime := t,arrived := ht.1,pending := ht.2}

theorem directed_support (a : Input) (back : Bool) {t : ℝ} (ht : t ∈ a.interval) :
    support seq axis base (a.directed i k M back t).port =
      support seq axis base (a.portAt t ht) := by
  cases back <;> rfl

theorem product_integral_zero (a b : Input) (d e : Bool) (f g : Test)
    (h : ∀ t ∈ a.interval, ∀ r ∈ b.interval, f (a.track i k M t) ≠ 0 →
      g (b.track i k M r) ≠ 0 → ∀ v : Physical C,
      a.kernel J axis i k M d t (b.kernel J axis i k M e r v) = 0)
    (v : Physical C) :
    a.waiting J axis i k M onto d f (b.waiting J axis i k M onto e g v) = 0 := by
  rw [waiting_apply]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  by_cases hf : f (a.track i k M t) = 0
  · rw [hf,zero_smul]
  rw [waiting_apply,← (a.kernel J axis i k M d t).integral_comp_comm
    (b.waiting_integrable J axis i k M e g v)]
  apply smul_eq_zero.mpr
  right
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  rw [map_smul]
  by_cases hg : g (b.track i k M r) = 0
  · rw [hg,zero_smul]
  rw [h t ht r hr hf hg,smul_zero]

theorem waiting_spacelike (cut : ConvexCut D)
    (tm : ∀ v, time (M v) = F.ell ⬝ᵥ v) (causal : Causal (F.subst i) k M)
    (a b : Input) (d e : Bool) (f g : Test)
    (sep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, square (x-y) < 0)
    (v : Physical C) :
    a.waiting J axis i k M onto d f (b.waiting J axis i k M onto e g v) = 0 := by
  refine product_integral_zero J axis i k M onto a b d e f g ?_ v
  intro t ht r hr hf hg x
  apply product_zero J axis (a.directed i k M d t) (b.directed i k M e r)
  rw [a.directed_support axis i k M d ht,b.directed_support axis i k M e hr]
  have det : (F.subst i).mat.det ≠ 0 := by rw [F.same_mat]; exact F.nonsingular
  exact disjoint_of_spacelike seq axis base cut det (zero_lt_one.trans F.pisot.2.1)
    (F.lengths i) tm causal (sep _ (subset_tsupport _ hf) _ (subset_tsupport _ hg))

theorem directed_square_zero (a : Input) (off : Disjoint a.left a.right)
    (f g : Test) (v : Physical C) :
    a.waiting J axis i k M onto false f (a.waiting J axis i k M onto false g v) = 0 := by
  refine product_integral_zero J axis i k M onto a a false false f g ?_ v
  intro t _ r _ _ _ x
  have hl := decoded_meas seq (by decide) axis a.cl.isOpen.measurableSet
  have hr := decoded_meas seq (by decide) axis a.cr.isOpen.measurableSet
  have dis : Disjoint (decoded seq (by decide) axis a.right)
      (decoded seq (by decide) axis a.left) := Disjoint.preimage _ off.symm
  simp only [kernel,directed,Bool.false_eq_true,if_false,live,actionAt,ContinuousLinearMap.comp_apply]
  rw [event_off J hr hl dis,map_zero,map_zero]

end
end Foundations.Substitutions.YangMills.Spectral.Gate
#print axioms Foundations.Substitutions.YangMills.Spectral.Gate.waiting_spacelike
#print axioms Foundations.Substitutions.YangMills.Spectral.Gate.directed_square_zero

namespace Foundations.Substitutions.YangMills.Spectral.Gate
open Set Filter MeasureTheory Model Model.PisotMassGap
open Evolution Evolution.HistorySupport Evolution.BoundaryClock Evolution.CausalSectors
open Evolution.LorentzChart PisotSpec PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical ENNReal Topology
noncomputable section

variable {F : Family 4} {seq : ℕ → F.ι} {base : Addr 4} {D : Finset (Addr 4)}
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp (canonicalCtx F).haar) (axis : Fin 4)
    (i : F.ι) (k : ℕ) (M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3)
    (onto : Function.Surjective J.embed)
local notation "Input" => Gate seq base D F.ell
local notation "Test" => SchwartzMap Momentum ℂ

/-- A nonzero continuous response during a positive wait is
detected by tests supported arbitrarily close to that time. The integral
is over the actual wait, with Lebesgue measure and no endpoint atom. -/
theorem recover_endpoint (a : Input) {time : ℝ} (wait : a.arrival.port.atTime < time)
    (pending : time ≤ a.consumption.port.atTime)
    {U : Set Momentum} (op : IsOpen U) (hx : a.track i k M time ∈ U)
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (v : ℝ → Y) (cv : Continuous v)
    (zero : ∀ f : Test, tsupport f ⊆ U →
      (∫ t in a.interval, f (a.track i k M t) • v t) = 0) :
    v time = 0 := by
  let finish := time
  let start := a.arrival.port.atTime
  let p := a.track i k M
  by_contra ne
  let Q := Complex.reCLM.comp ((innerSL ℂ (v finish)).restrictScalars ℝ)
  let h := fun t => Q (v t)
  have ch : Continuous h := Q.continuous.comp cv
  have pos : 0 < h finish := by
    change 0 < (⟪v finish,v finish⟫_ℂ).re
    rw [inner_self_eq_norm_sq_to_K]
    change 0 < ((‖v finish‖ : ℂ)^2).re
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr ne)
  let V := U ∩ {x : Momentum | 0 < h (energy x / F.beta^k)}
  have ov : IsOpen V := op.inter (isOpen_lt continuous_const
    (ch.comp (energy_cont.div_const _)))
  have mem : p finish ∈ V := ⟨hx,by
    change 0 < h (energy (a.track i k M finish) / F.beta^k)
    rwa [track_clock]⟩
  obtain ⟨b,supp,compact,smooth,ran,atEnd⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ov.mem_nhds mem)
  let f : Test := (compact.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp smooth)
  have sub : tsupport f ⊆ U := by
    apply Subset.trans (closure_mono _) (supp.trans inter_subset_left)
    intro x h e
    exact h ((congrArg Complex.ofReal e).trans Complex.ofReal_zero)
  let g := fun t => b (p t) * h t
  have cg : Continuous g := (smooth.continuous.comp (a.track_cont i k M)).mul ch
  have nonneg : 0 ≤ g := by
    intro t
    by_cases e : b (p t) = 0
    · change 0 ≤ b (p t) * _
      rw [e,zero_mul]
    have good : 0 < h (energy (a.track i k M t) / F.beta^k) :=
      (supp (subset_tsupport b e)).2
    rw [track_clock] at good
    exact mul_nonneg (ran (mem_range_self _)).1 good.le
  have gt : 0 < g finish := by
    change 0 < b (p finish) * h finish
    rwa [atEnd,one_mul]
  have live : 0 < ∫ t in a.interval, g t := by
    rw [integral_pos_iff_support_of_nonneg nonneg
      (show IntegrableOn g a.interval volume from cg.integrableOn_Icc),
      Measure.restrict_apply' (show MeasurableSet a.interval from measurableSet_Icc)]
    have near : ∀ᶠ t in 𝓝[<] finish, 0 < g t :=
      cg.continuousWithinAt.eventually (lt_mem_nhds gt)
    obtain ⟨t,ht,edge⟩ := (near.and (Ioo_mem_nhdsLT wait)).exists
    refine lt_of_lt_of_le (((isOpen_lt continuous_const cg).inter isOpen_Ioo).measure_pos
      volume ⟨t,ht,show t ∈ Ioo start finish from edge⟩) (measure_mono ?_)
    exact fun t ht => ⟨ht.1.ne',⟨ht.2.1.le,ht.2.2.le.trans pending⟩⟩
  apply live.ne'
  have int : IntegrableOn (fun t => f (p t) • v t) a.interval volume :=
    ((f.continuous.comp (a.track_cont i k M)).smul cv).integrableOn_Icc
  have eq := Q.integral_comp_comm int
  rw [show (∫ t in a.interval, f (p t) • v t) = 0 from zero f sub,map_zero] at eq
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) eq
  change b (p t) * Q (v t) = Q ((b (p t) : ℂ) • v t)
  rw [Complex.coe_smul,map_smul]
  rfl

theorem recover_action (a : Input) {time : ℝ} (wait : a.arrival.port.atTime < time)
    (pending : time ≤ a.consumption.port.atTime)
    {U : Set Momentum} (op : IsOpen U) (hx : a.track i k M time ∈ U)
    (back : Bool) (B : Physical C →L[ℂ] Physical C) (v w : Physical C)
    (h : ∀ f : Test, tsupport f ⊆ U →
      B (a.waiting J axis i k M onto back f v) = a.waiting J axis i k M onto back f w) :
    B (a.kernel J axis i k M back time v) =
      a.kernel J axis i k M back time w := by
  apply sub_eq_zero.mp
  refine a.recover_endpoint i k M wait pending op hx
    (fun t => B (a.kernel J axis i k M back t v) - a.kernel J axis i k M back t w)
    ((B.continuous.comp (a.kernel_cont J axis i k M back v)).sub
      (a.kernel_cont J axis i k M back w)) ?_
  intro f hf
  have iv := a.waiting_integrable J axis i k M back f v
  have iw := a.waiting_integrable J axis i k M back f w
  have e := h f hf
  rw [waiting_apply,waiting_apply,← B.integral_comp_comm iv] at e
  have z := integral_sub (B.integrable_comp iv) iw
  rw [e,sub_self] at z
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) z
  simp only [smul_sub,map_smul]

theorem track_order (a : Input) {s t : ℝ} (h : s < t) :
    energy (a.track i k M s) < energy (a.track i k M t) ∧
    0 < square (a.track i k M t - a.track i k M s) := by
  have lt : energy (a.track i k M s) < energy (a.track i k M t) := by
    have ht := h
    rw [← a.track_clock i k M s,← a.track_clock i k M t] at ht
    exact (div_lt_div_iff_of_pos_right (pow_pos (zero_lt_one.trans F.pisot.2.1) _)).mp ht
  have z : space (a.track i k M t - a.track i k M s) = 0 := by
    ext j
    change a.track i k M t j.castSucc - a.track i k M s j.castSucc = 0
    simp only [track,WithLp.ofLp_toLp,Fin.snoc_castSucc,sub_self]
  refine ⟨lt,?_⟩
  rw [square,z,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  exact sq_pos_of_pos (sub_pos.mpr lt)

include i in
theorem interaction_budget (a : Input) (j : Fin 4)
    (edge : a.port.site = a.port.prev + Pi.single j 1) :
    let flight := F.beta^k * F.ell j
    let hold := F.beta^k * (a.consumption.port.atTime - a.arrival.port.atTime)
    let elapsed := F.beta^k * (a.consumption.port.atTime - date D F.ell a.port.prev)
    0 < flight ∧ 0 ≤ hold ∧ flight + hold = elapsed ∧
    flight / elapsed + hold / elapsed = 1 ∧
    ∀ distance : ℝ, distance / elapsed = distance / flight * (1 - hold / elapsed) := by
  intro flight hold elapsed
  have pos := pow_pos (zero_lt_one.trans F.pisot.2.1) k
  have f : 0 < flight := mul_pos pos ((F.lengths i).1 j)
  have h : 0 ≤ hold := mul_nonneg pos.le (sub_nonneg.mpr a.consumption.port.arrived)
  have eq : flight + hold = elapsed := by
    change F.beta^k * F.ell j + F.beta^k * (date D F.ell a.port.site -
      incoming D F.ell a.port.prev a.port.site) = _
    rw [← mul_add,incoming,edge,weight_step,add_sub_cancel_left,← sub_sub,
      add_sub_cancel]
    exact congrArg (fun x => F.beta^k * (date D F.ell x - date D F.ell a.port.prev)) edge.symm
  have e : 0 < elapsed := eq ▸ add_pos_of_pos_of_nonneg f h
  have sum : flight / elapsed + hold / elapsed = 1 := by
    rw [← add_div,eq,div_self e.ne']
  refine ⟨f,h,eq,sum,fun r => ?_⟩
  rw [← sum,add_sub_cancel_right,← mul_div_assoc,div_mul_cancel₀ _ f.ne']

end
end Foundations.Substitutions.YangMills.Spectral.Gate
