import Foundations.Substitutions.YangMills.AdelicTransport
import Foundations.Substitutions.Evolution.HistorySupport

/-! Conditional transport between finite observations of the same
incoming face. Both endpoint conditions refer to one decoded trajectory.
The next phase is obtained by the native quotient action. -/
namespace Foundations.Substitutions.YangMills.Spectral
open Set MeasureTheory Model Model.PisotMassGap Evolution Evolution.HistorySupport
open Evolution.BoundaryClock Evolution.CausalSectors Evolution.LorentzChart
open PisotSpec PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical
noncomputable section

variable {F : Family 4} (seq : ℕ → F.ι) (base : Addr 4)
    (D : Finset (Addr 4)) (ℓ : Fin 4 → ℝ)
local notation "W" => ShiftSpace F seq

structure Gate where
  port : Port D ℓ
  left : Set W
  right : Set W
  cl : IsClopen left
  cr : IsClopen right
  source : left ⊆ slice seq base port
  target : right ⊆ slice seq base port
  availableLeft : Available seq port.r left
  availableRight : Available seq port.r right
  step : Ambient F.mat

variable {seq base D ℓ} {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp (canonicalCtx F).haar) (axis : Fin 4)

namespace Gate

def reverse (a : Gate seq base D ℓ) : Gate seq base D ℓ :=
  ⟨a.port,a.right,a.left,a.cr,a.cl,a.target,a.source,a.availableRight,a.availableLeft,-a.step⟩

def actionAt (a : Gate seq base D ℓ) : Physical C →L[ℂ] Physical C :=
  (J.event (decoded seq (by decide) axis a.left)).comp
    ((Direct.shiftPhase J ((canonicalCtx F).project a.step)).comp
      (J.event (decoded seq (by decide) axis a.right)))

theorem reverse_inner (onto : Function.Surjective J.embed)
    (a : Gate seq base D ℓ) (v w : Physical C) :
    ⟪a.actionAt J axis v,w⟫_ℂ = ⟪v,a.reverse.actionAt J axis w⟫_ℂ := by
  simp only [actionAt,reverse,ContinuousLinearMap.comp_apply,map_neg]
  rw [← ContinuousLinearMap.adjoint_inner_right,
    J.selfAdjoint (decoded_meas seq (by decide) axis a.cl.isOpen.measurableSet),
    Direct.reverse_inner J onto,
    ← ContinuousLinearMap.adjoint_inner_left (J.event (decoded seq (by decide) axis a.right)),
    J.selfAdjoint (decoded_meas seq (by decide) axis a.cr.isOpen.measurableSet)]

theorem event_product {s t : Set (canonicalCtx F).GroupSpace} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (v : Physical C) : J.event s (J.event t v) = J.event (s ∩ t) v :=
  DFunLike.congr_fun (J.joint hs ht) v

theorem event_off {s t : Set (canonicalCtx F).GroupSpace} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (off : Disjoint s t) (v : Physical C) : J.event s (J.event t v) = 0 := by
  rw [event_product J hs ht,disjoint_iff_inter_eq_empty.mp off,JointVacuum.event,
    Foundations.Substitutions.YangMills.Spectral.empty]
  simp

theorem product_zero (a b : Gate seq base D ℓ)
    (off : Disjoint (support seq axis base a.port) (support seq axis base b.port))
    (v : Physical C) : a.actionAt J axis (b.actionAt J axis v) = 0 := by
  have dis : Disjoint (decoded seq (by decide) axis a.right)
      (decoded seq (by decide) axis b.left) :=
    off.mono (preimage_mono a.target) (preimage_mono b.source)
  simp only [actionAt,ContinuousLinearMap.comp_apply]
  rw [event_off J (decoded_meas seq (by decide) axis a.cr.isOpen.measurableSet)
      (decoded_meas seq (by decide) axis b.cl.isOpen.measurableSet) dis,map_zero,map_zero]

theorem spacelike {σ : Subst 4} {β : ℝ} {k : ℕ}
    {chartMap : (Fin 4 → ℝ) →ₗ[ℝ] Event 3}
    (cut : ConvexCut D) (det : σ.mat.det ≠ 0) (pos : 0 < β) (len : σ.LengthVec β ℓ)
    (tm : ∀ v, time (chartMap v) = ℓ ⬝ᵥ v) (causal : Causal σ k chartMap)
    (a b : Gate seq base D ℓ)
    (sp : minkowskiSquare (position σ β k chartMap a.port - position σ β k chartMap b.port) < 0)
    (v : Physical C) :
    a.actionAt J axis (b.actionAt J axis v) = b.actionAt J axis (a.actionAt J axis v) := by
  have off := disjoint_of_spacelike seq axis base cut det pos len tm causal sp
  exact (a.product_zero J axis b off v).trans (b.product_zero J axis a off.symm v).symm

def indicator (a : Port D ℓ) (B : Set W) (cl : IsClopen B) (h : B ⊆ slice seq base a)
    (avail : Available seq a.r B) :
    Gate seq base D ℓ := ⟨a,B,B,cl,cl,h,h,avail,avail,0⟩

theorem indicator_apply (a : Port D ℓ) (B : Set W) (cl : IsClopen B) (h : B ⊆ slice seq base a)
    (avail : Available seq a.r B) (v : Physical C) :
    (indicator a B cl h avail).actionAt J axis v = J.event (decoded seq (by decide) axis B) v := by
  let s := decoded seq (by decide) axis B
  have hs := decoded_meas seq (by decide) axis cl.isOpen.measurableSet
  have zero (x : Lp ℂ 2 ((canonicalCtx F).haar)) : Direct.shiftPhase J 0 (J.embed x) = J.embed x := by
    rw [Direct.shiftPhase_apply]
    apply congrArg J.embed
    apply Lp.ext
    exact (Direct.pullPhase_read 0 x).mono fun y e => e.trans (congrArg x (add_zero y))
  have eq : Direct.shiftPhase J 0 (J.event s v) = J.event s v :=
    zero (projection ((canonicalCtx F).haar) s (J.embed.toContinuousLinearMap.adjoint v))
  change J.event s (Direct.shiftPhase J ((canonicalCtx F).project 0) (J.event s v)) = _
  rw [map_zero,eq,event_product J hs hs,inter_self]

end Gate
end
end Foundations.Substitutions.YangMills.Spectral

namespace Foundations.Substitutions.YangMills.Spectral
open Set MeasureTheory Model Model.PisotMassGap Evolution Evolution.HistorySupport
open Evolution.BoundaryClock Evolution.CausalSectors Evolution.LorentzChart
open PisotSpec PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}

private theorem crossing_ne {G : Type} [TopologicalSpace G] [AddCommGroup G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] (J : JointVacuum C hp μ)
    (z : G) (B : Set G) (hb : MeasurableSet B)
    (cross : ¬ ∀ᵐ x ∂μ, x+z ∈ B → x ∈ B) :
    J.event Bᶜ (Direct.shiftPhase J z (J.event B (vacuum C hp))) ≠ 0 := by
  intro zero
  let v := constantVacuum μ
  let u := projection μ B v
  let w := Direct.pullPhase μ z u
  rw [← J.initial,J.apply_event,Direct.shiftPhase_apply,J.apply_event] at zero
  have e : projection μ Bᶜ w = 0 := J.embed.injective (zero.trans (map_zero _).symm)
  have h : ⇑u =ᵐ[μ] B.indicator (fun _ => (1:ℂ)) := by
    filter_upwards [Spectral.read μ hb v,Lp.coeFn_const 2 μ (1:ℂ)] with x a b
    rw [a]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      exact b
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
  apply cross
  have out := Spectral.read μ hb.compl w
  rw [e] at out
  filter_upwards [out,Lp.coeFn_zero ℂ 2 μ,Direct.pullPhase_read z u,
    (measurePreserving_add_right μ z).quasiMeasurePreserving.ae h] with x a b c d
  intro hx
  by_contra off
  have cw : w x = u (x+z) := c
  rw [indicator_of_mem (show x ∈ Bᶜ from off),cw,d,indicator_of_mem hx,b] at a
  exact zero_ne_one a

variable {F : Family 4} (seq : ℕ → F.ι) (axis : Fin 4) {base : Addr 4}
    {D : Finset (Addr 4)} (ℓ : Fin 4 → ℝ)
    (J : JointVacuum C hp (canonicalCtx F).haar)

/-- At a genuine change of first letter the directed transition is from
one cylinder to its complement. Reading the first port before and after
this transition gives different vectors, already on the native vacuum. -/
theorem first_response (cut : ConvexCut D) (startMem : base ∈ D)
    (fan : ∀ i : Fin 4, base + Pi.single i 1 ∈ D) :
    ∃ a b : Gate seq base D ℓ, a.port = start base ℓ startMem ∧
      (∃ i, b.port = firstPort base ℓ cut startMem i (fan i)) ∧
      (∃ c : Gate seq base D ℓ, c.port = a.port ∧ c.actionAt J axis = b.actionAt J axis) ∧
      a.actionAt J axis (b.actionAt J axis (vacuum C hp)) ≠
        b.actionAt J axis (a.actionAt J axis (vacuum C hp)) := by
  obtain ⟨i,cross⟩ := changes seq axis
  let G := canonicalCtx F
  let z := G.project (G.tick axis)
  let A := initial seq i
  have cl := initial_clopen seq i
  let B := decoded seq (by decide) axis A
  have hb : MeasurableSet B := decoded_meas seq (by decide) axis cl.isOpen.measurableSet
  let a : Gate seq base D ℓ :=
    ⟨start base ℓ startMem,Aᶜ,A,cl.compl,cl,by rw [start_all]; exact subset_univ _,
      by rw [start_all]; exact subset_univ _,
      fun v w e => not_congr (available_first seq i 0 v w e),available_first seq i 0,G.tick axis⟩
  have sub : A ⊆ slice seq base (firstPort base ℓ cut startMem i (fan i)) :=
    fun w h => (first_iff seq base cut startMem i (fan i) w).mpr h
  let b := Gate.indicator (firstPort base ℓ cut startMem i (fan i)) A cl sub (available_first seq i 1)
  have act (v : Physical C) : b.actionAt J axis v = J.event B v :=
    Gate.indicator_apply J axis _ A cl sub (available_first seq i 1) v
  have cover : A ⊆ slice seq base (start base ℓ startMem) := by
    rw [start_all]; exact subset_univ _
  let c := Gate.indicator (start base ℓ startMem) A cl cover (available_first seq i 0)
  have same : c.actionAt J axis = b.actionAt J axis := by
    ext1 v
    exact (Gate.indicator_apply J axis _ A cl cover (available_first seq i 0) v).trans (act v).symm
  refine ⟨a,b,rfl,⟨i,rfl⟩,⟨c,rfl,same⟩,?_⟩
  have step (v : Physical C) : a.actionAt J axis v =
      J.event Bᶜ (Direct.shiftPhase J z (J.event B v)) := rfl
  rw [act,act,step,step,Gate.event_product J hb hb,inter_self,
    Gate.event_off J hb hb.compl disjoint_compl_right]
  exact crossing_ne J z B hb cross

end
end Foundations.Substitutions.YangMills.Spectral
#print axioms Foundations.Substitutions.YangMills.Spectral.first_response

namespace Foundations.Substitutions.YangMills.Spectral.Gate
open Set MeasureTheory Model Model.PisotMassGap Evolution Evolution.HistorySupport
open Evolution.CausalSectors
open PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {F : Family 4} {seq : ℕ → F.ι} {base : Addr 4}
    {D : Finset (Addr 4)} {ℓ : Fin 4 → ℝ}
    (J : JointVacuum C hp (canonicalCtx F).haar) (axis : Fin 4)

/-- The exact histories that take part in a localized displacement. -/
def active (a : Gate seq base D ℓ) : Set (canonicalCtx F).GroupSpace :=
  decoded seq (by decide) axis a.left ∩
    (fun x => x + (canonicalCtx F).project a.step) ⁻¹' decoded seq (by decide) axis a.right

theorem active_meas (a : Gate seq base D ℓ) : MeasurableSet (a.active axis) :=
  (decoded_meas seq (by decide) axis a.cl.isOpen.measurableSet).inter
    ((measurable_id.add_const _) (decoded_meas seq (by decide) axis a.cr.isOpen.measurableSet))

theorem on_history (a : Gate seq base D ℓ) (v : Lp ℂ 2 (canonicalCtx F).haar) :
    a.actionAt J axis (J.embed v) =
      J.event (a.active axis) (Direct.shiftPhase J ((canonicalCtx F).project a.step) (J.embed v)) := by
  let μ := (canonicalCtx F).haar
  let z := (canonicalCtx F).project a.step
  let B := decoded seq (by decide) axis a.right
  let A := decoded seq (by decide) axis a.left
  have ha := decoded_meas seq (by decide) axis a.cl.isOpen.measurableSet
  have hb := decoded_meas seq (by decide) axis a.cr.isOpen.measurableSet
  simp only [actionAt,ContinuousLinearMap.comp_apply,J.apply_event,Direct.shiftPhase_apply]
  apply congrArg J.embed
  apply Lp.ext
  filter_upwards [Spectral.read μ ha (Direct.pullPhase μ z (projection μ B v)),
    Direct.pullPhase_read z (projection μ B v),
    (measurePreserving_add_right μ z).quasiMeasurePreserving.ae (Spectral.read μ hb v),
    Spectral.read μ (a.active_meas axis) (Direct.pullPhase μ z v),
    Direct.pullPhase_read z v] with x e f g h l
  rw [e,h]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx,f,g]
    by_cases hy : x + z ∈ B
    · rw [indicator_of_mem hy,indicator_of_mem (show x ∈ a.active axis from ⟨hx,hy⟩),l]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show x ∉ a.active axis from fun p => hy p.2)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ a.active axis from fun p => hx p.1)]

theorem vacuum_read (a : Gate seq base D ℓ) :
    ⟪vacuum C hp,a.actionAt J axis (vacuum C hp)⟫_ℂ =
      ((canonicalCtx F).haar.real (a.active axis) : ℂ) := by
  rw [← J.initial,a.on_history,J.initial,Direct.shiftPhase_vacuum]
  exact J.expectation (a.active_meas axis)

end
end Foundations.Substitutions.YangMills.Spectral.Gate
#print axioms Foundations.Substitutions.YangMills.Spectral.Gate.vacuum_read

namespace Foundations.Substitutions.YangMills.Spectral.Gate
open Set MeasureTheory Model Model.PisotMassGap Evolution Evolution.HistorySupport
open Evolution.CausalSectors
open PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {F : Family 4} (J : JointVacuum C hp (canonicalCtx F).haar) (seq : ℕ → F.ι)
    (axis : Fin 4) {base : Addr 4} {D : Finset (Addr 4)} (ℓ : Fin 4 → ℝ)
local notation "W" => ShiftSpace F seq
local notation "E" => fun X : Set W => J.event (decoded seq (by decide) axis X)

theorem full_event (onto : Function.Surjective J.embed) (v : Physical C) :
    J.event univ v = v := by
  obtain ⟨x,rfl⟩ := onto v
  rw [J.apply_event,full]
  rfl

theorem compl_event (onto : Function.Surjective J.embed)
    {X : Set (canonicalCtx F).GroupSpace} (m : MeasurableSet X) :
    J.event Xᶜ = 1 - J.event X := by
  ext1 v
  obtain ⟨x,rfl⟩ := onto v
  rw [sub_apply,J.apply_event,J.apply_event]
  change J.embed _ = J.embed x - J.embed _
  rw [← map_sub]
  apply congrArg J.embed
  apply Lp.ext
  filter_upwards [Spectral.read _ m.compl x,Spectral.read _ m x,
    Lp.coeFn_sub x (projection _ X x)] with y a b c
  rw [a,c,Pi.sub_apply,b]
  by_cases h : y ∈ X
  · rw [indicator_of_notMem (show y ∉ Xᶜ from fun q => q h),indicator_of_mem h,sub_self]
  · rw [indicator_of_mem (show y ∈ Xᶜ from h),indicator_of_notMem h,sub_zero]

theorem letter_shift (onto : Function.Surjective J.embed) (t : ℤ) (i : Fin 4) :
    let z := t • (canonicalCtx F).project ((canonicalCtx F).tick axis)
    (Direct.shiftPhase J z).comp (E (initial seq i)) =
      (E {w | w.val t = i}).comp (Direct.shiftPhase J z) := by
  intro z
  let G := canonicalCtx F
  let read := G.decode seq (by decide) axis rfl
  let A := decoded seq (by decide) axis (initial seq i)
  let B := decoded seq (by decide) axis {w | w.val t = i}
  have ma : MeasurableSet A := decoded_meas _ _ _ (initial_clopen seq i).isOpen.measurableSet
  have cont : Continuous (fun w : W => w.val t) :=
    (continuous_apply t).comp continuous_subtype_val
  have mb : MeasurableSet B := decoded_meas seq (by decide) axis
    (cont.measurable (measurableSet_singleton i))
  ext1 v
  obtain ⟨w,rfl⟩ := onto v
  simp only [ContinuousLinearMap.comp_apply,J.apply_event,Direct.shiftPhase_apply]
  apply congrArg J.embed
  apply Lp.ext
  filter_upwards [Direct.pullPhase_read z (projection G.haar A w),
    (measurePreserving_add_right G.haar z).quasiMeasurePreserving.ae (Spectral.read G.haar ma w),
    Spectral.read G.haar mb (Direct.pullPhase G.haar z w), Direct.pullPhase_read z w,
    G.decode_orbit seq (by decide) axis rfl t] with x a b c d h
  have same : x + z ∈ A ↔ x ∈ B := by
    change read (x + z) = iterateShift seq t (read x) at h
    change (read (x+z)).val 0 = i ↔ (read x).val t = i
    rw [h]
    change (read x).val (0+t) = i ↔ _
    rw [zero_add]
  rw [a,b,c]
  by_cases hx : x ∈ B
  · rw [indicator_of_mem (same.mpr hx),indicator_of_mem hx,d]
  · rw [indicator_of_notMem (mt same.mp hx),indicator_of_notMem hx]

/-- The opening reads a single letter. Products and reversal of the
transport recover every finite window, without supplying that window
as an additional observation at the opening. -/
theorem generated (onto : Function.Surjective J.embed) (mem : base ∈ D)
    (P : (Physical C →L[ℂ] Physical C) → Prop)
    (minus : ∀ A, P A → P (1-A))
    (mul : ∀ A B, P A → P B → P (A.comp B))
    (port : ∀ a : Gate seq base D ℓ, a.port = start base ℓ mem → P (a.actionAt J axis)) :
    ∀ X : Set W, IsClopen X → P (E X) := by
  let p := start base ℓ mem
  have sub (X : Set W) : X ⊆ slice seq base p := by unfold p; rw [start_all]; exact subset_univ _
  have now (X : Set W) (h : IsClopen X) (ok : Available seq 0 X) : P (E X) := by
    let a := indicator p X h (sub X) ok
    have e : a.actionAt J axis = E X := ContinuousLinearMap.ext (indicator_apply J axis p X h (sub X) ok)
    exact e ▸ port a rfl
  have shift (t : ℤ) : P (Direct.shiftPhase J (t • (canonicalCtx F).project ((canonicalCtx F).tick axis))) := by
    let a : Gate seq base D ℓ := ⟨p,univ,univ,isClopen_univ,isClopen_univ,sub _,sub _,
      available_all seq 0,available_all seq 0,t • (canonicalCtx F).tick axis⟩
    have h := port a rfl
    have e : a.actionAt J axis =
        Direct.shiftPhase J (t • (canonicalCtx F).project ((canonicalCtx F).tick axis)) := by
      ext1 v
      simp only [a,actionAt,decoded,preimage_univ,map_zsmul,ContinuousLinearMap.comp_apply,
        full_event J onto]
    exact e ▸ h
  apply clopen_from_letters seq (fun X => P (E X)) (now _ isClopen_univ (available_all seq 0))
  · intro X hx h
    have e : E Xᶜ = 1 - E X := compl_event J onto (decoded_meas seq (by decide) axis hx.isOpen.measurableSet)
    rw [e]
    exact minus _ h
  · intro A B ha hb a b
    have e := J.joint (decoded_meas seq (by decide) axis ha.isOpen.measurableSet)
      (decoded_meas seq (by decide) axis hb.isOpen.measurableSet)
    exact (congrArg P e).mp (mul _ _ a b)
  intro t i
  have h := mul _ _ (shift t) (now _ (initial_clopen seq i) (available_first seq i 0))
  have l := letter_shift J seq axis onto t i
  dsimp only at l
  rw [l] at h
  have q := mul _ _ h (shift (-t))
  let z := t • (canonicalCtx F).project ((canonicalCtx F).tick axis)
  have rev : ∀ v : Physical C, Direct.shiftPhase J z (Direct.shiftPhase J (-z) v) = v := by
    intro v
    have e := Direct.reverse_shift J onto (-z) v
    rwa [show - -z = z from neg_neg z] at e
  rw [show (-t) • (canonicalCtx F).project ((canonicalCtx F).tick axis) = -z from neg_zsmul ((canonicalCtx F).project ((canonicalCtx F).tick axis)) t] at q
  have e : ((E {w | w.val t = i}).comp (Direct.shiftPhase J z)).comp
      (Direct.shiftPhase J (-z)) = E {w | w.val t = i} := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,rev]
  rw [e] at q
  exact q

end
end Foundations.Substitutions.YangMills.Spectral.Gate
#print axioms Foundations.Substitutions.YangMills.Spectral.Gate.generated

namespace Foundations.Substitutions.YangMills.Spectral.Gate
open Set MeasureTheory Model Model.PisotMassGap Evolution Evolution.HistorySupport
open Evolution.BoundaryClock Evolution.CausalSectors Evolution.LorentzChart
open PisotSpec PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical
noncomputable section

variable {F : Family 4} {seq : ℕ → F.ι} {base : Addr 4}
    {D : Finset (Addr 4)} {ℓ : Fin 4 → ℝ}
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp (canonicalCtx F).haar) (axis : Fin 4)
local notation "Ω" => vacuum C hp

/-- Read the incoming mask at arrival. Apply the transition only when
the receiver consumes that input. No copy of the readout at consumption. -/
def arrival (a : Gate seq base D ℓ) : Gate seq base D ℓ :=
  indicator a.port.enter a.right a.cr a.target a.availableRight

def consumption (a : Gate seq base D ℓ) : Gate seq base D ℓ :=
  {a with port := a.port.consume}

theorem arrival_apply (a : Gate seq base D ℓ) (v : Physical C) :
    a.arrival.actionAt J axis v = J.event (decoded seq (by decide) axis a.right) v :=
  indicator_apply J axis a.port.enter a.right a.cr a.target a.availableRight v

theorem endpoints (a : Gate seq base D ℓ) (off : Disjoint a.left a.right) (v : Physical C) :
    a.consumption.actionAt J axis (a.arrival.actionAt J axis v) = a.actionAt J axis v ∧
    a.arrival.actionAt J axis (a.consumption.actionAt J axis v) = 0 ∧
    a.consumption.actionAt J axis (a.consumption.actionAt J axis v) = 0 := by
  have hl := decoded_meas seq (by decide) axis a.cl.isOpen.measurableSet
  have hr := decoded_meas seq (by decide) axis a.cr.isOpen.measurableSet
  have dis : Disjoint (decoded seq (by decide) axis a.right)
      (decoded seq (by decide) axis a.left) := Disjoint.preimage _ off.symm
  rw [arrival_apply,arrival_apply]
  simp only [consumption,actionAt,ContinuousLinearMap.comp_apply]
  rw [event_product J hr hr, inter_self,event_off J hr hl dis,map_zero,map_zero]
  exact ⟨rfl,rfl,rfl⟩

theorem active_nonzero (a : Gate seq base D ℓ)
    (h : ¬ ∀ᵐ x ∂(canonicalCtx F).haar, x ∉ a.active axis) : a.actionAt J axis Ω ≠ 0 := by
  have nz : (canonicalCtx F).haar (a.active axis) ≠ 0 := by
    intro z
    apply h
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using z
  have pos := ENNReal.toReal_pos nz (measure_ne_top _ _)
  intro zero
  have e := a.vacuum_read J axis
  rw [zero,inner_zero_right] at e
  exact Complex.ofReal_ne_zero.mpr pos.ne' e.symm

/-- Aperiodicity forces a branch at a fixed incoming letter. Choose
a second root by the clock law so the input has strictly positive wait.
Both history masks see the same arriving edge. -/
theorem delayed_transition (u : ℕ → F.ι) (p : Addr 4) :
    ∃ (S : Finset (Addr 4)) (a : Gate u p S F.ell), ConvexCut S ∧
      a.port.prev = p ∧ Edge p a.port.site ∧
      a.arrival.port.atTime < a.consumption.port.atTime ∧
      Disjoint a.left a.right ∧ a.actionAt J axis Ω ≠ 0 := by
  obtain ⟨v,w,eq,ne⟩ := branching u
  let i := v.val 0
  let A := pairWindow u i (v.val 1)
  let B := pairWindow u i (w.val 1)
  have ha := pair_clopen u i (v.val 1)
  have hb := pair_clopen u i (w.val 1)
  obtain ⟨t,visit⟩ := joint_visit u axis ha.isOpen hb.isOpen
    ⟨v,rfl,rfl⟩ ⟨w,eq.symm,rfl⟩
  obtain ⟨S,cut,hp0,hx,wait⟩ := delayed_edge (canonicalCtx F).hv_pos p i
  let port := firstPort p F.ell cut hp0 i hx
  have sub (j : Fin 4) : pairWindow u i j ⊆ slice u p port :=
    fun y h => (first_iff u p cut hp0 i hx y).mpr h.1
  let a : Gate u p S F.ell := ⟨port,A,B,ha,hb,sub _,sub _,pair_available u i _,
    pair_available u i _,t • (canonicalCtx F).tick axis⟩
  refine ⟨S,a,cut,rfl,⟨i,rfl⟩,wait,Set.disjoint_left.mpr ?_,a.active_nonzero J axis ?_⟩
  · intro y hy hz
    exact ne (hy.2.symm.trans hz.2)
  intro empty
  apply visit
  filter_upwards [empty] with x no h k
  apply no
  refine ⟨h,?_⟩
  change x + (canonicalCtx F).project (t • (canonicalCtx F).tick axis) ∈ decoded u (by decide) axis B
  rw [map_zsmul]
  exact k

end
end Foundations.Substitutions.YangMills.Spectral.Gate
#print axioms Foundations.Substitutions.YangMills.Spectral.Gate.delayed_transition
