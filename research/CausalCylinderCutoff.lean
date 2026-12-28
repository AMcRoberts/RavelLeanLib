import research.CausalCylinderWordReturn

/-! Simultaneous coincidence waits at translated Wilson cuts. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace NNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {K : Record (allWords D A) W S row base rows}
  {s : Set ℝ}

open UV.Recut UV.Recut.SpectralBalance Waiting

open PisotSpec.AdelicSadic
open Foundations.Substitutions.YangMills.Spectral.JointVacuum
variable {d : ℕ} [NeZero d] {E : Family d} (seq : ℕ → E.ι) (hd : 2 ≤ d) (axis : Fin d)
local notation "C" => canonicalCtx E

variable (K : Record (allWords D A) W S row base rows) {i : ℕ} (B : Action D A K)

/-- All starts and all horizons are read on the original row.
The first index is the offset of a birth relative to the cut. -/
def exitsAt (ν : History.Law) (i b : ℕ) (a r : ℕ) : Bool :=
  decide (caught ν i (b+a) (b+a+r))

theorem exit_entry_exact (ν : History.Law) (i b a r : ℕ) :
    ∃ u : (ATG.geometry ν i (b+a)).X [], u.val = b+a ∧
      (ATG.geometry ν i (b+a)).capacity r u u =
        if exitsAt ν i b a r then 1 else 0 := by
  have fresh : b+a ∈ free ν i (b+a) := by
    refine free_iff.mpr ⟨le_rfl,?_⟩
    rintro ⟨t,lt,le,_⟩
    exact lt.not_ge le
  refine ⟨⟨b+a,fresh⟩,rfl,?_⟩
  rw [ATG.capacity_formula,Matrix.diagonal_apply_eq]
  simp only [exitsAt,decide_eq_true_eq]

theorem no_exit_block (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {j k : ℕ} (miss : ¬ caught K.law i j k) {b : ℕ} (jb : j ≤ b)
    (a r : ℕ) (le : b+a+r ≤ k) : exitsAt K.law i b a r = false := by
  rw [exitsAt,decide_eq_false_iff_not]
  intro h
  obtain ⟨c,_,front,_⟩ := frontier_exact i k K hs fit
  have cj := ((front j).mp (free_iff.mpr ⟨by omega,miss⟩)).2
  exact (free_iff.mp ((front (b+a)).mpr ⟨by omega,by omega⟩)).2 (ReCut.carry le h)

theorem joint_stall (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (bad : ¬ BddAbove (Set.range (ATG.price K.law i))) (y : (C).GroupSpace)
    {U : Set (C).GroupSpace} (op : IsOpen U) (inh : U.Nonempty) (N : ℕ) :
    ∃ᶠ b in atTop, y ∈ returnsAt axis U b ∧
      ∀ a ≤ N, ∀ r ≤ N, exitsAt K.law i b a r = false := by
  obtain ⟨L,visits⟩ := return_span axis op inh
  let f (j : ℕ) := j + (L + N + N)
  have paid : Summable (fun j => tick (i+j) * ((f j - j : ℕ) : ℝ)) := by
    simp only [f,Nat.add_sub_cancel_left]
    exact (ticks_sum i).mul_right _
  have late := late_survival K i hs fit f paid bad
  rw [frequently_atTop] at late ⊢
  intro m
  obtain ⟨j,mj,miss⟩ := late m
  obtain ⟨b,jb,bl,hit⟩ := visits y j
  refine ⟨b,mj.trans jb,hit,fun a ha r hr =>
    no_exit_block K hs fit miss jb a r ?_⟩
  unfold f
  omega

/-- A single sequence of actual cuts in one phase neighborhood
realizes all finite windows together, including every fresh birth. -/
theorem stalled_profile (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (bad : ¬ BddAbove (Set.range (ATG.price K.law i))) (y : (C).GroupSpace)
    {U : Set (C).GroupSpace} (op : IsOpen U) (inh : U.Nonempty) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ (∀ n, y ∈ returnsAt axis U (b n)) ∧
      Tendsto (fun n => exitsAt K.law i (b n)) atTop (𝓝 (fun _ _ => false)) := by
  choose b large hit silent using fun n =>
    (frequently_atTop.mp (joint_stall axis K hs fit bad y op inh n)) n
  refine ⟨b,tendsto_atTop_mono large tendsto_id,hit,tendsto_pi_nhds.mpr fun a =>
    tendsto_pi_nhds.mpr fun r => ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop r] with n an rn
  exact (silent n a an r rn).symm


include seq hd in
/-- Retain both coordinates in the limit. The same cuts realize the
all-zero forward profile and converge back to the original phase. -/
theorem joint_return (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (bad : ¬ BddAbove (Set.range (ATG.price K.law i))) :
    ∀ᵐ y ∂(C).haar, ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧
      Tendsto (fun n => (C).orbit axis (b n:ℤ) y) atTop (𝓝 y) ∧
      Tendsto (fun n => exitsAt K.law i (b n)) atTop (𝓝 (fun _ _ => false)) := by
  filter_upwards [core_live seq hd axis,(C).decode_ae seq hd axis rfl] with y inside code
  let w := (C).decode seq hd axis rfl y
  choose b large hit silent using fun n =>
    (frequently_atTop.mp (joint_stall axis K hs fit bad y (core_open seq hd axis w n)
      ⟨y,inside n⟩ n)) n
  choose v lift using fun n => (C).coding_onto seq hd axis ((C).orbit axis (b n:ℤ) y)
  have past (n : ℕ) : v n ∈ record seq w n :=
    Classical.byContradiction fun no => hit n ⟨v n,no,lift n⟩
  obtain ⟨z,q,strict,lim⟩ := CompactSpace.tendsto_subseq v
  have same : ∀ k, z ∈ record seq w k := by
    intro k a ak
    apply tendsto_nhds_unique_of_eventuallyEq (((coord seq _).tendsto _).comp lim)
      tendsto_const_nhds
    filter_upwards [strict.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
    exact past (q n) a (ak.trans_le hn)
  have idz : (C).codingMap seq hd axis z = y := (phase_eq seq hd axis w z same).trans code.1
  refine ⟨b ∘ q,(tendsto_atTop_mono large tendsto_id).comp strict.tendsto_atTop,?_,?_⟩
  · have h := (((C).coding_cont seq hd axis).tendsto z).comp lim
    rw [idz] at h
    exact h.congr fun n => lift (q n)
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun r => ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [strict.tendsto_atTop.eventually (eventually_ge_atTop a),
    strict.tendsto_atTop.eventually (eventually_ge_atTop r)] with n an rn
  exact (silent (q n) a an r rn).symm

/-- One finite certificate may pay a different birth at each visit.
Earlier unpaid births are inherited on that very cut. -/
theorem common_depth (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (y : (C).GroupSpace) {U : Set (C).GroupSpace} (op : IsOpen U) (inh : U.Nonempty)
    (N : ℕ) (cert : ∀ᶠ b in atTop, y ∈ returnsAt axis U b →
      ∃ a r : ℕ, a+r ≤ N ∧ exitsAt K.law i b a r = true) :
    ∃ D : ℕ, ∀ j, ((ATG.geometry K.law i j).capacity (D+1)).det ≠ 0 := by
  obtain ⟨L,span⟩ := return_span axis op inh
  obtain ⟨m,early⟩ := eventually_atTop.mp cert
  let D := m+L+N
  refine ⟨D,fun j sing => ?_⟩
  obtain ⟨u,mem⟩ := ((ATG.geometry K.law i j).det_capacity_eq_zero_iff _).mp sing
  obtain ⟨uj,miss⟩ := (ATG.surviving K.law i j _ u).mp mem
  obtain ⟨b,jb,bl,hit⟩ := span y (j+m)
  obtain ⟨a,r,bound,yes⟩ := early b (by omega) hit
  have no := no_exit_block K hs fit miss (b := b) (by omega) a r (by unfold D; omega)
  exact Bool.false_ne_true (no.symm.trans yes)

theorem local_calibration (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (y : (C).GroupSpace) {U : Set (C).GroupSpace} (op : IsOpen U) (inh : U.Nonempty)
    (N : ℕ) (cert : ∀ᶠ b in atTop, y ∈ returnsAt axis U b →
      ∃ a r : ℕ, a+r ≤ N ∧ exitsAt K.law i b a r = true) :
    ∃! c, S.Calibrated c := by
  obtain ⟨D,good⟩ := common_depth axis K hs fit y op inh N cert
  have fund : Funded K.law := by
    refine ⟨i,fit,radius i*((D:ℝ)+1),?_⟩
    rintro _ ⟨k,rfl⟩
    exact ATG.regular_depth K.law i good k
  obtain ⟨_,small,_,finite⟩ := original_bound K fund
  obtain ⟨b,h,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral small finite
  have eq := record_calibration K hg hs (lo.trans_le hi) ((diagonal_law K hg hs b).mpr h)
  exact ⟨_,(eq _).mpr rfl,fun c hc => (eq c).mp hc⟩


include seq hd in
theorem signed_return_stall (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (bad : ¬ BddAbove (Set.range (ATG.price K.law i))) :
    ∀ᵐ y ∂(C).haar, ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧
      Tendsto (fun n => (C).orbit axis (b n:ℤ) y) atTop (𝓝 y) ∧
      ∀ a h : ℕ, ∀ᶠ n in atTop, ∀ x z : Γ,
        ¬ crosses B x z i (b n+a) (b n+a+h) := by
  filter_upwards [joint_return seq hd axis K hs fit bad] with y silent
  obtain ⟨b,large,back,all⟩ := silent
  refine ⟨b,large,back,fun a h => ?_⟩
  have lim := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp all a) (h+1)
  filter_upwards [lim.eventually (isOpen_discrete {false} |>.mem_nhds
    (Set.mem_singleton false))] with n no x z
  change exitsAt K.law i (b n) a (h+1) = false at no
  rw [exitsAt,decide_eq_false_iff_not,observed_crossing B hs x z] at no
  exact fun yes => no ⟨b n+a+h,by rw [← Nat.add_assoc]; exact Nat.lt_succ_self _,
    Nat.le_add_right _ _,yes⟩

include seq hd in
theorem calibrate_from_recurrence (hg : g.IsSimple) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius)
    (recur : ∃ᶠ y in ae (C).haar, ∀ b : ℕ → ℕ, Tendsto b atTop atTop →
      Tendsto (fun n => (C).orbit axis (b n:ℤ) y) atTop (𝓝 y) →
      ∃ a h : ℕ, ∃ᶠ n in atTop, ∃ x z : Γ, crosses B x z i (b n+a) (b n+a+h)) :
    ∃! β : ℝ, 0 < β ∧ Tendsto (diagonal K.law) atTop (𝓝 β) ∧
      ∀ c, S.Calibrated c ↔ c = Real.sqrt (target g / β) := by
  have pay : BddAbove (Set.range (ATG.price K.law i)) := by
    by_contra bad
    obtain ⟨y,live,stall⟩ := (recur.and_eventually
      (signed_return_stall seq hd axis K B hs fit bad)).exists
    obtain ⟨b,large,back,no⟩ := stall
    obtain ⟨a,h,yes⟩ := live b large back
    obtain ⟨_,⟨x,z,hit⟩,block⟩ := (yes.and_eventually (no a h)).exists
    exact block x z hit
  obtain ⟨_,fin⟩ := (ATG.grid_iff K hs fit).mp pay
  obtain ⟨b,law,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit fin
  have diag := (diagonal_law K hg hs b).mpr law
  exact ⟨b,⟨lo.trans_le hi,diag,record_calibration K hg hs (lo.trans_le hi) diag⟩,
    fun _ other => tendsto_nhds_unique other.2.1 diag⟩

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.exit_entry_exact
#print axioms NativePisotInterface.Singular.Past.Wilson.no_exit_block
#print axioms NativePisotInterface.Singular.Past.Wilson.joint_stall
#print axioms NativePisotInterface.Singular.Past.Wilson.stalled_profile
#print axioms NativePisotInterface.Singular.Past.Wilson.joint_return
#print axioms NativePisotInterface.Singular.Past.Wilson.common_depth
#print axioms NativePisotInterface.Singular.Past.Wilson.local_calibration
#print axioms NativePisotInterface.Singular.Past.Wilson.signed_return_stall
#print axioms NativePisotInterface.Singular.Past.Wilson.calibrate_from_recurrence
