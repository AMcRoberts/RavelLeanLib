import Foundations.Substitutions.WilsonTick.FieldContinuumCompleteCut
import Foundations.Substitutions.WilsonTick.FieldContinuumSharedWindows

/-! Reciprocal matching of a native Wilson packet on the surviving law. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion Topology symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- One finite cover is used for the whole packet. The samples may
come from the same history and the underlying measure may retain
arbitrary earlier survivor weights. -/
theorem joint_return_recurrence_from_first_moments
    (E : Type*) [NormedAddCommGroup E] [ProperSpace E]
    (B η ε : ℝ) (B0 : 0 ≤ B) (η0 : 0 < η) (ε0 : 0 < ε) :
    ∃ (M : ℕ) (L : ℝ), 0 < M ∧ 0 < L ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
        [MeasurableSpace E] [BorelSpace E] (read : Fin M → X → E),
        η ≤ μ.real Set.univ → (∀ j, Measurable (read j)) →
        (∀ j, Integrable (fun x => ‖read j x‖) μ) →
        (∀ j, (∫ x,‖read j x‖ ∂μ) ≤ B) →
        ∃ i j : Fin M, i < j ∧
          η/(2*(M:ℝ)^2) ≤ μ.real {x | ‖read i x‖ ≤ L ∧ ‖read j x‖ ≤ L ∧
            dist (read i x) (read j x) < ε} := by
  classical
  let L := 4*(B+1)/η
  have L0 : 0 < L := by unfold L; positivity
  obtain ⟨C,_,finite,cover⟩ := (isCompact_closedBall (0 : E) L).finite_cover_balls
    (show 0 < ε/2 by positivity)
  let centers := finite.toFinset
  let K := centers.card
  let M := 2*K+1
  have M0 : 0 < M := by simp [M]
  refine ⟨M,L,M0,L0,?_⟩
  intro X _ μ _ _ _ read mass meas integ mean
  let score (x : X) := ∑ j,‖read j x‖
  let bound := 2*(M:ℝ)*(B+1)/η
  let good := {x | score x ≤ bound}
  have si : Integrable score μ := integrable_finsetSum _ (fun j _ => integ j)
  have s0 (x : X) : 0 ≤ score x := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have sm : (∫ x,score x ∂μ) ≤ M*B := by
    unfold score
    rw [integral_finsetSum _ (fun j _ => integ j)]
    exact (Finset.sum_le_sum (fun j _ => mean j)).trans_eq (by simp)
  have bound0 : 0 < bound := by unfold bound; positivity
  have gm : MeasurableSet good :=
    measurableSet_le (Finset.measurable_sum _ (fun j _ => (meas j).norm)) measurable_const
  have bad : μ.real goodᶜ ≤ η/2 := by
    have mark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Eventually.of_forall s0) si bound
    have sub : goodᶜ ⊆ {x | bound ≤ score x} := by
      intro x h
      change ¬ score x ≤ bound at h
      exact (lt_of_not_ge h).le
    have b := (mul_le_mul_of_nonneg_left (measureReal_mono sub) bound0.le).trans (mark.trans sm)
    apply le_of_mul_le_mul_left _ bound0
    have eq : bound*(η/2) = M*(B+1) := by unfold bound; field_simp [η0.ne']
    rw [eq]
    exact b.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have retained : η/2 ≤ μ.real good := by
    rw [measureReal_compl gm] at bad
    linarith only [bad,mass]
  let Event (i j : Fin M) :=
    {x | ‖read i x‖ ≤ L ∧ ‖read j x‖ ≤ L ∧ dist (read i x) (read j x) < ε}
  have pigeon (x : X) (hx : x ∈ good) : ∃ i j : Fin M, i < j ∧ x ∈ Event i j := by
    let S : Finset (Fin M) := Finset.univ.filter (fun j => ‖read j x‖ ≤ L)
    let D : Finset (Fin M) := Finset.univ.filter (fun j => ¬ ‖read j x‖ ≤ L)
    have counts : S.card+D.card = M := by
      simpa only [S,D,Finset.card_univ,Fintype.card_fin] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
          (p := fun j => ‖read j x‖ ≤ L))
    have charge : (D.card:ℝ)*L ≤ score x := by
      calc
        _ = ∑ _ ∈ D,L := by simp
        _ ≤ ∑ i ∈ D,‖read i x‖ :=
          Finset.sum_le_sum fun i hi => (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
          (fun i _ _ => norm_nonneg _)
    have many : K < S.card := by
      by_contra! few
      have count : (M:ℝ) < 2*(D.card:ℝ) := by
        exact_mod_cast (show M < 2*D.card by dsimp [M] at counts ⊢; omega)
      have limit : score x ≤ bound := hx
      have eq : (M:ℝ)*L = 2*bound := by unfold L bound; ring
      nlinarith only [charge,limit,eq,mul_lt_mul_of_pos_right count L0]
    have center (j : S) : ∃ c : centers, dist (read j x) c < ε/2 := by
      have jb : read j x ∈ Metric.closedBall (0:E) L := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using (Finset.mem_filter.mp j.2).2
      obtain ⟨c,hc,near⟩ := Set.mem_iUnion₂.mp (cover jb)
      exact ⟨⟨c,by simpa [centers] using hc⟩,near⟩
    choose tag near using center
    have notinj : ¬ Function.Injective tag := by
      intro inj
      have le := Fintype.card_le_of_injective tag inj
      rw [Fintype.card_coe,Fintype.card_coe] at le
      exact (not_le_of_gt many) le
    obtain ⟨i,j,same,ne⟩ := Function.not_injective_iff.mp notinj
    have lt : dist (read i x) (read j x) < ε := by
      have tri := dist_triangle (read i x) (tag i : E) (read j x)
      have a := near i
      have b := near j
      rw [← same,dist_comm] at b
      linarith only [tri,a,b]
    have neq : (i : Fin M) ≠ (j : Fin M) := fun e => ne (Subtype.ext e)
    have bi : ‖read i x‖ ≤ L := (Finset.mem_filter.mp i.2).2
    have bj : ‖read j x‖ ≤ L := (Finset.mem_filter.mp j.2).2
    rcases lt_or_gt_of_ne neq with h|h
    · exact ⟨i,j,h,bi,bj,lt⟩
    · exact ⟨j,i,h,bj,bi,by simpa only [dist_comm (read j x)] using lt⟩
  let G (p : Fin M × Fin M) := if p.1 < p.2 then Event p.1 p.2 else ∅
  have sub : good ⊆ ⋃ p,G p := by
    intro x hx
    obtain ⟨i,j,lt,h⟩ := pigeon x hx
    exact Set.mem_iUnion.mpr ⟨(i,j),by simpa only [G,if_pos lt] using h⟩
  have total := (retained.trans (measureReal_mono sub)).trans (measureReal_iUnion_fintype_le (μ := μ) G)
  let t : ℝ := η/(2*(M:ℝ)^2)
  have Mpos : (0:ℝ) < M := by exact_mod_cast M0
  have t0 : 0 < t := by unfold t; positivity
  by_contra! no
  have small (p : Fin M × Fin M) : μ.real (G p) < t := by
    by_cases lt : p.1 < p.2
    · simpa only [G,if_pos lt,t] using no p.1 p.2 lt
    · simp only [G,if_neg lt,measureReal_empty]
      exact t0
  let _ : Nonempty (Fin M) := ⟨⟨0,M0⟩⟩
  have cmp := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin M × Fin M)))
    Finset.univ_nonempty (fun p _ => small p)
  have sum : (∑ _ : Fin M × Fin M,t) = η/2 := by
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,t]
    field_simp [Mpos.ne']
  rw [sum] at cmp
  linarith only [total,cmp]

/-- Original physical energy of a single interaction. Its weight
keeps the spatial half-actions and the temporal full action. -/
def nativePacketEnergy (β : ℝ) (z : PairedHistory N a n) (i : PinnedInteraction N a n) : ℝ :=
  pinnedInteractionWeight β i*pinnedPairPlaquettePrice z.1 z.2 i

private theorem native_packet_energy_nonneg {β : ℝ} (β0 : 0 ≤ β)
    (z : PairedHistory N a n) (i : PinnedInteraction N a n) : 0 ≤ nativePacketEnergy β z i := by
  apply mul_nonneg (pinned_interaction_weight_nonneg β0 i)
  rcases i with _|⟨j,e|f|f⟩
  · exact le_rfl
  all_goals exact add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1

private theorem native_packet_energy_bm (β : ℝ) (i : PinnedInteraction N a n) :
    BM (fun z : PairedHistory N a n => nativePacketEnergy β z i) :=
  (BM.const (pinnedInteractionWeight β i)).mul (pinned_pair_plaquette_price_bm i)

/-- A native local packet records endpoint coordinates together with
both likelihood channels of every interaction on the cut. -/
def nativeJointPacket {L J : Type*} (β : ℝ)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (ends : L → PinnedLink N a n) (faces : J → PinnedInteraction N a n)
    (z : PairedHistory N a n) : (L → ℍ[ℝ] × ℍ[ℝ]) × (J → ℝ × ℝ) :=
  (fun k => (Orient.lift (pinnedHistoryLink z.1 z.2 (ends k)).1,
    Orient.lift (pinnedHistoryLink z.1 z.2 (ends k)).2),
    fun j => (nativePacketEnergy β z (faces j),
      nativePacketEnergy β (exchangeHeldFramedLinks H U R z) (faces j)))

private theorem native_joint_packet_measurable {L J : Type*} [Fintype L] [Fintype J]
    {β : ℝ} (β0 : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (ends : L → PinnedLink N a n) (faces : J → PinnedInteraction N a n) :
    Measurable (nativeJointPacket β H R U ends faces) := by
  classical
  have coord (k : L) : Measurable (fun z : PairedHistory N a n => pinnedHistoryLink z.1 z.2 (ends k)) :=
    (measurable_pi_apply (⟨ends k, Finset.mem_union_left _
      (Finset.mem_singleton_self _)⟩ : {x // x ∈ nativeCutReadSupport {ends k}})).comp
      (measurable_native_cut_read {ends k})
  have lifted : Measurable (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
    (continuous_subtype_val.comp Orient.lift_cont).measurable
  have change := (exchange_held_framed_links_preserving β0 H U Um R).measurable
  exact (measurable_pi_lambda _ fun k =>
      (lifted.comp (coord k).fst).prodMk (lifted.comp (coord k).snd)).prodMk
    (measurable_pi_lambda _ fun j =>
      (native_packet_energy_bm β (faces j)).1.prodMk
        ((native_packet_energy_bm β (faces j)).1.comp change))

/-- On each native factor, the action is crossed energy minus direct
energy in the same histories. All charges, including spatial halves,
are computed before summing the packet. -/
theorem held_framed_action_eq_joint_packet {L J : Type*} [Fintype J]
    (β : ℝ) (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (dis : Disjoint R H) (safe : ∀ e : Tile a n, (0,e) ∉ R)
    (vac : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (ends : L → PinnedLink N a n) (faces : J ≃ ↥(pinnedCutInteractions R))
    (z : PairedHistory N a n) :
    heldFramedMaskAction β H U R z =
      ∑ j, (((nativeJointPacket β H R U ends (fun j => (faces j).1) z).2 j).2 -
        ((nativeJointPacket β H R U ends (fun j => (faces j).1) z).2 j).1) := by
  classical
  let u := U ((joinStationaryShell H).symm z).1
  let w := repaintPairedHistory u⁻¹ z
  let T := exchangeHeldFramedLinks H U R
  have shape : repaintPairedHistory u⁻¹ (T z) = (w.1,exchangePinnedHistory R w.2) :=
    exchange_held_framed_links_in_frame H U R dis z
  have free : Disjoint R (pinnedDisagreement N w.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j,e⟩ hr hd
    have parent : j = 0 := (Finset.mem_filter.mp hd).2.1
    exact safe e (parent ▸ hr)
  change (∑ i ∈ pinnedCutInteractions R,pinnedInteractionLogCharge β w.1 w.2 R i) =
    ∑ j,(nativePacketEnergy β (T z) (faces j).1-nativePacketEnergy β z (faces j).1)
  rw [← Finset.sum_coe_sort (s := pinnedCutInteractions R)]
  rw [← faces.sum_comp (fun i => pinnedInteractionLogCharge β w.1 w.2 R (i : PinnedInteraction N a n))]
  apply Finset.sum_congr rfl
  intro j _
  let i := (faces j).1
  have live : i ≠ .inl () := fun eq => pinned_vacuum_off_contour R (Or.inr vac) (eq ▸ (faces j).2)
  have direct := pinned_direct_log_factor_eq_energy β w.1 w.2 i live
  have crossed := pinned_direct_log_factor_eq_energy β w.1 (exchangePinnedHistory R w.2) i live
  have move := pinned_pair_factor_after_exchange β w.1 w.2 R free i (fun _ => false)
  rw [move] at crossed
  have price₁ := pinned_pair_plaquette_price_repaint u⁻¹ z i
  have price₂ := pinned_pair_plaquette_price_repaint u⁻¹ (T z) i
  rw [shape] at price₂
  change pinnedInteractionLogCharge β w.1 w.2 R i =
    nativePacketEnergy β (T z) i-nativePacketEnergy β z i
  unfold pinnedInteractionLogCharge nativePacketEnergy
  rw [direct,crossed]
  change pinnedPairPlaquettePrice w.1 w.2 i = pinnedPairPlaquettePrice z.1 z.2 i at price₁
  rw [price₁]
  change pinnedPairPlaquettePrice w.1 (exchangePinnedHistory R w.2) i =
    pinnedPairPlaquettePrice (T z).1 (T z).2 i at price₂
  rw [price₂]
  ring

/-- Exchanging the entire local cut flips the two channels of its
actual packet. This equality is on the complete physical history. -/
theorem native_joint_packet_energy_channels_swap {L J : Type*}
    (β : ℝ) (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (dis : Disjoint R H) (ends : L → PinnedLink N a n) (faces : J → PinnedInteraction N a n)
    (z : PairedHistory N a n) (j : J) :
    (nativeJointPacket β H R U ends faces (exchangeHeldFramedLinks H U R z)).2 j =
      ((nativeJointPacket β H R U ends faces z).2 j).swap := by
  unfold nativeJointPacket
  dsimp only
  rw [exchange_held_framed_links_involutive H U R dis z]
  rfl

private theorem packet_energy_le_total {J : Type*} [Fintype J] {L : Type*} [Fintype L]
    {β : ℝ} (β0 : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (ends : L → PinnedLink N a n) (faces : J → PinnedInteraction N a n) (z : PairedHistory N a n) :
    ‖nativeJointPacket β H R U ends faces z‖ ≤
      1+(∑ j,nativePacketEnergy β z (faces j))+
        ∑ j,nativePacketEnergy β (exchangeHeldFramedLinks H U R z) (faces j) := by
  classical
  let T := exchangeHeldFramedLinks H U R
  let p := fun j => nativePacketEnergy β z (faces j)
  let q := fun j => nativePacketEnergy β (T z) (faces j)
  let K := 1+(∑ j,p j)+∑ j,q j
  have p0 (j : J) : 0 ≤ p j := native_packet_energy_nonneg β0 z (faces j)
  have q0 (j : J) : 0 ≤ q j := native_packet_energy_nonneg β0 (T z) (faces j)
  have K1 : 1 ≤ K := by
    have p0' : 0 ≤ ∑ j,p j := Finset.sum_nonneg fun j _ => p0 j
    have q0' : 0 ≤ ∑ j,q j := Finset.sum_nonneg fun j _ => q0 j
    dsimp [K]
    linarith
  have endl :
      ‖fun k => ((Orient.lift (pinnedHistoryLink z.1 z.2 (ends k)).1 : ℍ[ℝ]),
        (Orient.lift (pinnedHistoryLink z.1 z.2 (ends k)).2 : ℍ[ℝ]))‖ ≤ K := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans K1)).mpr
    intro k
    rw [Prod.norm_def,Orient.lift_norm,Orient.lift_norm,max_self]
    exact K1
  have en :
    ‖fun j => (p j,q j)‖ ≤ K := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans K1)).mpr
    intro j
    have pJ := Finset.single_le_sum (f := p) (fun i _ => p0 i) (Finset.mem_univ j)
    have qJ := Finset.single_le_sum (f := q) (fun i _ => q0 i) (Finset.mem_univ j)
    have pS : 0 ≤ ∑ i,p i := Finset.sum_nonneg fun i _ => p0 i
    have qS : 0 ≤ ∑ i,q i := Finset.sum_nonneg fun i _ => q0 i
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (p0 j),abs_of_nonneg (q0 j)]
    exact max_le (by dsimp [K]; linarith) (by dsimp [K]; linarith)
  exact max_le endl en

/-- A single bound on the complete cut action bounds the first
moment of its entire joint packet. Crossed energies are charged
by the native action identity, before any coordinate is dropped. -/
theorem native_joint_packet_complete_moment {L J : Type*} [Fintype L] [Fintype J]
    (hn : 2 ≤ n.val) {β : ℝ} (β1 : 1 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (dis : Disjoint R H)
    (safe : ∀ e : Tile a n, (0,e) ∉ R) (vac : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (ends : L → PinnedLink N a n) (faces : J ≃ ↥(pinnedCutInteractions R)) (C : ℝ)
    (mean : (∫ z,|heldFramedMaskAction β H U R z| ∂wilsonStationaryPairPathLaw β N) ≤ C) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let P := nativeJointPacket β H R U ends (fun j => (faces j).1)
    Integrable (fun z => ‖P z‖) μ ∧
      (∫ z,‖P z‖ ∂μ) ≤ 1+16*(Fintype.card J:ℝ)*wilsonVacuumLocalThermalConstant a+C := by
  classical
  intro μ P
  have β0 := zero_le_one.trans β1
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let T := exchangeHeldFramedLinks H U R
  let p (z : PairedHistory N a n) := ∑ j,nativePacketEnergy β z (faces j).1
  let q (z : PairedHistory N a n) := ∑ j,nativePacketEnergy β (T z) (faces j).1
  let A := heldFramedMaskAction β H U R
  let bill (z : PairedHistory N a n) := 1 + p z + q z
  have pm : Integrable p μ := integrable_finsetSum _ (fun j _ => (native_packet_energy_bm β (faces j).1).int)
  have qm : Integrable q μ := integrable_finsetSum _ (fun j _ =>
    (Replica.bm_comp (native_packet_energy_bm β (faces j).1)
      (exchange_held_framed_links_preserving β0 H U Um R).measurable).int)
  have bm : Integrable bill μ := ((integrable_const _).add pm).add qm
  have bm0 (z : PairedHistory N a n) : 0 ≤ bill z :=
    add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => native_packet_energy_nonneg β0 _ _))
      (Finset.sum_nonneg fun _ _ => native_packet_energy_nonneg β0 _ _)
  have cap (z : PairedHistory N a n) : ‖P z‖ ≤ bill z :=
    packet_energy_le_total β0 H R U ends (fun j => (faces j).1) z
  have elem := (native_joint_packet_measurable β0 H R U Um ends (fun j => (faces j).1)).norm
  have int : Integrable (fun z => ‖P z‖) μ := bm.mono' elem.aestronglyMeasurable
    (Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact cap z))
  refine ⟨int,?_⟩
  have orig (j : J) : (∫ z,nativePacketEnergy β z (faces j).1 ∂μ) ≤
      8*wilsonVacuumLocalThermalConstant a := by
    let i := (faces j).1
    have raw := buffered_cut_fast_thermal hn β1 R vac i (faces j).2
    have wle : pinnedInteractionWeight β i ≤ β := by
      rcases i with _ | ⟨k,e|f|f⟩ <;> simp [pinnedInteractionWeight,β0]
    have I0 : 0 ≤ ∫ z : PairedHistory N a n,pinnedPairPlaquettePrice z.1 z.2 i ∂μ := by
      apply integral_nonneg
      intro z
      rcases i with _ | ⟨k,e|f|f⟩
      · exact le_rfl
      all_goals exact add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1
    unfold nativePacketEnergy
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_right wle I0).trans raw
  have origTotal : (∫ z,p z ∂μ) ≤ (Fintype.card J:ℝ)*(8*wilsonVacuumLocalThermalConstant a) := by
    unfold p
    rw [integral_finsetSum _ (fun j _ => (native_packet_energy_bm β (faces j).1).int)]
    exact (Finset.sum_le_sum fun j _ => orig j).trans_eq (by simp)
  have eq (z : PairedHistory N a n) : A z = q z-p z := by
    change heldFramedMaskAction β H U R z = _
    rw [held_framed_action_eq_joint_packet β H R U dis safe vac ends faces z]
    simp only [nativeJointPacket]
    exact Finset.sum_sub_distrib (f := fun j => nativePacketEnergy β (T z) (faces j).1)
      (g := fun j => nativePacketEnergy β z (faces j).1)
  have am := (held_framed_mask_action_bm β0 H U Um R).int (μ := μ)
  have signed : (∫ z,q z ∂μ) ≤ (∫ z,p z ∂μ)+C := by
    have add : q = fun z => p z+A z := by funext z; linarith only [eq z]
    rw [add,integral_add pm am]
    exact add_le_add_right ((integral_mono am am.abs (fun _ => le_abs_self _)).trans mean) _
  have full := integral_mono int bm cap
  change _ ≤ ∫ z,(1+p z)+q z ∂μ at full
  rw [integral_add (f := fun z => 1+p z) (g := q) ((integrable_const _).add pm) qm,
    integral_add (f := fun _ => (1:ℝ)) (g := p) (integrable_const _) pm,
    integral_const,probReal_univ,one_smul] at full
  linarith only [full,origTotal,signed]

/-- A framed exchange fixes the physical reads outside its mask. -/
theorem framed_exchange_link_fixed_off_mask
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (dis : Disjoint R H) (safe : ∀ e : Tile a n, (0,e) ∉ R)
    (v : PinnedLink N a n) (off : v ∉ R) (z : PairedHistory N a n) :
    let w := exchangeHeldFramedLinks H U R z
    pinnedHistoryLink w.1 w.2 v = pinnedHistoryLink z.1 z.2 v := by
  intro w
  let u := U ((joinStationaryShell H).symm z).1
  let z' := repaintPairedHistory u⁻¹ z
  have shape : repaintPairedHistory u⁻¹ w = (z'.1,exchangePinnedHistory R z'.2) :=
    exchange_held_framed_links_in_frame H U R dis z
  have free : Disjoint R (pinnedDisagreement N z'.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j,e⟩ hr hd
    have parent : j = 0 := (Finset.mem_filter.mp hd).2.1
    exact safe e (parent ▸ hr)
  have eq := congrArg (fun q : PairedHistory N a n => pinnedHistoryLink q.1 q.2 v) shape
  have keep := pinnedHistoryLink_exchange z'.1 z'.2 R free v
  rw [if_neg off] at keep
  rw [keep,repaint_native_pair_link] at eq
  rw [show pinnedHistoryLink z'.1 z'.2 v = _ from repaint_native_pair_link u⁻¹ z v] at eq
  have fst := congrArg (fun P : WilsonPairedLink => P.1) eq
  have snd := congrArg (fun P : WilsonPairedLink => P.2) eq
  exact Prod.ext fst (mul_left_cancel (mul_right_cancel snd))

private theorem native_packet_energy_eq_of_support (β : ℝ)
    (i : PinnedInteraction N a n) (z w : PairedHistory N a n)
    (same : ∀ v ∈ pinnedInteractionSupport i,
      pinnedHistoryLink z.1 z.2 v = pinnedHistoryLink w.1 w.2 v) :
    nativePacketEnergy β z i = nativePacketEnergy β w i := by
  by_cases vac : i = .inl ()
  · subst i
    simp [nativePacketEnergy,pinnedInteractionWeight]
  · have h := pinnedPairFactor_congr_history 1 z.1 w.1 z.2 w.2 i (fun _ => false) same
    have eq := congrArg Real.log h
    rw [pinned_direct_log_factor_eq_energy 1 z.1 z.2 i vac,
      pinned_direct_log_factor_eq_energy 1 w.1 w.2 i vac] at eq
    have positive : 0 < pinnedInteractionWeight 1 i := by
      rcases i with u | ⟨j,e|f|f⟩
      · cases u
        exact (vac rfl).elim
      all_goals norm_num [pinnedInteractionWeight]
    have value : pinnedPairPlaquettePrice z.1 z.2 i = pinnedPairPlaquettePrice w.1 w.2 i :=
      mul_left_cancel₀ positive.ne' (neg_inj.mp eq)
    simp only [nativePacketEnergy,value]

/-- Moving one end leaves the other end's entire packet intact.
The separation is on the full native interaction supports. -/
theorem native_joint_packet_fixed_by_other_end {L J : Type*}
    (β : ℝ) (H E R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (eH : Disjoint E H) (rH : Disjoint R H) (safe : ∀ e : Tile a n, (0,e) ∉ E)
    (ends : L → PinnedLink N a n) (faces : J ≃ ↥(pinnedCutInteractions R))
    (ports : ∀ k, ends k ∉ E)
    (apart : ∀ x ∈ E, ∀ y ∈ R, x.1.val+1 < y.1.val ∨ y.1.val+1 < x.1.val)
    (z : PairedHistory N a n) :
    nativeJointPacket β H R U ends (fun j => (faces j).1) (exchangeHeldFramedLinks H U E z) =
      nativeJointPacket β H R U ends (fun j => (faces j).1) z := by
  classical
  let T := exchangeHeldFramedLinks H U E
  let S := exchangeHeldFramedLinks H U R
  have commute (z) : S (T z) = T (S z) := by
    unfold S T
    rw [exchange_held_framed_links_symmDiff H U R E rH eH z,
      exchange_held_framed_links_symmDiff H U E R eH rH z,symmDiff_comm]
  have each (i : ↥(pinnedCutInteractions R)) (v : PinnedLink N a n) (hv : v ∈ pinnedInteractionSupport i.1) :
      v ∉ E := by
    intro hE
    obtain ⟨_,⟨y,hy,hr⟩,_⟩ := Finset.mem_filter.mp i.2
    rcases apart v hE y hr with h|h
    · exact (not_le_of_gt h) (pinned_interaction_time_le_succ hy hv)
    · exact (not_le_of_gt h) (pinned_interaction_time_le_succ hv hy)
  have price (j : J) (z : PairedHistory N a n) : nativePacketEnergy β (T z) (faces j).1 =
      nativePacketEnergy β z (faces j).1 :=
    native_packet_energy_eq_of_support β (faces j).1 (T z) z (fun v hv =>
      framed_exchange_link_fixed_off_mask H E U eH safe v (each (faces j) v hv) z)
  simp only [nativeJointPacket]
  apply Prod.ext
  · funext j
    exact congrArg (fun p : WilsonPairedLink =>
      ((Orient.lift p.1 : ℍ[ℝ]),(Orient.lift p.2 : ℍ[ℝ])))
      (framed_exchange_link_fixed_off_mask H E U eH safe _ (ports j) z)
  · funext j
    change (nativePacketEnergy β (T z) (faces j).1, nativePacketEnergy β (S (T z)) (faces j).1) = _
    rw [commute,price j z,price j (S z)]

private theorem joint_packet_energy_difference_control {L J : Type*} [Fintype L] [Fintype J]
    (p q : (L → ℍ[ℝ] × ℍ[ℝ]) × (J → ℝ × ℝ)) {ε : ℝ}
    (near : dist p q ≤ ε) :
    |(∑ j, ((p.2 j).2-(p.2 j).1))-(∑ j, ((q.2 j).2-(q.2 j).1))| ≤ 2*(Fintype.card J:ℝ)*ε := by
  classical
  have close (j : J) : ‖p.2 j-q.2 j‖ ≤ ε := by
    have s : ‖(p-q).2‖ ≤ ‖p-q‖ := norm_snd_le _
    have k : ‖(p-q).2 j‖ ≤ ‖(p-q).2‖ := norm_le_pi_norm _ j
    exact k.trans (s.trans (by simpa only [dist_eq_norm] using near))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => ε+ε)
    (fun j _ => ?_)).trans_eq ?_)
  · have l : |(p.2 j).1-(q.2 j).1| ≤ ε := (norm_fst_le (p.2 j-q.2 j)).trans (close j)
    have r : |(p.2 j).2-(q.2 j).2| ≤ ε := (norm_snd_le (p.2 j-q.2 j)).trans (close j)
    rw [show (p.2 j).2-(p.2 j).1-((q.2 j).2-(q.2 j).1) =
      ((p.2 j).2-(q.2 j).2)-((p.2 j).1-(q.2 j).1) by ring]
    exact (abs_sub _ _).trans (add_le_add r l)
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring

private theorem joint_packet_absolute_action_cap {L J : Type*} [Fintype L] [Fintype J]
    (p : (L → ℍ[ℝ] × ℍ[ℝ]) × (J → ℝ × ℝ)) {C : ℝ} (cap : ‖p‖ ≤ C) :
    |∑ j, ((p.2 j).2-(p.2 j).1)| ≤ 2*(Fintype.card J:ℝ)*C := by
  have d : dist p 0 ≤ C := by rwa [dist_zero_right]
  simpa using joint_packet_energy_difference_control p 0 d

/-- Read an ordered list of actual ports on either sheet. The
Boolean on each occurrence records its original direction. -/
def nativePacketReturn {L : Type*} (ports : L → WilsonPairedLink) (sheet : Bool) :
    List (L × Bool) → SUtwo.El
  | [] => 1
  | (l,backward) :: rest =>
      let u := if sheet then (ports l).2 else (ports l).1
      (if backward then u⁻¹ else u)*nativePacketReturn ports sheet rest

private theorem packet_return_chord_le {L : Type*} (p q : L → WilsonPairedLink)
    (sheet : Bool) (word : List (L × Bool)) {ε : ℝ}
    (point : ∀ l, returnChord (p l).1 (q l).1 ≤ ε ∧ returnChord (p l).2 (q l).2 ≤ ε) :
    returnChord (nativePacketReturn p sheet word) (nativePacketReturn q sheet word) ≤ word.length*ε := by
  induction word with
  | nil => simp [nativePacketReturn,returnChord]
  | cons l word ih =>
    rcases l with ⟨l,back⟩
    let x := if sheet then (p l).2 else (p l).1
    let y := if sheet then (q l).2 else (q l).1
    let u := if back then x⁻¹ else x
    let v := if back then y⁻¹ else y
    have gap : returnChord x y ≤ ε := by
      cases sheet
      · exact (point l).1
      · exact (point l).2
    have close : returnChord u v ≤ ε := by
      cases back
      · exact gap
      · change returnChord x⁻¹ y⁻¹ ≤ ε
        rwa [returnChord_inv]
    let p' := nativePacketReturn p sheet word
    let q' := nativePacketReturn q sheet word
    change returnChord (u*p') (v*q') ≤ ((word.length+1:ℕ):ℝ)*ε
    calc
      _ ≤ returnChord (u*p') (v*p')+returnChord (v*p') (v*q') := returnChord_triangle _ _ _
      _ = returnChord u v+returnChord p' q' := by rw [returnChord_right,returnChord_left]
      _ ≤ ε+(word.length:ℝ)*ε := add_le_add close ih
      _ = _ := by push_cast; ring

/-- A single joint recurrence compares every ordered endpoint
read from the packet. The bound counts its actual signed
occurrences, so repeated links retain their multiplicities. -/
theorem native_joint_packet_controls_ordered_end_reads {L J : Type*} [Fintype L] [Fintype J]
    (β : ℝ) (H R S : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (endsR endsS : L → PinnedLink N a n) (facesR facesS : J → PinnedInteraction N a n)
    (z w : PairedHistory N a n) {ε : ℝ}
    (near : dist (nativeJointPacket β H R U endsR facesR z)
      (nativeJointPacket β H S U endsS facesS w) ≤ ε)
    (sheet : Bool) (word : List (L × Bool)) :
    returnChord (nativePacketReturn (fun l => pinnedHistoryLink z.1 z.2 (endsR l)) sheet word)
      (nativePacketReturn (fun l => pinnedHistoryLink w.1 w.2 (endsS l)) sheet word) ≤ word.length*ε := by
  let p := nativeJointPacket β H R U endsR facesR z
  let q := nativeJointPacket β H S U endsS facesS w
  apply packet_return_chord_le _ _ _ _
  intro l
  have h : ‖(p-q).1 l‖ ≤ ε :=
    (norm_le_pi_norm _ l).trans ((norm_fst_le (p-q)).trans (by simpa only [dist_eq_norm] using near))
  exact ⟨(norm_fst_le ((p-q).1 l)).trans h,(norm_snd_le ((p-q).1 l)).trans h⟩

private theorem native_cut_tilt_lower_on_event
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : X → X) (A : X → ℝ)
    (tilt : μ.map T = μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-A z))))
    (Tm : Measurable T) (G : Set X) (Gm : MeasurableSet G) {C : ℝ}
    (cap : ∀ z ∈ G, A z ≤ C) :
    ENNReal.ofReal (Real.exp (-C))*μ G ≤ μ (T ⁻¹' G) := by
  rw [← Measure.map_apply Tm Gm,tilt,withDensity_apply _ Gm,← setLIntegral_const G]
  exact lintegral_mono_ae ((ae_restrict_iff' Gm).mpr
    (Eventually.of_forall fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (cap z hz)))))

/-- On the original survivor, the native common mass is exactly the
loss in the contour odds after the combined cut. -/
theorem native_weighted_common_is_survivor_decrement {β : ℝ} (β0 : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (dis : Disjoint R H) (safe : ∀ e : Tile a n, (0,e) ∉ R)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ z, 0 ≤ W z) (w1 : ∀ z, W z ≤ 1)
    (keep : ∀ z, W (exchangeHeldFramedLinks H U R z) = W z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let ρ := μ.withDensity (fun z => ENNReal.ofReal (W z))
    let A := heldFramedMaskAction β H U R
    let T := exchangeHeldFramedLinks H U R
    (ρ ⊓ ρ.map T).real Set.univ + (∫ z,W z*|contourOdds (A z)| ∂μ) = ∫ z,W z ∂μ := by
  intro μ ρ A T
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have dom : ρ ≤ μ := by
    simpa only [withDensity_one] using (withDensity_mono (μ := μ)
      (f := fun z => ENNReal.ofReal (W z)) (g := 1) (Eventually.of_forall fun z => by
        change ENNReal.ofReal (W z) ≤ 1
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (w1 z)))
  let _ : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ dom
  have pres := exchange_held_framed_links_preserving β0 H U Um R
  have Ab := held_framed_mask_action_bm β0 H U Um R
  have tilt := (stationary_weighted_involution_common β0 T A W Ab.1 wb.1 w0 w1 pres
    (exchange_held_framed_links_involutive H U R dis)
    (held_framed_mask_density β0 H U R dis safe) keep).1
  have reflect (z : PairedHistory N a n) : A (T z) = -A z := by
    have h := held_framed_mask_action_symmDiff β0 H R R U dis dis safe safe z
    change heldFramedMaskAction β H U (R ∆ R) z = A (T z)+A z at h
    have zero : heldFramedMaskAction β H U ⊥ z = 0 := by
      simp [heldFramedMaskAction,pinnedContourLogAction,pinnedCutInteractions]
    rw [symmDiff_self,zero] at h
    linarith only [h]
  let v (z : PairedHistory N a n) := |contourOdds (A z)|
  let next := ρ.withDensity (fun z => ENNReal.ofReal (v z))
  have vb : BM v := ⟨(continuous_contourOdds.measurable.comp Ab.1).abs,1,fun z => by
    rw [abs_abs]
    exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  have partition := contour_exchange_common_partition T pres.measurable A Ab.1 tilt reflect
    (fun _ => ()) measurable_const (fun _ => rfl)
  change (ρ ⊓ ρ.map T).map (fun _ => ()) + next.map (fun _ => ()) =
    ρ.map (fun _ => ()) at partition
  have e := congrArg (fun m : Measure Unit => m Set.univ) partition
  simp only [Measure.add_apply,MeasurableSet.univ,Measure.map_apply measurable_const,Set.preimage_univ] at e
  let _ : IsFiniteMeasure (ρ ⊓ ρ.map T) := isFiniteMeasure_of_le ρ inf_le_left
  have nextLe : next ≤ ρ := by
    simpa only [withDensity_one] using (withDensity_mono (μ := ρ)
      (f := fun z => ENNReal.ofReal (v z)) (g := 1) (Eventually.of_forall fun z => by
        change ENNReal.ofReal (v z) ≤ 1
        simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal ((abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))))
  let _ : IsFiniteMeasure next := isFiniteMeasure_of_le ρ nextLe
  have real := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at real
  have nextWeight : next = μ.withDensity (fun z => ENNReal.ofReal (W z*v z)) := by
    unfold next ρ
    rw [← withDensity_mul μ wb.1.ennreal_ofReal vb.1.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (w0 z)).symm
  have nr : next.real Set.univ = ∫ z,W z*v z ∂μ := by
    unfold Measure.real
    rw [nextWeight,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (wb.mul vb).int
        (Eventually.of_forall fun z => mul_nonneg (w0 z) (abs_nonneg _)),
      ENNReal.toReal_ofReal (integral_nonneg (fun z => mul_nonneg (w0 z) (abs_nonneg _)))]
  have rwg : ρ.real Set.univ = ∫ z,W z ∂μ := by
    unfold Measure.real ρ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal wb.int (Eventually.of_forall w0),
      ENNReal.toReal_ofReal (integral_nonneg w0)]
  change (ρ ⊓ ρ.map T).real Set.univ + next.real Set.univ = ρ.real Set.univ at real
  rw [nr,rwg] at real
  exact real

/-- Two recurring complete native records give a reciprocal match
on the original surviving Wilson law. The first local involution
reverses its entire likelihood packet. The other packet stays fixed,
and the compound cut is paid on the resulting event. -/
theorem native_joint_packet_forced_match
    (a : Axis) (L J : Type*) [Fintype L] [Fintype J]
    (C η ε : ℝ) (C0 : 0 ≤ C) (η0 : 0 < η) (ε0 : 0 < ε) :
    ∃ (M : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ {n : Side} {N : ℕ}, 2 ≤ n.val → ∀ {β : ℝ}, 1 ≤ β →
      ∀ (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n), Measurable U →
      ∀ (cuts : Fin M → Finset (PinnedLink N a n))
        (ends : Fin M → L → PinnedLink N a n)
        (faces : ∀ j, J ≃ ↥(pinnedCutInteractions (cuts j))),
        (∀ j, Disjoint (cuts j) H) →
        (∀ j e, (0,e) ∉ cuts j) →
        (∀ j e, (Fin.last N,e) ∉ cuts j) →
        (∀ i j, i < j → ∀ l, ends j l ∉ cuts i) →
        (∀ i j, i < j → ∀ x ∈ cuts i, ∀ y ∈ cuts j, x.1.val+1 < y.1.val) →
        ∀ (W : PairedHistory N a n → ℝ), BM W → (∀ z, 0 ≤ W z) → (∀ z, W z ≤ 1) →
        let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
        let ρ := μ.withDensity (fun z => ENNReal.ofReal (W z))
        let T (j : Fin M) := exchangeHeldFramedLinks H U (cuts j)
        let P (j : Fin M) := nativeJointPacket β H (cuts j) U (ends j) (fun k => (faces j k).1)
        let A := heldFramedMaskAction β H U
        (∀ j z, W (T j z) = W z) →
        η ≤ ∫ z,W z ∂μ →
        (∀ j, (∫ z,|A (cuts j) z| ∂μ) ≤ C) →
        ∃ i j : Fin M, i < j ∧ ∃ G : Set (PairedHistory N a n), MeasurableSet G ∧
          (∀ z ∈ G, dist (P i (T i z)) (P j z) < ε ∧
            |A (cuts i ∆ cuts j) z| ≤ 2*(Fintype.card J:ℝ)*ε) ∧
          ENNReal.ofReal δ ≤ ρ G ∧
          ENNReal.ofReal (δ*Real.exp (-(2*(Fintype.card J:ℝ)*ε))) ≤
            (ρ ⊓ ρ.map (exchangeHeldFramedLinks H U (cuts i ∆ cuts j))) G ∧
          (∫ z,W z*|contourOdds (A (cuts i ∆ cuts j) z)| ∂μ) +
            δ*Real.exp (-(2*(Fintype.card J:ℝ)*ε)) ≤ ∫ z,W z ∂μ := by
  classical
  let E := (L → ℍ[ℝ] × ℍ[ℝ]) × (J → ℝ × ℝ)
  let load := 1+16*(Fintype.card J:ℝ)*wilsonVacuumLocalThermalConstant a+C
  have heat0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have load0 : 0 ≤ load := by unfold load; positivity
  obtain ⟨M,B,M0,B0,recur⟩ := joint_return_recurrence_from_first_moments E load η ε load0 η0 ε0
  let t := η/(2*(M:ℝ)^2)
  let δ := Real.exp (-(2*(Fintype.card J:ℝ)*B))*t
  have Mpos : (0:ℝ) < M := by exact_mod_cast M0
  have δ0 : 0 < δ := by unfold δ t; positivity
  refine ⟨M,δ,M0,δ0,fun {n} {N} hn {β} β1 H U Um cuts ends faces dis safe vac ports apart W wb w0 w1 => ?_⟩
  intro μ ρ T P A keep signal mean
  have β0 := zero_le_one.trans β1
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have dom : ρ ≤ μ := by
    simpa only [withDensity_one] using (withDensity_mono (μ := μ)
      (f := fun z => ENNReal.ofReal (W z)) (g := 1)
      (Eventually.of_forall fun z => by
        change ENNReal.ofReal (W z) ≤ 1
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (w1 z)))
  let _ : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ dom
  have total : ρ.real Set.univ = ∫ z,W z ∂μ := by
    unfold Measure.real ρ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal wb.int (Eventually.of_forall w0),
      ENNReal.toReal_ofReal (integral_nonneg w0)]
  have pm (j : Fin M) : Measurable (P j) :=
    native_joint_packet_measurable β0 H (cuts j) U Um (ends j) (fun k => (faces j k).1)
  have estimate (j : Fin M) :
      Integrable (fun z => ‖P j z‖) μ ∧ (∫ z,‖P j z‖ ∂μ) ≤ load :=
    native_joint_packet_complete_moment hn β1 H (cuts j) U Um (dis j) (safe j) (vac j)
      (ends j) (faces j) C (mean j)
  obtain ⟨i,j,lt,found⟩ := recur ρ P (signal.trans_eq total.symm) pm
    (fun j => (estimate j).1.mono_measure dom)
    (fun j => (integral_mono_measure dom (Eventually.of_forall (fun z => norm_nonneg (P j z)))
      (estimate j).1).trans (estimate j).2)
  let S := {z | ‖P i z‖ ≤ B ∧ ‖P j z‖ ≤ B ∧ dist (P i z) (P j z) < ε}
  have Sm : MeasurableSet S :=
    (measurableSet_le (pm i).norm measurable_const).inter
      ((measurableSet_le (pm j).norm measurable_const).inter
        (measurableSet_lt ((pm i).dist (pm j)) measurable_const))
  have S0 : t ≤ ρ.real S := found
  let G := T i ⁻¹' S
  have Tm (j : Fin M) : Measurable (T j) :=
    (exchange_held_framed_links_preserving β0 H U Um (cuts j)).measurable
  have Gm : MeasurableSet G := Sm.preimage (Tm i)
  have reverse (l : Fin M) (z : PairedHistory N a n) : A (cuts l) (T l z) = -A (cuts l) z := by
    have law := held_framed_mask_action_symmDiff β0 H (cuts l) (cuts l) U
      (dis l) (dis l) (safe l) (safe l) z
    change A (cuts l ∆ cuts l) z = A (cuts l) (T l z)+A (cuts l) z at law
    have empty : A ⊥ z = 0 := by
      simp [A,heldFramedMaskAction,pinnedContourLogAction,pinnedCutInteractions]
    rw [symmDiff_self,empty] at law
    linarith only [law]
  have end_eq (l : Fin M) (z : PairedHistory N a n) :
      A (cuts l) z = ∑ k, (((P l z).2 k).2-((P l z).2 k).1) := by
    exact held_framed_action_eq_joint_packet β H (cuts l) U (dis l) (safe l) (vac l)
      (ends l) (faces l) z
  have cap (z : PairedHistory N a n) (hz : z ∈ S) : A (cuts i) z ≤ 2*(Fintype.card J:ℝ)*B := by
    have h := joint_packet_absolute_action_cap (P i z) hz.1
    rw [← end_eq i z] at h
    exact (le_abs_self _).trans h
  have inv (l : Fin M) : Function.Involutive (T l) :=
    exchange_held_framed_links_involutive H U (cuts l) (dis l)
  have tilt (l : Fin M) :
      ρ.map (T l) = ρ.withDensity (fun z => ENNReal.ofReal (Real.exp (-A (cuts l) z))) :=
    (stationary_weighted_involution_common β0 (T l) (A (cuts l)) W
      (held_framed_mask_action_bm β0 H U Um (cuts l)).1 wb.1 w0 w1
      (exchange_held_framed_links_preserving β0 H U Um (cuts l))
      (inv l) (held_framed_mask_density β0 H U (cuts l) (dis l) (safe l)) (keep l)).1
  have massG : ENNReal.ofReal δ ≤ ρ G := by
    have gain := native_cut_tilt_lower_on_event ρ (T i) (A (cuts i)) (tilt i) (Tm i) S Sm cap
    have weight : ENNReal.ofReal t ≤ ρ S :=
      (ENNReal.ofReal_le_ofReal S0).trans_eq ofReal_measureReal
    have h : ENNReal.ofReal δ ≤ ENNReal.ofReal (Real.exp (-(2*(Fintype.card J:ℝ)*B)))*ρ S := by
      unfold δ
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      gcongr
    exact h.trans gain
  let D := cuts i ∆ cuts j
  have other (z : PairedHistory N a n) : P j (T i z) = P j z :=
    native_joint_packet_fixed_by_other_end β H (cuts i) (cuts j) U (dis i) (dis j) (safe i)
      (ends j) (faces j) (ports i j lt) (fun x hx y hy => Or.inl (apart i j lt x hx y hy)) z
  have merge (z : PairedHistory N a n) : A D z = A (cuts i) z + A (cuts j) z := by
    have h := held_framed_mask_action_symmDiff β0 H (cuts i) (cuts j) U
      (dis i) (dis j) (safe i) (safe j) z
    change A D z = A (cuts i) (T j z)+A (cuts j) z at h
    have fixed := held_framed_mask_action_fixed_by_separated_end β H (cuts i) (cuts j) U
      (dis j) (safe j) (fun x hx y hy => Or.inl (apart i j lt x hx y hy)) z
    change A (cuts i) (T j z) = A (cuts i) z at fixed
    rwa [fixed] at h
  have matched (z : PairedHistory N a n) (hz : z ∈ G) :
      dist (P i (T i z)) (P j z) < ε ∧ |A D z| ≤ 2*(Fintype.card J:ℝ)*ε := by
    have original : T i z ∈ S := hz
    have close := original.2.2
    rw [other] at close
    refine ⟨close,?_⟩
    have bill := joint_packet_energy_difference_control (P i (T i z)) (P j z) close.le
    rw [← end_eq i (T i z),← end_eq j z,reverse i z,
      show -(A (cuts i) z)-A (cuts j) z = -(A (cuts i) z+A (cuts j) z) by ring,abs_neg,← merge] at bill
    exact bill
  have dH : Disjoint D H :=
    (Finset.disjoint_union_left.mpr ⟨dis i,dis j⟩).mono_left Finset.symmDiff_subset_union
  have d0 (e : Tile a n) : (0,e) ∉ D := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun h => safe i e h.1) (fun h => safe j e h.1)
  let TD := exchangeHeldFramedLinks H U D
  have wD (z) : W (TD z) = W z := by
    unfold TD D
    rw [← exchange_held_framed_links_symmDiff H U (cuts i) (cuts j) (dis i) (dis j) z]
    exact (keep i (T j z)).trans (keep j z)
  have common := (stationary_weighted_involution_common β0 TD (A D) W
    (held_framed_mask_action_bm β0 H U Um D).1 wb.1 w0 w1
    (exchange_held_framed_links_preserving β0 H U Um D)
    (exchange_held_framed_links_involutive H U D dH)
    (held_framed_mask_density β0 H U D dH d0) wD).2
  let Kε := 2*(Fintype.card J:ℝ)*ε
  have accepted : ENNReal.ofReal (δ*Real.exp (-Kε)) ≤ (ρ ⊓ ρ.map TD) G := by
    rw [common,withDensity_apply _ Gm]
    have capG (z : PairedHistory N a n) (hz : z ∈ G) :
        ENNReal.ofReal (Real.exp (-Kε))*ENNReal.ofReal (W z) ≤
          ENNReal.ofReal (W z*min 1 (Real.exp (-A D z))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left
        (le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold Kε; positivity)))
          (Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans (matched z hz).2)))) (w0 z)
    have h := lintegral_mono_ae (μ := μ.restrict G) ((ae_restrict_iff' Gm).mpr (Eventually.of_forall capG))
    rw [lintegral_const_mul _ wb.1.ennreal_ofReal,← withDensity_apply _ Gm] at h
    have scale : ENNReal.ofReal (Real.exp (-Kε))*ENNReal.ofReal δ ≤
        ENNReal.ofReal (Real.exp (-Kε))*ρ G := by
      gcongr
    have b := scale.trans h
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),mul_comm] at b
    exact b
  refine ⟨i,j,lt,G,Gm,matched,massG,accepted,?_⟩
  let common := ρ ⊓ ρ.map TD
  let _ : IsFiniteMeasure common := isFiniteMeasure_of_le ρ inf_le_left
  have floor : δ*Real.exp (-Kε) ≤ common.real Set.univ := by
    have h : ENNReal.ofReal (δ*Real.exp (-Kε)) ≤ common Set.univ :=
      accepted.trans (measure_mono (subset_univ _))
    have real := ENNReal.toReal_mono (measure_ne_top common Set.univ) h
    rw [ENNReal.toReal_ofReal (mul_nonneg δ0.le (Real.exp_nonneg _))] at real
    exact real
  have eq := native_weighted_common_is_survivor_decrement β0 H D U Um dH d0 W wb w0 w1 wD
  change common.real Set.univ + (∫ z,W z*|contourOdds (A D z)| ∂μ) = ∫ z,W z ∂μ at eq
  change (∫ z,W z*|contourOdds (A D z)| ∂μ) + δ*Real.exp (-Kε) ≤ ∫ z,W z ∂μ
  linarith only [floor,eq]

/-- Temporal separation from a cut also separates its complete read,
including every exterior member of each straddling plaquette. -/
theorem native_cut_read_support_off_earlier_mask
    (E R : Finset (PinnedLink N a n))
    (apart : ∀ x ∈ E, ∀ y ∈ R, x.1.val+1 < y.1.val) :
    Disjoint E (nativeCutReadSupport R) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv read
  rcases Finset.mem_union.mp read with h|h
  · exact (Nat.not_lt_of_ge (Nat.le_succ _)) (apart v hv v h)
  · obtain ⟨i,cut,incidence⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_,⟨y,hy,on⟩,_⟩ := Finset.mem_filter.mp cut
    exact (not_le_of_gt (apart v hv y on)) (pinned_interaction_time_le_succ hy incidence)

/-- Slot addresses in the clock coordinates of one return. Their
spatial labels and the two spatial half-weight tags are retained. -/
def nativePacketPortName (origin : ℕ) (x : PinnedLink N a n) : ℤ × Tile a n :=
  ((x.1.val:ℤ)-(origin:ℤ),x.2)

def nativePacketFaceName (origin : ℕ) (i : PinnedInteraction N a n) :
    Unit ⊕ (ℤ × (Tile a n ⊕ SmallFace a n ⊕ SmallFace a n)) :=
  match i with
  | .inl u => .inl u
  | .inr (t,j) => .inr (((t.val:ℤ)-(origin:ℤ)),j)

private theorem native_packet_port_name_injective (origin : ℕ) :
    Function.Injective (nativePacketPortName (a := a) (n := n) (N := N) origin) := by
  intro x y same
  have t := congrArg Prod.fst same
  dsimp [nativePacketPortName] at t
  exact Prod.ext (Fin.ext (by omega)) (congrArg (fun p : ℤ × Tile a n => p.2) same)

private theorem native_packet_face_name_injective (origin : ℕ) :
    Function.Injective (nativePacketFaceName (a := a) (n := n) (N := N) origin) := by
  intro i j h
  rcases i with u|⟨s,p⟩ <;> rcases j with v|⟨t,q⟩
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · have packed := Sum.inr.inj h
    have clock : (s.val:ℤ)-(origin:ℤ) = (t.val:ℤ)-(origin:ℤ) := congrArg Prod.fst packed
    have tag : p = q := congrArg Prod.snd packed
    have hour : (s.val:ℤ) = (t.val:ℤ) := by omega
    have hs : s = t := Fin.ext (by exact_mod_cast hour)
    cases hs
    cases tag
    rfl

private def equivNativeName {X Y : Type*} [DecidableEq Y]
    (name : X → Y) (inj : Function.Injective name) (S : Finset X) :
    ↥(S.image name) ≃ ↥S :=
  (Equiv.ofBijective (fun x : ↥S => (⟨name x,Finset.mem_image_of_mem name x.2⟩ : ↥(S.image name))) (by
    refine ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨x,hx⟩,rfl⟩)).symm

/-- A recurring normalized type supplies its complete indexing
from the actual addresses. No occurrence is merged by normalization. -/
def nativeCutPortNames (R : Finset (PinnedLink N a n)) (origin : ℕ) :
    ↥((nativeCutReadSupport R).image (nativePacketPortName origin)) ≃ ↥(nativeCutReadSupport R) :=
  equivNativeName _ (native_packet_port_name_injective origin) _

open Classical in
def nativeCutFaceNames (R : Finset (PinnedLink N a n)) (origin : ℕ) :
    ↥((pinnedCutInteractions R).image (nativePacketFaceName origin)) ≃ ↥(pinnedCutInteractions R) :=
  equivNativeName _ (native_packet_face_name_injective origin) _

/-- The signed charge of the full off-chart roster of an actual cut. -/
def nativeFramedExteriorAction (β : ℝ)
    (H G R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (z : PairedHistory N a n) : ℝ :=
  let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
  ∑ i ∈ pinnedCutInteractionsOffMatches (H ∪ G) R,
    pinnedInteractionLogCharge β q.1 q.2 R i

/-- A budget fixed by the placed chart and the same held forest that
selects the witnesses. The residue remains on the original weights. -/
def NativeChartSurvivorBudget (H Chart : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (amount : ℝ) : Prop :=
  ∀ (R G : ℕ → Finset (PinnedLink N a n)) (M : ℕ),
    (∀ k < M, G k ⊆ Chart) → (∀ k < M, Disjoint (G k) H) →
    (∀ j < M, ∀ k < M, j ≠ k → Disjoint (G j) (G k)) →
    (∀ k < M, ∀ e : Tile a n, (Fin.last N,e) ∉ R k) →
    ∀ {β : ℝ}, 1 ≤ β → ∀ W : ℕ → PairedHistory N a n → ℝ,
      (∀ k < M, BM (W k)) → (∀ k z, 0 ≤ W k z) → (∀ k z, W k z ≤ 1) →
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∑ k ∈ Finset.range M,∫ z,W k z*|heldFramedMaskAction β H U (R k) z| ∂μ) ≤ amount +
      ∑ k ∈ Finset.range M,∫ z,W k z*|nativeFramedExteriorAction β H (G k) (R k) U z| ∂μ

open PisotSpec.Subst in
/-- The original Pisot chart places bounded end packets in one forest.
Each packet contains the full native cut read and both likelihood
channels of every straddler. The recurrence consumes the original
survivor of the layer sweep. -/
theorem pisot_native_complete_cap_forced_match
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (L J : Type*) [Fintype L] [Fintype J] (capSize : ℕ)
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    ∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (o : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N o (pisotRefinedCoverEdges σ m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          let H := F.frameSupport
          let U := F.onFrameSupport.frame
          NativeChartSurvivorBudget H Chart U (debit*lambda^m) ∧
          ∀ (seed : Finset (PinnedLink N a n)) (k : ℕ)
            (cuts : Fin M → Finset (PinnedLink N a n))
            (ports : ∀ j, L ≃ ↥(nativeCutReadSupport (cuts j)))
            (faces : ∀ j, J ≃ ↥(pinnedCutInteractions (cuts j))),
            (∀ j, cuts j ⊆ Chart \ (H ∪ pinnedContourLayers seed k)) →
            (∀ j, (cuts j).card ≤ capSize) →
            (∀ i j, i < j → ∀ x ∈ cuts i, ∀ y ∈ cuts j, x.1.val+1 < y.1.val) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              let W := nativeRepairSurvivor β H seed U (fun _ => 1) k
              let ρ := μ.withDensity (fun z => ENNReal.ofReal (W z))
              let T (j : Fin M) := exchangeHeldFramedLinks H U (cuts j)
              let P (j : Fin M) := nativeJointPacket β H (cuts j) U (fun l => (ports j l).1)
                (fun i => (faces j i).1)
              let A := heldFramedMaskAction β H U
              η ≤ ∫ z,W z ∂μ →
                ∃ i j : Fin M, i < j ∧ ∃ G : Set (PairedHistory N a n), MeasurableSet G ∧
                  (∀ z ∈ G, dist (P i (T i z)) (P j z) < ε ∧
                    |A (cuts i ∆ cuts j) z| ≤ 2*(Fintype.card J:ℝ)*ε) ∧
                  ENNReal.ofReal δ ≤ ρ G ∧
                  ENNReal.ofReal (δ*Real.exp (-(2*(Fintype.card J:ℝ)*ε))) ≤
                    (ρ ⊓ ρ.map (exchangeHeldFramedLinks H U (cuts i ∆ cuts j))) G ∧
                  (∫ z,W z*|contourOdds (A (cuts i ∆ cuts j) z)| ∂μ) +
                    δ*Real.exp (-(2*(Fintype.card J:ℝ)*ε)) ≤ ∫ z,W z ∂μ := by
  classical
  obtain ⟨_,C,_,C0,place⟩ := pisot_refined_chart_sparse_action_buffered_with_survivor σ pisot irr lengths a E
  obtain ⟨M,δ,M0,δ0,matchFound⟩ := native_joint_packet_forced_match a L J
    ((capSize:ℝ)*C) η ε (by positivity) η0 ε0
  obtain ⟨depth,atScale⟩ := place debit debit0
  refine ⟨M,depth,δ,M0,δ0,fun m hm margin => ?_⟩
  obtain ⟨o,limit,native⟩ := atScale m hm margin
  refine ⟨o,limit,fun n N hn hN inside => ?_⟩
  intro Chart
  obtain ⟨_,B,F,buffer,_,thermal,payRecut⟩ := native n N hn hN inside
  refine ⟨B,F,payRecut,?_⟩
  let H := F.frameSupport
  let U := F.onFrameSupport.frame
  intro seed k cuts ports faces sub card apart β β1 μ W ρ T P A live
  have β0 := zero_le_one.trans β1
  have Um := F.onFrameSupport.continuous_frame.measurable
  have inChart (j) : cuts j ⊆ Chart := (sub j).trans Finset.sdiff_subset
  have pin (j) (e : Tile a n) : (0,e) ∉ cuts j := by
    intro hit
    exact (Nat.not_lt_zero margin) (buffer _ (inChart j hit)).1
  have vac (j) (e : Tile a n) : (Fin.last N,e) ∉ cuts j := by
    intro hit
    have h := (buffer _ (inChart j hit)).2
    simp only [Fin.val_last] at h
    omega
  have dis (j) : Disjoint (cuts j) H := by
    apply Finset.disjoint_left.mpr
    intro v h hv
    exact (Finset.mem_sdiff.mp (sub j h)).2 (Finset.mem_union_left _ hv)
  have port (i j : Fin M) (lt : i < j) (l : L) : (ports j l).1 ∉ cuts i :=
    fun h => Finset.disjoint_left.mp (native_cut_read_support_off_earlier_mask _ _
      (apart i j lt)) h (ports j l).2
  have keep (j : Fin M) (z : PairedHistory N a n) : W (T j z) = W z :=
    native_repair_survivor_congr_on_held β H seed U (fun _ => 1) k (T j z) z rfl
      (fun v hv => framed_exchange_link_fixed_off_mask H (cuts j) U (dis j) (pin j) v
        (fun h => (Finset.mem_sdiff.mp (sub j h)).2 hv) z)
  have bm (j : ℕ) : BM (nativeRepairSurvivor β H seed U (fun _ => 1) j) := by
    unfold nativeRepairSurvivor
    apply (BM.const 1).mul
    have f (i : ℕ) : Measurable (fun z => |contourOdds (A (nativeFreeLayerCut H seed i) z)|) :=
      (continuous_contourOdds.measurable.comp
        (held_framed_mask_action_bm β0 H U Um (nativeFreeLayerCut H seed i)).1).abs
    refine ⟨Finset.measurable_prod _ (fun i _ => f i),1,fun z => ?_⟩
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
      (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  have nonneg (z : PairedHistory N a n) : 0 ≤ W z := by
    unfold W nativeRepairSurvivor
    exact mul_nonneg zero_le_one (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
  have one (z : PairedHistory N a n) : W z ≤ 1 := by
    unfold W nativeRepairSurvivor
    rw [one_mul]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
      (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  have mean (j : Fin M) :
      (∫ z,|A (cuts j) z| ∂μ) ≤ (capSize:ℝ)*C :=
    (thermal (cuts j) (inChart j) β1).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card j) C0)
  exact matchFound hn β1 H U Um cuts (fun j l => (ports j l).1) faces dis pin vac port apart
    W (bm k) nonneg one keep live mean

end
end Foundations.Substitutions.WilsonTick
