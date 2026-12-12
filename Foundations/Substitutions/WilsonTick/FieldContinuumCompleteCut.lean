import Foundations.Substitutions.WilsonTick.FieldContinuumReturnCoverage

/-! The complete Wilson cut and the survivor-conditioned common law. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- The full cut record includes every native straddler, including
faces outside the source chart and the initial/terminal interactions. -/
def nativeCutReadSupport (R : Finset (PinnedLink N a n)) : Finset (PinnedLink N a n) :=
  R ∪ (pinnedCutInteractions R).biUnion pinnedInteractionSupport

abbrev NativeCutRecord (R : Finset (PinnedLink N a n)) :=
  {x // x ∈ nativeCutReadSupport R} → WilsonPairedLink

def nativeCutRead (R : Finset (PinnedLink N a n)) (z : PairedHistory N a n) : NativeCutRecord R :=
  fun x => pinnedHistoryLink z.1 z.2 x.1

theorem measurable_native_cut_read (R : Finset (PinnedLink N a n)) :
    Measurable (nativeCutRead R) := by
  apply measurable_pi_lambda
  rintro ⟨⟨j,e⟩,h⟩
  induction j using Fin.cases with
  | zero =>
    exact ((measurable_pi_apply e).comp measurable_fst.fst).prodMk
      ((measurable_pi_apply e).comp measurable_fst.snd)
  | succ j =>
    have q := (measurable_pi_apply j).comp
      (measurable_snd : Measurable (fun z : PairedHistory N a n => z.2))
    exact ((measurable_pi_apply e).comp q.fst).prodMk ((measurable_pi_apply e).comp q.snd)

private def cutRecordValue (R : Finset (PinnedLink N a n)) (x : NativeCutRecord R)
    (v : PinnedLink N a n) : WilsonPairedLink :=
  if h : v ∈ nativeCutReadSupport R then x ⟨v,h⟩ else 1

/-- Values outside the straddlers are used only to evaluate a
fiber-constant function. The induced cut measure is still obtained
from the original stationary path. -/
def nativeCutSection (R : Finset (PinnedLink N a n)) (x : NativeCutRecord R) : PairedHistory N a n :=
  ((fun e => (cutRecordValue R x (0,e)).1,fun e => (cutRecordValue R x (0,e)).2),
    fun j => (fun e => (cutRecordValue R x (j.succ,e)).1,fun e => (cutRecordValue R x (j.succ,e)).2))

theorem measurable_native_cut_section (R : Finset (PinnedLink N a n)) :
    Measurable (nativeCutSection R) := by
  have value (v : PinnedLink N a n) : Measurable (fun x => cutRecordValue R x v) := by
    by_cases h : v ∈ nativeCutReadSupport R
    · simpa only [cutRecordValue,dif_pos h] using
        (measurable_pi_apply (⟨v,h⟩ : {l // l ∈ nativeCutReadSupport R}))
    · simp only [cutRecordValue,dif_neg h]
      exact measurable_const
  have row (j : Fin (N+1)) : Measurable fun x : NativeCutRecord R =>
      ((fun e => (cutRecordValue R x (j,e)).1),(fun e => (cutRecordValue R x (j,e)).2)) :=
    (measurable_pi_lambda _ fun e => (value (j,e)).fst).prodMk
      (measurable_pi_lambda _ fun e => (value (j,e)).snd)
  exact (row 0).prodMk (measurable_pi_lambda _ fun j => row j.succ)

theorem native_cut_section_reads (R : Finset (PinnedLink N a n)) (x : NativeCutRecord R)
    (v : PinnedLink N a n) (h : v ∈ nativeCutReadSupport R) :
    let z := nativeCutSection R x
    pinnedHistoryLink z.1 z.2 v = x ⟨v,h⟩ := by
  intro z
  rcases v with ⟨j,e⟩
  induction j using Fin.cases <;>
    simpa only [z,nativeCutSection,pinnedHistoryLink,Fin.cons_zero,Fin.cons_succ,
      cutRecordValue,dif_pos h]

private theorem native_cut_restore_reads (R : Finset (PinnedLink N a n))
    (z : PairedHistory N a n) (v : PinnedLink N a n) (h : v ∈ nativeCutReadSupport R) :
    let w := nativeCutSection R (nativeCutRead R z)
    pinnedHistoryLink w.1 w.2 v = pinnedHistoryLink z.1 z.2 v :=
  native_cut_section_reads R (nativeCutRead R z) v h

private theorem native_cut_charge_on_record (β : ℝ) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (z : PairedHistory N a n) :
    selectedShellLogAction β R U (nativeCutSection R (nativeCutRead R z)) =
      selectedShellLogAction β R U z := by
  apply selected_shell_log_action_congr
  · intro v hv
    exact native_cut_restore_reads R z v (Finset.mem_union_left _ hv)
  · intro i hi v hv
    exact native_cut_restore_reads R z v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩))

/-- If the frame is read on H and the current mask is E, knowing H
and all straddling interactions of E fixes its action. -/
theorem held_framed_mask_action_congr_record (β : ℝ) (H E : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (z w : PairedHistory N a n)
    (held : ∀ v ∈ H, pinnedHistoryLink z.1 z.2 v = pinnedHistoryLink w.1 w.2 v)
    (read : ∀ i ∈ pinnedCutInteractions E, ∀ v ∈ pinnedInteractionSupport i,
      pinnedHistoryLink z.1 z.2 v = pinnedHistoryLink w.1 w.2 v) :
    heldFramedMaskAction β H U E z = heldFramedMaskAction β H U E w := by
  let u := (U ((joinStationaryShell H).symm w).1)⁻¹
  let x := repaintPairedHistory u z
  let y := repaintPairedHistory u w
  unfold heldFramedMaskAction
  have gauge : U ((joinStationaryShell H).symm z).1 = U ((joinStationaryShell H).symm w).1 := by
    apply congrArg U
    funext v
    rw [shell_coordinate_read,shell_coordinate_read]
    exact held _ v.2
  rw [gauge]
  change pinnedContourLogAction β x.1 x.2 E = pinnedContourLogAction β y.1 y.2 E
  unfold pinnedContourLogAction
  apply Finset.sum_congr rfl
  intro i hi
  have same (v) (hv : v ∈ pinnedInteractionSupport i) :
      pinnedHistoryLink x.1 x.2 v = pinnedHistoryLink y.1 y.2 v := by
    unfold x y
    rw [repaint_native_pair_link,repaint_native_pair_link,read i hi v hv]
  simp only [pinnedInteractionLogCharge,pinnedPairFactor_congr_history β _ _ _ _ i _ same]

/-- Earlier native survivor factors are seen on the current held
region itself. In particular any choice of exterior fills or draws
leaves the original survivor weight fixed. -/
theorem native_repair_survivor_congr_on_held (β : ℝ)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (W₀ : PairedHistory N a n → ℝ) (k : ℕ) (z w : PairedHistory N a n)
    (initial : W₀ z = W₀ w)
    (held : ∀ v ∈ H ∪ pinnedContourLayers B k,
      pinnedHistoryLink z.1 z.2 v = pinnedHistoryLink w.1 w.2 v) :
    nativeRepairSurvivor β H B U W₀ k z = nativeRepairSurvivor β H B U W₀ k w := by
  classical
  unfold nativeRepairSurvivor
  rw [initial]
  apply congrArg (W₀ w * ·)
  apply Finset.prod_congr rfl
  intro j hj
  have le : j+1 ≤ k := Finset.mem_range.mp hj
  rw [held_framed_mask_action_congr_record β H (nativeFreeLayerCut H B j) U z w
    (fun v hv => held v (Finset.mem_union_left _ hv))]
  intro i hi v hv
  obtain ⟨_,⟨x,hx,inCut⟩,_⟩ := Finset.mem_filter.mp hi
  have next : v ∈ pinnedContourLayers B (j+1) := Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hv,x,hx,(Finset.mem_sdiff.mp inCut).1⟩)
  exact held v (Finset.mem_union_right _ (pinned_contour_layers_mono B le next))

private theorem finite_measure_likelihood_common {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (r : Y → ℝ≥0∞) (rm : Measurable r)
    (lr : ν = μ.withDensity r) :
    μ ⊓ ν = μ.withDensity (fun y => min 1 (r y)) := by
  let _ : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  apply le_antisymm
  · have ac : ν ≪ μ := by rw [lr]; exact withDensity_absolutelyContinuous _ _
    have h := measure_le_likelihood_overlap (J := μ) (K := μ ⊓ ν) (L := ν) inf_le_left inf_le_right ac
    refine h.trans_eq (withDensity_congr_ae ?_)
    have rr : ν.rnDeriv μ =ᵐ[μ] r := by rw [lr]; exact Measure.rnDeriv_withDensity μ rm
    filter_upwards [rr] with y h
    rw [h]
  · refine le_inf ?_ ?_
    · simpa only [withDensity_one] using (withDensity_mono (μ := μ)
        (f := fun y => min 1 (r y)) (g := 1) (Eventually.of_forall fun _ => min_le_left _ _))
    · rw [lr]
      exact withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)

/-- The weighted common part of the complete native swap is exactly
the common part of its complete recorded cut. This applies to any
bounded held weight, including the original survivor; remote fields
are integrated with their native law on both sides. -/
theorem native_selected_cut_weighted_common_exact
    {β : ℝ} (hβ : 0 ≤ β) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (safe : ∀ e : Tile a n, (0,e) ∉ R)
    (W : PairedHistory N a n → ℝ) (WB : BM W) (_w0 : ∀ z, 0 ≤ W z)
    (depends : ∀ z w : PairedHistory N a n,
      (∀ v ∈ R, pinnedHistoryLink z.1 z.2 v = pinnedHistoryLink w.1 w.2 v) → W z = W w) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let ν := μ.withDensity (fun z => ENNReal.ofReal (W z))
    let T := exchangeSelectedShell R U
    ((ν ⊓ ν.map T).map (nativeCutRead R)) =
      ν.map (nativeCutRead R) ⊓ (ν.map T).map (nativeCutRead R) := by
  intro μ ν T
  let read := nativeCutRead R
  let r (x : NativeCutRecord R) := ENNReal.ofReal
    (Real.exp (-selectedShellLogAction β R U (nativeCutSection R x)))
  have rm : Measurable r := ((selected_shell_log_action_bm hβ R U Um).1.comp
    (measurable_native_cut_section R)).neg.exp.ennreal_ofReal
  have readM := measurable_native_cut_read R
  have Tpres := exchange_selected_shell_preserving hβ R U Um
  have Tm : Measurable T := Tpres.measurable
  have same (z : PairedHistory N a n) : r (read z) = ENNReal.ofReal
      (Real.exp (-selectedShellLogAction β R U z)) :=
    congrArg (fun t => ENNReal.ofReal (Real.exp (-t))) (native_cut_charge_on_record β R U z)
  have tilt : μ.map T = μ.withDensity (r ∘ read) := by
    have h := stationary_involution_exchange_map hβ T (selectedShellLogAction β R U) Tpres
      (exchange_selected_shell_involutive R U)
      (fun z => selected_shell_log_density hβ R U safe z)
    rw [h]
    exact congrArg (fun d => μ.withDensity d) (funext fun z => (same z).symm)
  let w (z : PairedHistory N a n) := ENNReal.ofReal (W z)
  have wM : Measurable w := WB.1.ennreal_ofReal
  have fixed (z : PairedHistory N a n) : w (T z) = w z :=
    congrArg ENNReal.ofReal (depends _ _
      (fun v hv => exchange_selected_shell_fixes_interior R U safe z v hv))
  have norm : ν.map T = ν.withDensity (r ∘ read) := by
    have pres : MeasurePreserving T μ (μ.map T) := ⟨Tm,rfl⟩
    have h := map_density_composition pres w wM
    have ht : ν.map T = (μ.map T).withDensity w := by
      simpa only [ν,w,Function.comp_def,depends _ _
        (fun v hv => exchange_selected_shell_fixes_interior R U safe _ v hv),fixed] using h
    rw [ht,tilt]
    change (μ.withDensity (r ∘ read)).withDensity w = (μ.withDensity w).withDensity (r ∘ read)
    rw [← withDensity_mul μ (rm.comp readM) wM,← withDensity_mul μ wM (rm.comp readM),mul_comm]
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (WB.int (μ := μ)).2
  let _ : IsFiniteMeasure (ν.map T) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (ν.map read) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure ((ν.map T).map read) := Measure.isFiniteMeasure_map _ _
  have take : MeasurePreserving read ν (ν.map read) := ⟨readM,rfl⟩
  have after : (ν.map T).map read = (ν.map read).withDensity r := by
    rw [norm]
    exact map_density_composition take r rm
  rw [finite_measure_likelihood_common ν (ν.map T) (r ∘ read) (rm.comp readM) norm,
    finite_measure_likelihood_common (ν.map read) ((ν.map T).map read) r rm after]
  exact map_density_composition take (fun y => min 1 (r y)) (measurable_const.min rm)

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem native_plain_survivor_bm {β : ℝ} (hβ : 0 ≤ β)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (k : ℕ) :
    BM (nativeRepairSurvivor β H B U (fun _ => 1) k) := by
  unfold nativeRepairSurvivor
  simp only [one_mul]
  let q (i : ℕ) (z : PairedHistory N a n) :=
    |contourOdds (heldFramedMaskAction β H U (nativeFreeLayerCut H B i) z)|
  have qm (i : ℕ) : Measurable (q i) :=
    (continuous_contourOdds.measurable.comp
      (held_framed_mask_action_bm hβ H U Um (nativeFreeLayerCut H B i)).1).abs
  have q0 (i : ℕ) (z) : 0 ≤ q i z := abs_nonneg _
  have q1 (i : ℕ) (z) : q i z ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  exact ⟨Finset.measurable_prod _ (fun i _ => qm i),1,fun z => by
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => q0 i z)]
    exact Finset.prod_le_one (fun i _ => q0 i z) (fun i _ => q1 i z)⟩

/-- On the actual growing cuts the pre-existing survival weight is
held before the exchange. The equality computes the maximal common
measure of the two complete weighted fine laws by their cut records. -/
theorem native_layer_survivor_weighted_common_exact
    {β : ℝ} (hβ : 0 ≤ β) (H B : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (k : ℕ) :
    let R := H ∪ pinnedContourLayers B k
    (∀ e : Tile a n, (0,e) ∉ R) →
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := nativeRepairSurvivor β H B U (fun _ => 1) k
    let ν := μ.withDensity (fun z => ENNReal.ofReal (W z))
    let T := exchangeSelectedShell R (extendHeldShellFrame Finset.subset_union_left U)
    ((ν ⊓ ν.map T).map (nativeCutRead R)) =
      ν.map (nativeCutRead R) ⊓ (ν.map T).map (nativeCutRead R) := by
  intro R noParent μ W ν T
  have nonneg (z) : 0 ≤ W z := by
    unfold W nativeRepairSurvivor
    simp only [one_mul]
    exact Finset.prod_nonneg (fun i _ => abs_nonneg _)
  exact native_selected_cut_weighted_common_exact hβ R
    (extendHeldShellFrame Finset.subset_union_left U)
    (extend_held_shell_frame_measurable _ _ Um) noParent W
    (native_plain_survivor_bm hβ H B U Um k) nonneg
    (fun z w agree => native_repair_survivor_congr_on_held β H B U (fun _ => 1) k z w rfl agree)

/-- A physical increase by one layer never requires editing any data
that the original survivor has already read. This is an exact
locality statement before disintegrating the stationary law. -/
theorem native_layer_survivor_fixed_by_new_draws
    (β : ℝ) (H B : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (k : ℕ)
    (P : Finset (PinnedLink N a n))
    (fresh : P ⊆ pinnedContourLayers B (k+1) \ (H ∪ pinnedContourLayers B k))
    (z w : PairedHistory N a n)
    (edit : ∀ v ∉ P, pinnedHistoryLink z.1 z.2 v = pinnedHistoryLink w.1 w.2 v) :
    nativeRepairSurvivor β H B U (fun _ => 1) k z =
      nativeRepairSurvivor β H B U (fun _ => 1) k w := by
  apply native_repair_survivor_congr_on_held β H B U _ k z w rfl
  intro v hv
  exact edit v (fun p => (Finset.mem_sdiff.mp (fresh p)).2 hv)

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- The record uses the same exchange as the actual history. -/
def nativeCutExchange (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (x : NativeCutRecord R) : NativeCutRecord R :=
  nativeCutRead R (exchangeSelectedShell R U (nativeCutSection R x))

theorem measurable_native_cut_exchange {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U) :
    Measurable (nativeCutExchange R U) :=
  (measurable_native_cut_read R).comp
    ((exchange_selected_shell_preserving hβ R U Um).measurable.comp (measurable_native_cut_section R))

/-- The physical fine exchange descends to every recorded member
of the complete cut, in the same selected frame. -/
theorem native_cut_read_intertwines
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (safe : ∀ e : Tile a n, (0,e) ∉ R) (z : PairedHistory N a n) :
    nativeCutRead R (exchangeSelectedShell R U z) = nativeCutExchange R U (nativeCutRead R z) := by
  classical
  let w := nativeCutSection R (nativeCutRead R z)
  have gauge : U ((joinStationaryShell R).symm z).1 = U ((joinStationaryShell R).symm w).1 := by
    apply congrArg U
    funext v
    rw [shell_coordinate_read,shell_coordinate_read]
    exact (native_cut_restore_reads R z _ (Finset.mem_union_left _ v.2)).symm
  funext v
  change pinnedHistoryLink (exchangeSelectedShell R U z).1 (exchangeSelectedShell R U z).2 v.1 =
    pinnedHistoryLink (exchangeSelectedShell R U w).1 (exchangeSelectedShell R U w).2 v.1
  rw [exchange_selected_shell_link_read R U safe z,exchange_selected_shell_link_read R U safe w]
  rw [gauge,native_cut_restore_reads R z v.1 v.2]

/-- Recover a retained record after exchanging it twice. -/
theorem native_cut_exchange_involutive
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (safe : ∀ e : Tile a n, (0,e) ∉ R) :
    Function.Involutive (nativeCutExchange R U) := by
  intro x
  let z := nativeCutSection R x
  have read : nativeCutRead R z = x := funext fun v => native_cut_section_reads R x v.1 v.2
  rw [← read,← native_cut_read_intertwines R U safe z,
    ← native_cut_read_intertwines R U safe (exchangeSelectedShell R U z),
    exchange_selected_shell_involutive R U z]

private theorem held_weight_stationary_exchange_tilt
    {β : ℝ} (hβ : 0 ≤ β) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (safe : ∀ e : Tile a n, (0,e) ∉ R)
    (W : PairedHistory N a n → ℝ) (Wm : Measurable W)
    (fixed : ∀ z, W (exchangeSelectedShell R U z) = W z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let ν := μ.withDensity (fun z => ENNReal.ofReal (W z))
    let T := exchangeSelectedShell R U
    ν.map T = ν.withDensity (fun z => ENNReal.ofReal (Real.exp (-selectedShellLogAction β R U z))) := by
  intro μ ν T
  let A := selectedShellLogAction β R U
  let r (z : PairedHistory N a n) := ENNReal.ofReal (Real.exp (-A z))
  let w (z : PairedHistory N a n) := ENNReal.ofReal (W z)
  have wM : Measurable w := Wm.ennreal_ofReal
  have rM : Measurable r := (selected_shell_log_action_bm hβ R U Um).1.neg.exp.ennreal_ofReal
  have base := exchange_selected_shell_preserving hβ R U Um
  have preserve : MeasurePreserving T μ (μ.map T) := ⟨base.measurable,rfl⟩
  have law : μ.map T = μ.withDensity r := stationary_involution_exchange_map hβ T A base
    (exchange_selected_shell_involutive R U) fun z => selected_shell_log_density hβ R U safe z
  have move : ν.map T = (μ.map T).withDensity w := by
    have moved := map_density_composition preserve w wM
    have point (z) : w (T z) = w z := congrArg ENNReal.ofReal (fixed z)
    simpa only [ν,point] using moved
  change ν.map T = ν.withDensity r
  rw [move,law,show ν = μ.withDensity w from rfl,← withDensity_mul μ rM wM,
    ← withDensity_mul μ wM rM,mul_comm]

private theorem contour_loss_times_two_densities (x : ℝ) :
    (1-|contourOdds x|)*(1+Real.exp (-x)) = 2*min 1 (Real.exp (-x)) := by
  let r := Real.exp (-x)
  have pos : 0 < 1+r := by positivity
  unfold contourOdds
  change (1-|(1-r)/(1+r)|)*(1+r) = 2*min 1 r
  rw [abs_div,abs_of_pos pos,sub_mul,one_mul,div_mul_cancel₀ _ pos.ne']
  rcases le_total r 1 with h|h
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring

private theorem contour_loss_even (x : ℝ) :
    1-|contourOdds (-x)| = 1-|contourOdds x| := by
  let q := Real.exp (-x)
  have q0 : 0 < q := Real.exp_pos _
  have h : contourOdds (-x) = -contourOdds x := by
    unfold contourOdds
    rw [neg_neg,show Real.exp x = q⁻¹ by
      unfold q; rw [← Real.exp_neg,neg_neg]]
    change (1-q⁻¹)/(1+q⁻¹) = -((1-q)/(1+q))
    field_simp [q0.ne',show 0 < 1+q⁻¹ by positivity |>.ne',
      show 0 < 1+q by positivity |>.ne']
    <;> ring
  rw [h,abs_neg]

private theorem finite_bounded_measurable_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (b : BM f) : Integrable f μ := by
  obtain ⟨C,h⟩ := b.2
  exact Integrable.of_bound b.1.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

/-- The common mass of the complete weighted fine laws is exactly
the actual amount removed in the survivor recurrence. No marginal
odds or divided action is introduced. -/
theorem native_selected_cut_common_mass_eq_survival_payment
    {β : ℝ} (hβ : 0 ≤ β) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (safe : ∀ e : Tile a n, (0,e) ∉ R)
    (W : PairedHistory N a n → ℝ) (WB : BM W) (w0 : ∀ z, 0 ≤ W z)
    (fixed : ∀ z, W (exchangeSelectedShell R U z) = W z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let ν := μ.withDensity (fun z => ENNReal.ofReal (W z))
    let T := exchangeSelectedShell R U
    (ν ⊓ ν.map T).real Set.univ =
      ∫ z,W z*(1-|contourOdds (selectedShellLogAction β R U z)|) ∂μ := by
  intro μ ν T
  let A := selectedShellLogAction β R U
  let r (z : PairedHistory N a n) := ENNReal.ofReal (Real.exp (-A z))
  let p (z : PairedHistory N a n) := min 1 (Real.exp (-A z))
  let f (z : PairedHistory N a n) := 1-|contourOdds (A z)|
  have Am := (selected_shell_log_action_bm hβ R U Um).1
  have rM : Measurable r := Am.neg.exp.ennreal_ofReal
  have pM : Measurable p := measurable_const.min Am.neg.exp
  have fM : Measurable f := measurable_const.sub (continuous_contourOdds.measurable.comp Am).abs
  have p0 (z) : 0 ≤ p z := le_min zero_le_one (Real.exp_nonneg _)
  have f0 (z) : 0 ≤ f z := sub_nonneg.mpr ((abs_contourOdds_le _).trans
    (sub_le_self _ (Real.exp_nonneg _)))
  have fb : BM f := ⟨fM,1,fun z =>
    (abs_of_nonneg (f0 z)).trans_le (sub_le_self _ (abs_nonneg _))⟩
  have pb : BM p := ⟨pM,1,fun z => (abs_of_nonneg (p0 z)).trans_le (min_le_left _ _)⟩
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (WB.int (μ := μ)).2
  let _ : IsFiniteMeasure (ν.map T) := Measure.isFiniteMeasure_map _ _
  have norm : ν.map T = ν.withDensity r :=
    held_weight_stationary_exchange_tilt hβ R U Um safe W WB.1 fixed
  have tm : Measurable T := (exchange_selected_shell_preserving hβ R U Um).measurable
  have ffix (z) : f (T z) = f z := by
    unfold f
    rw [show A (T z) = -A z from selected_shell_log_action_odd hβ R U safe z,
      contour_loss_even]
  have mf := integral_map (μ := ν) tm.aemeasurable (f := f) fM.aestronglyMeasurable
  rw [norm,integral_withDensity_eq_integral_toReal_smul rM
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f] at mf
  simp_rw [r,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul,ffix] at mf
  have pi : Integrable p ν := finite_bounded_measurable_integrable pb
  have fi : Integrable f ν := finite_bounded_measurable_integrable fb
  have rfi : Integrable (fun z => Real.exp (-A z)*f z) ν := by
    have b := selected_shell_log_action_bm hβ R U Um
    obtain ⟨C,cap⟩ := b.2
    have Eb : BM (fun z => Real.exp (-A z)) :=
      ⟨Am.neg.exp,Real.exp C,fun z => (abs_of_nonneg (Real.exp_nonneg _)).trans_le
        (Real.exp_le_exp.mpr ((neg_le_abs _).trans (cap z)))⟩
    exact finite_bounded_measurable_integrable (Eb.mul fb)
  have point (z) : f z+Real.exp (-A z)*f z = 2*p z := by
    rw [show f z+Real.exp (-A z)*f z = f z*(1+Real.exp (-A z)) by ring]
    exact contour_loss_times_two_densities (A z)
  have eq : (∫ z,p z ∂ν) = ∫ z,f z ∂ν := by
    have h := integral_congr_ae (μ := ν) (Eventually.of_forall point)
    rw [integral_add fi rfi,integral_const_mul,mf] at h
    linarith only [h]
  have overlap := finite_measure_likelihood_common ν (ν.map T) r rM norm
  rw [overlap,Measure.real,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have value : (fun z => min 1 (r z)) = fun z => ENNReal.ofReal (p z) := by
    funext z
    rw [ENNReal.ofReal_min,ENNReal.ofReal_one]
  rw [value,← ofReal_integral_eq_lintegral_ofReal pi (Eventually.of_forall p0),
    ENNReal.toReal_ofReal (integral_nonneg p0),eq]
  change (∫ z,f z ∂μ.withDensity (fun z => ENNReal.ofReal (W z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul WB.1.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (w0 _),smul_eq_mul,f,A]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem native_pair_history_weight_product
    (β : ℝ) (p : WilsonSlicePair a n) (q₁ q₂ : Fin N → Leaf SUtwo a n) :
    wilsonHistoryDensity (wilsonDirectPairRow β) p (fun j => (q₁ j,q₂ j)) =
      (wilsonHistoryDensity (temporalRow β) p.1 q₁)*
        (wilsonHistoryDensity (temporalRow β) p.2 q₂) := by
  unfold wilsonHistoryDensity wilsonDirectPairRow
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have same (j : Fin (N+1)) :
      Fin.cons (α := fun _ => WilsonSlicePair a n) p (fun j => (q₁ j,q₂ j)) j =
        (Fin.cons (α := fun _ => Leaf SUtwo a n) p.1 q₁ j,
          Fin.cons (α := fun _ => Leaf SUtwo a n) p.2 q₂ j) := by
    induction j using Fin.cases <;> rfl
  rw [same,same]

/-- The survivor-conditioned pair law has the original product of
the two native one-link laws at fresh spaced dates. The survivor
depends on the frozen history only and cancels in the normalization. -/
theorem native_fresh_survivor_fibre_is_product
    {β : ℝ} (hβ : 0 ≤ β) (H B : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (k : ℕ)
    (z : PairedHistory N a n) (P : Finset (Fin N)) (e : P → Tile a n)
    (fresh : ∀ j : P, (j.val.succ,e j) ∉ H ∪ pinnedContourLayers B k)
    (space : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → i.val+1 < j.val ∨ j.val+1 < i.val)
    (survives : 0 < nativeRepairSurvivor β H B U (fun _ => 1) k z) :
    let update (q : Fin N → Leaf SUtwo a n) (x : P → SUtwo.El) (j : Fin N) :=
      if h : j ∈ P then Function.update (q j) (e ⟨j,h⟩) (x ⟨j,h⟩) else q j
    let q₁ (j : Fin N) := (z.2 j).1
    let q₂ (j : Fin N) := (z.2 j).2
    let μ := Measure.pi (fun _ : P => SUtwo.probHaar)
    let history (x : (P → SUtwo.El) × (P → SUtwo.El)) : PairedHistory N a n :=
      (z.1,fun j => (update q₁ x.1 j,update q₂ x.2 j))
    let D (x : (P → SUtwo.El) × (P → SUtwo.El)) :=
      nativeRepairSurvivor β H B U (fun _ => 1) k (history x)*
        wilsonHistoryDensity (wilsonDirectPairRow β) z.1 (history x).2
    ∀ x, D x/(∫ y,D y ∂μ.prod μ) =
      (∏ j : P,middleLinkFrameDensity β z.1.1 q₁ j.val (e j) 1 1 (x.1 j))*
      (∏ j : P,middleLinkFrameDensity β z.1.2 q₂ j.val (e j) 1 1 (x.2 j)) := by
  classical
  intro update q₁ q₂ μ history D x
  let Weight := nativeRepairSurvivor β H B U (fun _ => 1) k
  let d₁ (u : P → SUtwo.El) := wilsonHistoryDensity (temporalRow β) z.1.1 (update q₁ u)
  let d₂ (u : P → SUtwo.El) := wilsonHistoryDensity (temporalRow β) z.1.2 (update q₂ u)
  have reads (u : (P → SUtwo.El) × (P → SUtwo.El)) (l : PinnedLink N a n)
      (hl : l ∈ H ∪ pinnedContourLayers B k) :
      pinnedHistoryLink (history u).1 (history u).2 l = pinnedHistoryLink z.1 z.2 l := by
    rcases l with ⟨t,tile⟩
    induction t using Fin.cases with
    | zero => rfl
    | succ j =>
      change (update q₁ u.1 j tile,update q₂ u.2 j tile) = (q₁ j tile,q₂ j tile)
      by_cases h : j ∈ P
      · have off : tile ≠ e ⟨j,h⟩ := fun eq => fresh ⟨j,h⟩ (eq ▸ hl)
        simp [update,h,Function.update_of_ne off]
      · simp [update,h]
  have active (u : (P → SUtwo.El) × (P → SUtwo.El)) : Weight (history u) = Weight z :=
    native_repair_survivor_congr_on_held β H B U (fun _ => 1) k (history u) z rfl (reads u)
  have point (u : (P → SUtwo.El) × (P → SUtwo.El)) :
      D u = Weight z*(d₁ u.1*d₂ u.2) := by
    change Weight (history u)*wilsonHistoryDensity (wilsonDirectPairRow β) z.1
      (fun j => (update q₁ u.1 j,update q₂ u.2 j)) = _
    rw [active,native_pair_history_weight_product]
  have mass : (∫ u,D u ∂μ.prod μ) =
      Weight z*((∫ u,d₁ u ∂μ)*(∫ u,d₂ u ∂μ)) := by
    simp_rw [point]
    rw [integral_const_mul]
    exact congrArg (Weight z*·) (integral_prod_mul (μ := μ) (ν := μ) d₁ d₂)
  rw [point,mass,mul_div_mul_left _ _ survives.ne',mul_div_mul_comm]
  rw [wilson_spaced_native_fibre_is_product hβ z.1.1 q₁ P e space x.1,
    wilson_spaced_native_fibre_is_product hβ z.1.2 q₂ P e space x.2]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin MeasureTheory Filter
open scoped BigOperators Quaternion ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private def recordedPairHistory (f : PinnedLink N a n → WilsonPairedLink) : PairedHistory N a n :=
  ((fun e => (f (0,e)).1,fun e => (f (0,e)).2),
    fun j => (fun e => (f (j.succ,e)).1,fun e => (f (j.succ,e)).2))

private theorem recorded_pair_history_read (f : PinnedLink N a n → WilsonPairedLink)
    (v : PinnedLink N a n) :
    let z := recordedPairHistory f
    pinnedHistoryLink z.1 z.2 v = f v := by
  rcases v with ⟨j,e⟩
  induction j using Fin.cases <;> rfl

private theorem temporal_face_unique_through_two_times (j : Fin N) (e : Tile a n)
    (i : PinnedInteraction N a n)
    (h₀ : (j.castSucc,e) ∈ pinnedInteractionSupport i)
    (h₁ : (j.succ,e) ∈ pinnedInteractionSupport i) :
    i = .inr (j,.inl e) := by
  classical
  have distinct : j.castSucc ≠ j.succ := by
    intro eq
    have v := congrArg Fin.val eq
    simp only [Fin.val_castSucc,Fin.val_succ] at v
    omega
  cases i with
  | inl u =>
    unfold pinnedInteractionSupport at h₀ h₁
    obtain ⟨x,_,ex⟩ := Finset.mem_image.mp h₀
    obtain ⟨y,_,ey⟩ := Finset.mem_image.mp h₁
    exact (distinct ((congrArg Prod.fst ex).symm.trans (congrArg Prod.fst ey))).elim
  | inr tag =>
    rcases tag with ⟨k,leaf⟩
    cases leaf with
    | inl l =>
      simp only [pinnedInteractionSupport,Finset.mem_insert,Finset.mem_singleton] at h₀ h₁
      have order (eq : (j.castSucc,e) = (k.castSucc,l)) : j = k := by
        apply Fin.ext
        exact congrArg (fun v : PinnedLink N a n => v.1.val) eq
      rcases h₀ with h|h
      · have je := order h
        have ee : e = l := congrArg Prod.snd h
        subst k
        subst l
        rfl
      · rcases h₁ with eq|eq
        · have x := congrArg (fun v : PinnedLink N a n => v.1.val) h
          have y := congrArg (fun v : PinnedLink N a n => v.1.val) eq
          simp only [Fin.val_castSucc,Fin.val_succ] at x y
          omega
        · exact (distinct ((congrArg Prod.fst h).trans (congrArg Prod.fst eq).symm)).elim
    | inr sp =>
      rcases sp with f|f <;> unfold pinnedInteractionSupport at h₀ h₁
      all_goals
        obtain ⟨x,_,ex⟩ := Finset.mem_image.mp h₀
        obtain ⟨y,_,ey⟩ := Finset.mem_image.mp h₁
        exact (distinct ((congrArg Prod.fst ex).symm.trans (congrArg Prod.fst ey))).elim

/-- Detect the missing exterior data on the whole undivided action.
At any legal temporal straddler, a single unread exterior address
can alter the complete signed cut price by 4β while the native
history remains identical at every other address. -/
theorem exterior_temporal_link_changes_complete_cut_charge
    (β : ℝ) (R : Finset (PinnedLink N a n)) (j : Fin N) (e : Tile a n)
    (outside : (j.castSucc,e) ∉ R) (inside : (j.succ,e) ∈ R) :
    ∃ z w : PairedHistory N a n,
      (∀ v : PinnedLink N a n, v ≠ (j.castSucc,e) →
        pinnedHistoryLink z.1 z.2 v = pinnedHistoryLink w.1 w.2 v) ∧
      selectedShellLogAction β R (fun _ => 1) z = 0 ∧
      selectedShellLogAction β R (fun _ => 1) w = 4*β := by
  classical
  let v₀ : PinnedLink N a n := (j.castSucc,e)
  let v₁ : PinnedLink N a n := (j.succ,e)
  let i : PinnedInteraction N a n := .inr (j,.inl e)
  let g : WilsonPairedLink := (1,centralNegative)
  let z := recordedPairHistory (fun v => if v = v₁ then g else 1)
  let w := recordedPairHistory (fun v => if v = v₁ ∨ v = v₀ then g else 1)
  have ne : v₀ ≠ v₁ := by
    intro h
    have hc := congrArg (fun v : PinnedLink N a n => v.1.val) h
    simp [v₀,v₁,Fin.val_castSucc,Fin.val_succ] at hc
  have plain (v : PairedHistory N a n) :
      selectedShellLogAction β R (fun _ => 1) v = pinnedContourLogAction β v.1 v.2 R := by
    have repaint : repaintPairedHistory (1 : Thread SUtwo a n) v = v := by
      rcases v with ⟨p,q⟩
      have slice (x : WilsonSlicePair a n) : pinnedStripRepaintPair (1 : Thread SUtwo a n) x = x := by
        rcases x with ⟨x,y⟩
        simp [pinnedStripRepaintPair,repaint_one]
      exact Prod.ext (slice p) (funext fun j' => slice (q j'))
    unfold selectedShellLogAction
    simp only [inv_one,repaint]
  refine ⟨z,w,fun v hv => ?_,?_ ,?_⟩
  · change v ≠ v₀ at hv
    simp [z,w,recorded_pair_history_read,hv]
  · let H := (Finset.univ : Finset (PinnedLink N a n)) \ {v₁}
    have matchH (v) (hv : v ∈ H) : (pinnedHistoryLink z.1 z.2 v).1 = (pinnedHistoryLink z.1 z.2 v).2 := by
      have h : v ≠ v₁ := by simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp hv).2
      simp [z,recorded_pair_history_read,h]
    have empty : pinnedCutInteractionsOffMatches H R = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨_,_,x,hx,off⟩ := Finset.mem_filter.mp hr
      have eq : x = v₁ := by
        have nx := (Finset.mem_sdiff.mp hx).2
        by_contra! neq
        exact nx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa using neq⟩)
      exact off (eq ▸ inside)
    rw [plain,pinned_contour_log_action_eq_off_match_sum β z.1 z.2 H R matchH,empty,Finset.sum_empty]
  · let H := (Finset.univ : Finset (PinnedLink N a n)) \ {v₀,v₁}
    have matchH (v) (hv : v ∈ H) : (pinnedHistoryLink w.1 w.2 v).1 = (pinnedHistoryLink w.1 w.2 v).2 := by
      have h : ¬ (v = v₁ ∨ v = v₀) := by
        simpa [Finset.mem_insert,or_comm] using (Finset.mem_sdiff.mp hv).2
      simp [w,recorded_pair_history_read,h]
    have single : pinnedCutInteractionsOffMatches H R = {i} := by
      ext r
      constructor
      · intro hr
        obtain ⟨_,⟨x,hx,on⟩,y,hy,off⟩ := Finset.mem_filter.mp hr
        have candidates (v) (hv : v ∈ pinnedUnmatchedSupport H r) : v = v₀ ∨ v = v₁ := by
          have h := (Finset.mem_sdiff.mp hv).2
          by_contra! bad
          exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [bad.1,bad.2]⟩)
        have v0off : v₀ ∉ R := outside
        have eqx : x = v₁ := (candidates x hx).resolve_left (fun h => v0off (h ▸ on))
        have eqy : y = v₀ := (candidates y hy).resolve_right (fun h => off (h ▸ inside))
        apply Finset.mem_singleton.mpr
        have yh : v₀ ∈ pinnedInteractionSupport r := eqy ▸ (Finset.mem_sdiff.mp hy).1
        have xh : v₁ ∈ pinnedInteractionSupport r := eqx ▸ (Finset.mem_sdiff.mp hx).1
        exact temporal_face_unique_through_two_times j e r yh xh
      · intro hr
        rw [Finset.mem_singleton.mp hr]
        have x : v₁ ∈ pinnedUnmatchedSupport H i := by
          exact Finset.mem_sdiff.mpr ⟨by simp [v₁,i,pinnedInteractionSupport],by simp [H]⟩
        have y : v₀ ∈ pinnedUnmatchedSupport H i := by
          exact Finset.mem_sdiff.mpr ⟨by simp [v₀,i,pinnedInteractionSupport],by simp [H]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨v₁,x,inside⟩,v₀,y,outside⟩
    rw [plain,pinned_contour_log_action_eq_off_match_sum β w.1 w.2 H R matchH,single,Finset.sum_singleton]
    have cross : ((j.castSucc,e) ∈ R ↔ (j.succ,e) ∉ R) :=
      ⟨fun p => (outside p).elim,fun p => (p inside).elim⟩
    unfold i
    rw [pinned_temporal_log_charge_of_crossing β w.1 w.2 R j e cross,
      pinned_plaquette_crossing_inner]
    change β*inner ℝ ((Orient.lift (pinnedHistoryLink w.1 w.2 v₀).1 : ℍ[ℝ]) -
      Orient.lift (pinnedHistoryLink w.1 w.2 v₀).2)
      ((Orient.lift (pinnedHistoryLink w.1 w.2 v₁).1 : ℍ[ℝ]) -
      Orient.lift (pinnedHistoryLink w.1 w.2 v₁).2) = _
    have read₀ : pinnedHistoryLink w.1 w.2 v₀ = g := by simp [w,recorded_pair_history_read]
    have read₁ : pinnedHistoryLink w.1 w.2 v₁ = g := by simp [w,recorded_pair_history_read]
    rw [read₀,read₁]
    simp only [g,Orient.lift_one,lift_centralNegative]
    have num : inner ℝ ((1:ℍ[ℝ])-(-1)) (1-(-1)) = 4 := by
      rw [Quaternion.inner_def]
      norm_num [Quaternion.re_mul]
      rfl
    rw [num,mul_comm]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Conditioning on the complete held record introduces no exchange
debit. The two weighted laws have exactly the same held marginal. -/
theorem native_selected_cut_held_marginal_eq
    {β : ℝ} (hβ : 0 ≤ β) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (safe : ∀ e : Tile a n, (0,e) ∉ R) (ν : Measure (PairedHistory N a n)) :
    let held (z : PairedHistory N a n) := ((joinStationaryShell R).symm z).1
    (ν.map (exchangeSelectedShell R U)).map held = ν.map held := by
  intro held
  have m : Measurable held := (joinStationaryShell R).symm.measurable.fst
  rw [Measure.map_map m (exchange_selected_shell_preserving hβ R U Um).measurable]
  apply congrArg (Measure.map · ν)
  funext z
  change held (exchangeSelectedShell R U z) = held z
  funext v
  unfold held
  rw [shell_coordinate_read,shell_coordinate_read]
  exact exchange_selected_shell_fixes_interior R U safe z _ v.2

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped BigOperators ENNReal

noncomputable section

/-- Absorption on a full product of native draws is governed by the
product of the local affinities. This is the common mass of the
whole recorded product, with its original conditional normalization. -/
theorem wilson_native_product_common_affinity {ι : Type*} [Fintype ι]
    (p q : ι → SUtwo.El → ℝ)
    (pb : ∀ j, BM (p j)) (qb : ∀ j, BM (q j))
    (p0 : ∀ j u, 0 ≤ p j u) (q0 : ∀ j u, 0 ≤ q j u)
    (p1 : ∀ j, (∫ u,p j u ∂SUtwo.probHaar) = 1)
    (q1 : ∀ j, (∫ u,q j u ∂SUtwo.probHaar) = 1) :
    let base := Measure.pi (fun _ : ι => SUtwo.probHaar)
    let P (x : ι → SUtwo.El) := ∏ j,p j (x j)
    let Q (x : ι → SUtwo.El) := ∏ j,q j (x j)
    let A := ∏ j,∫ u,Real.sqrt (p j u*q j u) ∂SUtwo.probHaar
    A^2/2 ≤ (∫ x,min (P x) (Q x) ∂base) ∧ (∫ x,min (P x) (Q x) ∂base) ≤ A := by
  classical
  intro base P Q A
  let c (x : ι → SUtwo.El) := Real.sqrt (P x*Q x)
  have bmProd (d : ι → SUtwo.El → ℝ) (db : ∀ j, BM (d j)) :
      BM (fun x : ι → SUtwo.El => ∏ j,d j (x j)) := by
    choose C cap using fun j => (db j).2
    refine ⟨Finset.measurable_prod _ (fun j _ => (db j).1.comp (measurable_pi_apply j)),
      ∏ j,C j,fun x => ?_⟩
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => cap j (x j))
  have bP : BM P := bmProd p pb
  have bQ : BM Q := bmProd q qb
  have P0 (x : ι → SUtwo.El) : 0 ≤ P x := Finset.prod_nonneg (fun j _ => p0 j (x j))
  have Q0 (x : ι → SUtwo.El) : 0 ≤ Q x := Finset.prod_nonneg (fun j _ => q0 j (x j))
  have cB : BM c := by
    obtain ⟨K,hK⟩ := (bP.mul bQ).2
    refine ⟨(bP.1.mul bQ.1).sqrt,Real.sqrt K,fun x => ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hK x))
  have exactA : (∫ x,c x ∂base) = A := by
    have one (x : ι → SUtwo.El) : c x = ∏ j,Real.sqrt (p j (x j)*q j (x j)) := by
      unfold c P Q
      rw [← Finset.prod_mul_distrib,Real.sqrt_prod _ (fun j _ => mul_nonneg (p0 j _) (q0 j _))]
    simp_rw [one]
    exact integral_fintype_prod_eq_prod (fun j u => Real.sqrt (p j u*q j u))
  have P1 : (∫ x,P x ∂base) = 1 := by
    unfold P base
    rw [integral_fintype_prod_eq_prod p]
    simp [p1]
  have Q1 : (∫ x,Q x ∂base) = 1 := by
    unfold Q base
    rw [integral_fintype_prod_eq_prod q]
    simp [q1]
  have point (x : ι → SUtwo.El) : min (P x) (Q x) ≤ c x := by
    rcases le_total (P x) (Q x) with l|l
    · rw [min_eq_left l,← Real.sqrt_sq (P0 x)]
      exact Real.sqrt_le_sqrt (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left l (P0 x))
    · rw [min_eq_right l,← Real.sqrt_sq (Q0 x)]
      exact Real.sqrt_le_sqrt (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right l (Q0 x))
  refine ⟨?_,(integral_mono (bP.int.inf bQ.int) cB.int point).trans_eq exactA⟩
  have A0 : 0 ≤ A := exactA ▸ integral_nonneg (fun _ => Real.sqrt_nonneg _)
  rcases A0.eq_or_lt with zero|pos
  · rw [← zero]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
    exact integral_nonneg (fun x => le_min (P0 x) (Q0 x))
  · simpa only [mul_one] using common_mass_of_affinity P Q pos P0 Q0 bP.int bQ.int cB.int P1 Q1
      (le_of_eq (by rw [mul_one,exactA]))

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped BigOperators ENNReal

noncomputable section

/-- Absolute common mass of the complete normalized product from a
bound on its total native log-affinity loss. This is a full product
estimate, so it retains each exterior draw's physical price. -/
theorem wilson_native_product_common_floor_of_log_loss {ι : Type*} [Fintype ι]
    (p q : ι → SUtwo.El → ℝ)
    (pb : ∀ j, BM (p j)) (qb : ∀ j, BM (q j))
    (p0 : ∀ j u, 0 ≤ p j u) (q0 : ∀ j u, 0 ≤ q j u)
    (p1 : ∀ j, (∫ u,p j u ∂SUtwo.probHaar) = 1)
    (q1 : ∀ j, (∫ u,q j u ∂SUtwo.probHaar) = 1)
    (C : ℝ) :
    let base := Measure.pi (fun _ : ι => SUtwo.probHaar)
    let a (j : ι) := ∫ u,Real.sqrt (p j u*q j u) ∂SUtwo.probHaar
    (∀ j, 0 < a j) → (∑ j,-Real.log (a j)) ≤ C →
    (Real.exp (-2*C)/2) ≤ ∫ x,
      min (∏ j,p j (x j)) (∏ j,q j (x j)) ∂base := by
  intro base a pos paid
  have eq : (∏ j,a j) = Real.exp (∑ j,Real.log (a j)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun j _ => (Real.exp_log (pos j)).symm)
  have lo : Real.exp (-C) ≤ ∏ j,a j := by
    rw [eq]
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_neg_distrib] at paid
    linarith only [paid]
  have floor := (wilson_native_product_common_affinity p q pb qb p0 q0 p1 q1).1
  have order : Real.exp (-2*C)/2 ≤ (∏ j,a j)^2/2 := by
    have bound := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_nonneg _) lo 2) (by norm_num : (0:ℝ) ≤ 2)
    rw [show Real.exp (-C)^2 = Real.exp (-2*C) by
      rw [pow_two,← Real.exp_add]; congr 1; ring] at bound
    exact bound
  exact order.trans floor

end
end Foundations.Substitutions.WilsonTick
