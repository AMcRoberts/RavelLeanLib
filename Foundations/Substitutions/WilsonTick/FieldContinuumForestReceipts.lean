import Foundations.Substitutions.WilsonTick.FieldContinuumRailForest
import Foundations.Substitutions.WilsonTick.FieldContinuumForestConnection

/-! Price the off-tree contour expense with a single load on actual
stationary Wilson plaquettes. The integer chart covers the full
collar. Off-chart returns keep their own chronological receipts. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators Quaternion

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ} {B : Finset (PinnedLink N a n)}

local instance (R : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

private def heldReceiptAddress (v : {l // wilsonShellInterior B l}) : PinnedLink N a n :=
  (v.1.1.succ,v.1.2)

private theorem held_receipt_address_injective :
    Function.Injective (heldReceiptAddress (B := B)) := by
  intro v w h
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.succ_inj.mp (congrArg Prod.fst h)
  · exact congrArg (fun x : PinnedLink N a n => x.2) h

private def HeldShellForest.terminalPaidInteractions (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (j : ℕ) : Finset (PinnedInteraction N a n) :=
  pinnedCutInteractionsOffMatches F.frameSupport (pinnedContourLayers (E \ F.frameSupport) j)

/-- Return members are kept at their actual occurrence addresses.
A repeated member contributes to every interaction paying it. -/
def HeldShellForest.terminalReceiptMembers (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (j : ℕ) : Finset {l // wilsonShellInterior B l} := by
  classical
  exact Finset.univ.filter (fun v => ∃ i ∈ F.terminalPaidInteractions E j,
    heldReceiptAddress v ∈ pinnedInteractionSupport i)

/-- Each paid plaquette's incidence is charged to the physical
member. Tree addresses have zero charge in the common frame. -/
def HeldShellForest.terminalReceiptWeight (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (j : ℕ) (v : {l // wilsonShellInterior B l}) : ℝ := by
  classical
  let x := heldReceiptAddress v
  exact if x ∈ F.frameSupport then 0 else
    (3/2:ℝ)*(((F.terminalPaidInteractions E j).filter
      (fun i => x ∈ pinnedInteractionSupport i)).card : ℝ)

theorem HeldShellForest.terminalReceiptWeight_nonneg (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (j : ℕ) (v : {l // wilsonShellInterior B l}) :
    0 ≤ F.terminalReceiptWeight E j v := by
  unfold HeldShellForest.terminalReceiptWeight
  dsimp only
  split_ifs <;> positivity

private theorem HeldShellForest.terminal_receipt_members_image (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (j : ℕ)
    (i : PinnedInteraction N a n) (hi : i ∈ F.terminalPaidInteractions E j)
    (actual : ∀ v ∈ pinnedInteractionSupport i, v ∈ B ∧ v.1 ≠ 0) :
    ((F.terminalReceiptMembers E j).filter (fun v => heldReceiptAddress v ∈ pinnedInteractionSupport i)).image
      heldReceiptAddress = pinnedInteractionSupport i := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hx).2
  · intro h
    obtain ⟨inside,free⟩ := actual v h
    rcases v with ⟨t,e⟩
    rcases Fin.eq_zero_or_eq_succ t with h0|⟨j',hj'⟩
    · exact (free h0).elim
    · subst t
      let x : {l // wilsonShellInterior B l} := ⟨(j',e),inside⟩
      refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨?_ ,h⟩,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,h⟩

set_option maxHeartbeats 1000000 in
/-- The expense of the actual collar is bounded by the chronologically
labelled sum of squared based returns with its true incidence load. -/
theorem HeldShellForest.terminal_pair_expense_le_return_receipt_weight
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) (j : ℕ)
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (actual : ∀ i ∈ F.terminalPaidInteractions E j,
      ∀ v ∈ pinnedInteractionSupport i, v ∈ B ∧ v.1 ≠ 0)
    (w : PairedHistory N a n) :
    F.terminalPairExpense E β j w ≤ β*
      ∑ v ∈ F.terminalReceiptMembers E j, F.terminalReceiptWeight E j v*heldBasedChordSq F v w := by
  classical
  let z := F.frameHistories w
  let H := F.frameSupport
  let d := pinnedOffMatchesChord z.1 z.2 H
  let cut := F.terminalPaidInteractions E j
  let members := F.terminalReceiptMembers E j
  have source (i : PinnedInteraction N a n) (hi : i ∈ cut) :
      (∑ v ∈ pinnedInteractionSupport i,d v^2) =
        ∑ v ∈ members, if heldReceiptAddress v ∈ pinnedInteractionSupport i then
          d (heldReceiptAddress v)^2 else 0 := by
    have image := F.terminal_receipt_members_image E j i hi (actual i hi)
    calc
      _ = ∑ v ∈ (members.filter (fun v => heldReceiptAddress v ∈ pinnedInteractionSupport i)).image
          heldReceiptAddress, d v^2 := by rw [image]
      _ = _ := by
        rw [Finset.sum_image (fun _ _ _ _ h => held_receipt_address_injective h),Finset.sum_filter]
  unfold HeldShellForest.terminalPairExpense
  calc
    _ ≤ ∑ i ∈ cut, (3*β/2)*(∑ v ∈ pinnedInteractionSupport i,d v^2) :=
      Finset.sum_le_sum (fun i _ => pinned_off_matches_pair_charge_le_squared_members hβ hn _ _ _ i)
    _ = ∑ i ∈ cut, (3*β/2)*(∑ v ∈ members, if heldReceiptAddress v ∈ pinnedInteractionSupport i then
          d (heldReceiptAddress v)^2 else 0) :=
      Finset.sum_congr rfl (fun i hi => congrArg ((3*β/2)*·) (source i hi))
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      let x := heldReceiptAddress v
      have count :
          (∑ i ∈ cut, (3*β/2)*(if x ∈ pinnedInteractionSupport i then d x^2 else 0)) =
            (((cut.filter (fun i => x ∈ pinnedInteractionSupport i)).card : ℝ))*
              ((3*β/2)*d x^2) := by
        simp_rw [mul_ite,mul_zero,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      change (∑ i ∈ cut, (3*β/2)*(if x ∈ pinnedInteractionSupport i then d x^2 else 0)) =
        β*(F.terminalReceiptWeight E j v*heldBasedChordSq F v w)
      rw [count]
      have eq : pinnedExchangeChord z.1 z.2 x ^ 2 = heldBasedChordSq F v w := by
        have p := F.frame_support_chord_eq_based w v
        dsimp only at p
        change pinnedExchangeChord z.1 z.2 x = _ at p
        rw [p]
        rfl
      by_cases hv : x ∈ H
      · simp [d,pinnedOffMatchesChord,hv,H,x,HeldShellForest.terminalReceiptWeight]
      · have same : d x ^ 2 = heldBasedChordSq F v w := by
          simpa only [d,pinnedOffMatchesChord,if_neg hv] using eq
        rw [same]
        unfold HeldShellForest.terminalReceiptWeight
        rw [if_neg hv]
        ring

/-- The exact sum of squared receipt lengths for one candidate
anchor slice. The weight preserves the actual collar incidences. -/
def HeldShellForest.terminalAnchorDemand (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (j : ℕ) (s : Fin N) : ℝ :=
  ∑ v ∈ F.terminalReceiptMembers E j,
    4*F.terminalReceiptWeight E j v*((F.memberReceipts s.castSucc v.1).length:ℝ)^2

/-- Choose an anchor at which the actual incidence-weighted receipt
load is least. The choice uses addresses alone. -/
def HeldShellForest.optimalTerminalAnchor (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (N0 : 0 < N) (j : ℕ) : Fin N :=
  (Finset.exists_min_image (Finset.univ : Finset (Fin N)) (F.terminalAnchorDemand E j)
    ⟨⟨0,N0⟩,Finset.mem_univ _⟩).choose

theorem HeldShellForest.optimal_terminal_anchor_minimizes (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (N0 : 0 < N) (j : ℕ) (s : Fin N) :
    F.terminalAnchorDemand E j (F.optimalTerminalAnchor E N0 j) ≤ F.terminalAnchorDemand E j s :=
  (Finset.exists_min_image (Finset.univ : Finset (Fin N)) (F.terminalAnchorDemand E j)
    ⟨⟨0,N0⟩,Finset.mem_univ _⟩).choose_spec.2 s (Finset.mem_univ _)

/-- Count every use of every ordinary Wilson plaquette in the
closed-return payment, across all selected collars. -/
def HeldShellForest.terminalReceiptLoad (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (M : ℕ) (anchor : ℕ → Fin N) : HeldReturnReceipt N a n → ℝ :=
  heldReturnReceiptLoad (Finset.range M) (fun _ => B) (fun _ => F) (fun j => (anchor j).castSucc)
    (F.terminalReceiptMembers E) (F.terminalReceiptWeight E)

theorem HeldShellForest.terminal_receipt_load_sum (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (M : ℕ) (s : ℕ → Fin N) :
    (∑ r,F.terminalReceiptLoad E M s r) =
      ∑ j ∈ Finset.range M,F.terminalAnchorDemand E j (s j) :=
  held_return_receipt_load_sum (Finset.range M) (fun _ => B) (fun _ => F)
    (fun j => (s j).castSucc) (F.terminalReceiptMembers E) (F.terminalReceiptWeight E)

theorem HeldShellForest.terminal_optimal_receipt_load_le (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (M : ℕ) (N0 : 0 < N) (s : ℕ → Fin N) :
    (∑ r,F.terminalReceiptLoad E M (F.optimalTerminalAnchor E N0) r) ≤
      ∑ r,F.terminalReceiptLoad E M s r := by
  rw [F.terminal_receipt_load_sum,F.terminal_receipt_load_sum]
  exact Finset.sum_le_sum (fun j _ => F.optimal_terminal_anchor_minimizes E N0 j (s j))

/-- The complete charge of the actual off-tree returns is paid by
the original time-labelled Wilson plaquette energy. -/
theorem HeldShellForest.terminal_pair_bill_le_native_energy (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (M : ℕ) (s : ℕ → Fin N) (hn : 2 ≤ n.val)
    (origin : Row a n) (nowrap : ∀ v ∈ B, ∀ i : Flat a, (v.2.1 i-origin i).val+1 < n.val)
    (covers : ∀ j < M, ∀ i ∈ F.terminalPaidInteractions E j,
      ∀ v ∈ pinnedInteractionSupport i, v ∈ B ∧ v.1 ≠ 0 ∧
        F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    {β : ℝ} (hβ : 0 ≤ β) (w : PairedHistory N a n) :
    let load := F.terminalReceiptLoad E M s
    (∑ j ∈ Finset.range M,F.terminalPairExpense E β j w) ≤
      β*(∑ r,load r*heldReturnReceiptPrice w.1 w.2 r) := by
  intro load
  let proj := F.terminalReceiptMembers E
  let coeff := F.terminalReceiptWeight E
  have root (j : ℕ) (hj : j ∈ Finset.range M) (v : {l // wilsonShellInterior B l})
      (hv : v ∈ proj j) : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2) := by
    unfold proj HeldShellForest.terminalReceiptMembers at hv
    obtain ⟨i,hi,h⟩ := (Finset.mem_filter.mp hv).2
    exact (covers j (Finset.mem_range.mp hj) i hi _ h).2.2
  have chord (j : ℕ) (hj : j ∈ Finset.range M) (v : {l // wilsonShellInterior B l})
      (hv : v ∈ proj j) :
      (F.returnExcess w.1 w.2 (s j).castSucc v)^2 = heldBasedChordSq F v w := by
    have zero := F.spatial_cycle_zero_displacement_of_chart origin hn
      (fun v hv => nowrap _ (F.held v hv) _) v.1 (root j hj v hv) (nowrap _ v.2 _)
    rw [F.returnExcess_eq_chord_of_zero_displacement w.1 w.2 (s j).castSucc v zero]
    unfold heldBasedChordSq
    have same : (fun u : {l // wilsonShellInterior B l} =>
        pinnedHistoryLink w.1 w.2 (u.1.1.succ,u.1.2)) = ((joinStationaryShell B).symm w).1 :=
      funext fun u => (shell_coordinate_read B w u).symm
    rw [same]
  have paid := held_return_family_excess_le_receipt_load (Finset.range M)
    (fun _ => B) (fun _ => F) (fun j => (s j).castSucc) proj coeff
    (fun j _ v _ => F.terminalReceiptWeight_nonneg E j v) root w.1 w.2
  have eq : (∑ j ∈ Finset.range M,∑ v ∈ proj j,
      coeff j v*(F.returnExcess w.1 w.2 (s j).castSucc v)^2) =
      ∑ j ∈ Finset.range M,∑ v ∈ proj j,coeff j v*heldBasedChordSq F v w :=
    Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun v hv => by rw [chord j hj v hv]))
  change _ ≤ ∑ r,load r*heldReturnReceiptPrice w.1 w.2 r at paid
  rw [eq] at paid
  calc
    _ ≤ ∑ j ∈ Finset.range M,β*(∑ v ∈ proj j,coeff j v*heldBasedChordSq F v w) :=
      Finset.sum_le_sum (fun j hj => F.terminal_pair_expense_le_return_receipt_weight E j hn
        hβ (fun i hi v hv =>
          let h := covers j (Finset.mem_range.mp hj) i hi v hv
          ⟨h.1,h.2.1⟩) w)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left paid hβ


/-- Turn an actual expense bound on the stationary law into the
contour decay estimate, with a selectable tail threshold. -/
theorem HeldShellForest.exp_terminal_contour_score_integral_le_paid_expense
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) (M : ℕ) (M0 : 0 < M)
    (vacuum : ∀ j < M, (Sum.inl () : PinnedInteraction N a n) ∉ F.terminalPaidInteractions E j)
    {β : ℝ} (β0 : 0 ≤ β) (energy : PairedHistory N a n → ℝ) (eb : BM energy)
    (e0 : ∀ w, 0 ≤ energy w) (cost cap : ℝ) (cap0 : 0 < cap)
    (paid : ∀ w, ∑ j ∈ Finset.range M,F.terminalPairExpense E β j w ≤ energy w)
    (mean : (∫ w,energy w ∂wilsonStationaryPairPathLaw β N) ≤ cost) :
    let scoreFloor := (M:ℝ)*Real.exp (-(cap/(M:ℝ)))
    (∫ w,Real.exp (-F.terminalContourScore E β M w) ∂wilsonStationaryPairPathLaw β N) ≤
      Real.exp (-scoreFloor) + (1-Real.exp (-scoreFloor))*(cost/cap) := by
  intro scoreFloor
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let bad := {w | cap < energy w}
  have badM : MeasurableSet bad := measurableSet_lt measurable_const eb.1
  have badMass : μ.real bad ≤ cost/cap := by
    apply (le_div_iff₀ cap0).mpr
    rw [mul_comm]
    have mark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Eventually.of_forall e0) eb.int cap
    exact (mul_le_mul_of_nonneg_left (measureReal_mono
      (show bad ⊆ {w | cap ≤ energy w} from fun w hw => (show cap < energy w from hw).le)) cap0.le).trans
        (mark.trans mean)
  let V (w : PairedHistory N a n) := Real.exp (-F.terminalContourScore E β M w)
  have vb : BM V := F.bm_exp_terminal_contour_score E β0 M
  let c := Real.exp (-scoreFloor)
  have c1 : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by dsimp [scoreFloor]; positivity))
  have all (w : PairedHistory N a n) : V w ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pinned_off_matches_contour_score_nonneg β0 _ _ _ _ _))
  have good (w : PairedHistory N a n) (hw : w ∈ badᶜ) : V w ≤ c := by
    have bill := paid w
    have e : energy w ≤ cap := le_of_not_gt hw
    have Mpos : 0 < (M:ℝ) := by exact_mod_cast M0
    have maxMean := div_le_div_of_nonneg_right (bill.trans e) Mpos.le
    have scale := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg maxMean)) Mpos.le
    exact Real.exp_le_exp.mpr (neg_le_neg (scale.trans
      (F.terminal_score_ge_exp_mean_pair_expense E β0 M M0 vacuum w)))
  have ibad : (∫ w in bad,V w ∂μ) ≤ μ.real bad := by
    have h := setIntegral_mono_on (μ := μ) vb.int.integrableOn (integrable_const (1:ℝ)).integrableOn badM
      (fun w _ => all w)
    simpa [setIntegral_const] using h
  have igood : (∫ w in badᶜ,V w ∂μ) ≤ μ.real badᶜ*c := by
    have h := setIntegral_mono_on (μ := μ) vb.int.integrableOn (integrable_const c).integrableOn badM.compl good
    simpa [setIntegral_const,smul_eq_mul] using h
  change (∫ w,V w ∂μ) ≤ c+(1-c)*(cost/cap)
  rw [measureReal_compl (μ := μ) badM,probReal_univ] at igood
  rw [← integral_add_compl (μ := μ) badM vb.int]
  calc
    _ ≤ μ.real bad + (1-μ.real bad)*c := add_le_add ibad igood
    _ = c+(1-c)*μ.real bad := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left badMass (sub_nonneg.mpr c1))

/-- The original Wilson ensemble supplies an explicit tail bound
on the sum of the native off-tree costs. The cap is free to track
the chosen physical refinement scale. -/
theorem HeldShellForest.exp_terminal_contour_score_integral_le_receipt_load
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) (M : ℕ) (M0 : 0 < M)
    (s : ℕ → Fin N) (hn : 2 ≤ n.val) (origin : Row a n)
    (nowrap : ∀ v ∈ B, ∀ i : Flat a, (v.2.1 i-origin i).val+1 < n.val)
    (covers : ∀ j < M, ∀ i ∈ F.terminalPaidInteractions E j,
      ∀ v ∈ pinnedInteractionSupport i, v ∈ B ∧ v.1 ≠ 0 ∧
        F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (vacuum : ∀ j < M, (Sum.inl () : PinnedInteraction N a n) ∉ F.terminalPaidInteractions E j)
    {β : ℝ} (hβ : 1 ≤ β) (cap : ℝ) (cap0 : 0 < cap) :
    let load := F.terminalReceiptLoad E M s
    let scoreFloor := (M:ℝ)*Real.exp (-(cap/(M:ℝ)))
    (∫ w,Real.exp (-F.terminalContourScore E β M w) ∂wilsonStationaryPairPathLaw β N) ≤
      Real.exp (-scoreFloor) + (1-Real.exp (-scoreFloor))*
        (8*wilsonVacuumLocalThermalConstant a*(∑ r,load r)/cap) := by
  intro load scoreFloor
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let energy (w : PairedHistory N a n) :=
    β*(∑ r,load r*heldReturnReceiptPrice w.1 w.2 r)
  have info := held_receipt_load_thermal_energy (Finset.range M)
    (fun _ => B) (fun _ => F) s (F.terminalReceiptMembers E) (F.terminalReceiptWeight E)
    (fun j _ v _ => F.terminalReceiptWeight_nonneg E j v) hn hβ
  change BM energy ∧ (∀ w, 0 ≤ energy w) ∧ (∀ r, 0 ≤ load r) ∧
    (∫ w,energy w ∂μ) ≤ 8*wilsonVacuumLocalThermalConstant a*(∑ r,load r) at info
  obtain ⟨eb,e0,_,mean⟩ := info
  exact F.exp_terminal_contour_score_integral_le_paid_expense E M M0 vacuum β0 energy eb e0
    _ cap cap0 (F.terminal_pair_bill_le_native_energy E M s hn origin nowrap covers β0) mean

set_option maxHeartbeats 1000000 in
/-- Pay the actual refined covariance by a single native plaquette
load on the original Wilson law. The number of contours can grow at
the physical clock scale, and their anchors minimize the receipt
demand before the paired field is sampled. -/
theorem pisot_refined_wilson_covariance_le_terminal_receipt_cost
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (b : Row a n) (hn : 2 ≤ n.val) (direction : Flat a)
    (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) :
    ∃ speed offset : ℝ, 0 < speed ∧ 0 ≤ offset ∧ ∀ u : Fin (N+1), ∃ K, ∀ m ≥ K,
      ∀ M : ℕ, 0 < M → (M:ℝ) < ((u.val:ℝ)*speed-offset)*lambda^m →
      ∃ (t : Cover) (limit : ℕ), ∀ (nf : Side) (Nf : ℕ), limit < nf.val → limit ≤ Nf →
        let E := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
        ∃ (K : HeldShellForest (pinnedContourLayers E M)) (N0 : 0 < Nf),
          let load := K.terminalReceiptLoad E M (K.optimalTerminalAnchor E N0)
          ∀ {β : ℝ}, 1 ≤ β → ∀ cap : ℝ, 0 < cap →
            let floor := (M:ℝ)*Real.exp (-(cap/(M:ℝ)))
            |refinedWilsonCovariance β sigma m t b nf Nf 0 u f g| ≤
              (Df*Dg)/2*(Real.exp (-floor)+(1-Real.exp (-floor))*
                (8*wilsonVacuumLocalThermalConstant a*(∑ r,load r)/cap)) := by
  obtain ⟨speed,offset,speed0,offset0,geometry⟩ :=
    pisot_refined_wilson_covariance_le_terminal_forest_score sigma pisot irreducible lengths b hn direction
      S D srcChart endChart f g fb gb Df0 Dg0 fosc gosc fLocal gLocal fInv gInv
  refine ⟨speed,offset,speed0,offset0,fun u => ?_⟩
  obtain ⟨K,depth⟩ := geometry u
  refine ⟨K,fun m hm M M0 hM => ?_⟩
  obtain ⟨t,B,placed⟩ := depth m hm M hM
  refine ⟨t,max B 2,fun nf Nf hn' hN => ?_⟩
  intro E
  obtain ⟨F,origin,_,nowrap,charged,noVac,cov⟩ := placed nf Nf (by omega) (by omega)
  have too := (le_max_right B 2).trans_lt hn'
  have fine : 2 ≤ nf.val := too.le
  have N0 : 0 < Nf := (Nat.zero_le (F.link 0).1.val).trans_lt (F.link 0).1.isLt
  refine ⟨F,N0,?_⟩
  intro load β hβ cap cap0
  have pay := F.exp_terminal_contour_score_integral_le_receipt_load E M M0
    (F.optimalTerminalAnchor E N0) fine origin nowrap charged noVac hβ cap cap0
  exact (cov (zero_le_one.trans hβ)).trans
    (mul_le_mul_of_nonneg_left pay (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))

private def temporalReceiptRail (e : Tile a n) (t k : ℕ) : PinnedLink N a n :=
  (⟨min (t+k) N,Nat.lt_succ_of_le (min_le_right _ _)⟩,e)

private theorem temporal_receipt_rail_clock (e : Tile a n) {t k : ℕ} (h : t+k ≤ N) :
    (temporalReceiptRail (N := N) e t k).1.val = t+k :=
  min_eq_left h

private theorem temporal_receipt_rail_interaction (e : Tile a n) {t k : ℕ} (h : t+k < N) :
    pinnedInteractionSupport (.inr (⟨t+k,h⟩,.inl e) : PinnedInteraction N a n) =
      {temporalReceiptRail e t k,temporalReceiptRail e t (k+1)} := by
  have first : (⟨t+k,h⟩ : Fin N).castSucc = (temporalReceiptRail (N := N) e t k).1 :=
    Fin.ext (temporal_receipt_rail_clock e h.le).symm
  have second : (⟨t+k,h⟩ : Fin N).succ = (temporalReceiptRail (N := N) e t (k+1)).1 := by
    apply Fin.ext
    change t+k+1 = _
    rw [temporal_receipt_rail_clock e (by omega)]
    omega
  change {((⟨t+k,h⟩ : Fin N).castSucc,e),((⟨t+k,h⟩ : Fin N).succ,e)} = _
  rw [first,second]
  all_goals rfl

private theorem temporal_receipt_rail_mem_layers (X : Finset (PinnedLink N a n))
    (v : PinnedLink N a n) (hv : v ∈ X) (j : ℕ) (room : v.1.val+j ≤ N) :
    temporalReceiptRail v.2 v.1.val j ∈ pinnedContourLayers X j := by
  classical
  induction j with
  | zero =>
    have start : temporalReceiptRail (N := N) v.2 v.1.val 0 = v := by
      apply Prod.ext
      · apply Fin.ext
        rw [temporal_receipt_rail_clock _ (by omega)]
        omega
      · rfl
    simpa only [start,pinnedContourLayers] using hv
  | succ j ih =>
    let i : PinnedInteraction N a n := .inr (⟨v.1.val+j,by omega⟩,.inl v.2)
    have support := temporal_receipt_rail_interaction (N := N) v.2 (t := v.1.val) (k := j) (by omega)
    change pinnedInteractionSupport i = _ at support
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by rw [support]; simp,
      temporalReceiptRail v.2 v.1.val j, by rw [support]; simp, ih (by omega)⟩

/-- Each spatial tile can occur at most once in a fixed directed
forest. Selecting it twice would give the same depth edge, or give
both directions of a strictly descending depth comparison. -/
private theorem HeldShellForest.receipts_cover_clock_difference (F : HeldShellForest B)
    (x : Row a n) (hx : F.depth x ≠ 0)
    (v : WilsonFreeHistoryLink N a n)
    (endp : x = v.2.1 ∨ x = forward a v.2.1 v.2.2) (s : Fin (N+1)) :
    ((F.link x).1.succ.val-v.1.succ.val)+(v.1.succ.val-(F.link x).1.succ.val) ≤
      (F.memberReceipts s v).length := by
  have len : (heldTemporalReceipts s ((F.link x).1.succ,(F.link x).2)).length ≤
      (F.pathReceipts s x).length := by
    rw [HeldShellForest.pathReceipts,dif_neg hx,List.length_append]
    exact Nat.le_add_left _ _
  unfold HeldShellForest.memberReceipts HeldShellForest.memberTemporalReceipts
  simp only [List.length_append,heldTemporalReceipts,List.length_ofFn] at len ⊢
  rcases endp with first|second
  · rw [← first]
    omega
  · rw [← second]
    omega

set_option maxHeartbeats 1600000 in
/-- At linearly many of the genuine time fronts a member must
replay a long path to a fixed forest parent. The receipt anchor
can be chosen separately for each member. -/
private theorem HeldShellForest.terminal_many_long_receipt_members
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) (M r : ℕ)
    (many : 4*r+3 ≤ M) (hn : 2 ≤ n.val)
    (late : ∀ v ∈ E, v.1.val+M ≤ N)
    (openCore : (E \ F.frameSupport).Nonempty)
    (covers : ∀ j < M, ∀ i ∈ F.terminalPaidInteractions E j,
      ∀ v ∈ pinnedInteractionSupport i, v ∈ B ∧ v.1 ≠ 0 ∧
        F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (s : ℕ → {v // wilsonShellInterior B v} → Fin N) :
    ∃ good : Finset ℕ, good ⊆ Finset.range M ∧ r-2 ≤ good.card ∧
      ∀ j ∈ good, ∃ v ∈ F.terminalReceiptMembers E j,
        (3/2:ℝ) ≤ F.terminalReceiptWeight E j v ∧ r ≤ (F.memberReceipts (s j v).castSucc v.1).length := by
  classical
  let H := F.frameSupport
  let core := E \ H
  obtain ⟨v,hv,maximal⟩ := Finset.exists_max_image core
    (fun w : PinnedLink N a n => w.1.val) openCore
  let t := v.1.val
  let e := v.2
  let rail k := temporalReceiptRail (N := N) e t k
  have room : t+M ≤ N := late v (Finset.mem_sdiff.mp hv).1
  let bad := (Finset.range M).filter (fun j => rail j ∈ H ∨ rail (j+1) ∈ H)
  let bad₀ := (Finset.range M).filter (fun j => rail j ∈ H)
  let bad₁ := (Finset.range M).filter (fun j => rail (j+1) ∈ H)
  have only (i j : ℕ) (hi : i ≤ M) (hj : j ≤ M) (h₁ : rail i ∈ H) (h₂ : rail j ∈ H) : i = j := by
    have eq := F.frameSupport_unique_time h₁ h₂ rfl
    have atTime := congrArg (fun u : PinnedLink N a n => u.1.val) eq
    dsimp only [rail] at atTime
    rw [temporal_receipt_rail_clock _ (by omega),temporal_receipt_rail_clock _ (by omega)] at atTime
    omega
  have cap₀ : bad₀.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj =>
    only i j (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have cap₁ : bad₁.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have e := only (i+1) (j+1) (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    omega
  have bcap : bad.card ≤ 2 := by
    have union : bad = bad₀ ∪ bad₁ := by
      ext j
      simp only [bad,bad₀,bad₁,Finset.mem_filter,Finset.mem_union]
      tauto
    rw [union]
    exact (Finset.card_union_le _ _).trans (by omega)
  have live (j : ℕ) (hj : j < M) (off : j ∉ bad) :
      ∃ i ∈ F.terminalPaidInteractions E j,rail (j+1) ∈ pinnedInteractionSupport i := by
    let i : PinnedInteraction N a n := .inr (⟨t+j,by omega⟩,.inl e)
    have support : pinnedInteractionSupport i = {rail j,rail (j+1)} :=
      temporal_receipt_rail_interaction e (by omega)
    have hl : rail j ∈ pinnedContourLayers core j :=
      temporal_receipt_rail_mem_layers core v hv j (by omega)
    have hr : rail (j+1) ∉ pinnedContourLayers core j := by
      intro h
      obtain ⟨x,hx,bound,_⟩ := pinned_contour_layers_time_witness core j (rail (j+1)) h
      have hm := maximal x hx
      change (temporalReceiptRail (N := N) e t (j+1)).1.val ≤ _ at bound
      rw [temporal_receipt_rail_clock e (by omega)] at bound
      omega
    have leftMem : rail j ∈ pinnedInteractionSupport i := by rw [support]; simp
    have rightMem : rail (j+1) ∈ pinnedInteractionSupport i := by rw [support]; simp
    have both (h : rail j ∈ H ∨ rail (j+1) ∈ H) : False :=
      off (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,h⟩)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨rail j,Finset.mem_sdiff.mpr
      ⟨leftMem,fun h => both (Or.inl h)⟩,hl⟩,⟨rail (j+1),Finset.mem_sdiff.mpr
      ⟨rightMem,fun h => both (Or.inr h)⟩,hr⟩⟩,rightMem⟩
  have someLive : ((Finset.range M) \ bad).Nonempty := by
    apply Finset.card_pos.mp
    have h := Finset.card_sdiff_add_card_inter (Finset.range M) bad
    have h₁ := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.range M) (s₂ := bad))
    rw [Finset.card_range] at h
    omega
  obtain ⟨j,hj⟩ := someLive
  obtain ⟨hj',notBad⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨i,hi,hr⟩ := live j (Finset.mem_range.mp hj') notBad
  have root : F.rootVertex e.1 = F.rootVertex (forward a e.1 e.2) :=
    (covers j (Finset.mem_range.mp hj') i hi _ hr).2.2
  have ne : e.1 ≠ forward a e.1 e.2 := by
    intro eq
    have h := congrFun eq e.2
    have e₁ : e.1 e.2 = e.1 e.2+(1:Per n) := by
      simpa [forward] using h
    have z : (1 : Per n) = 0 := by
      have he := add_left_cancel (e₁.symm.trans (add_zero _).symm)
      exact he
    have val := congrArg ZMod.val z
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1 < n.val),ZMod.val_zero] at val
    omega
  have endPt : ∃ x, F.depth x ≠ 0 ∧ (x = e.1 ∨ x = forward a e.1 e.2) := by
    by_cases he : F.depth e.1 = 0
    · have hv : F.depth (forward a e.1 e.2) ≠ 0 := by
        intro h
        apply ne
        rw [HeldShellForest.rootVertex,dif_pos he,HeldShellForest.rootVertex,dif_pos h] at root
        exact root
      exact ⟨_,hv,Or.inr rfl⟩
    · exact ⟨_,he,Or.inl rfl⟩
  obtain ⟨x,hx,endx⟩ := endPt
  let τ := (F.link x).1.succ.val
  let shift := if τ ≤ t+2*r+1 then 3*r+2 else 0
  let far := (Finset.range r).image (fun l => l+shift)
  let good := far \ bad
  have farCard : far.card = r := by
    rw [show far = (Finset.range r).image (fun l => l+shift) from rfl,
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),Finset.card_range]
  have goodCard : r-2 ≤ good.card := by
    have h := Finset.card_sdiff_add_card_inter far bad
    have h₁ := Finset.card_le_card (Finset.inter_subset_right (s₁ := far) (s₂ := bad))
    change good.card+(far ∩ bad).card = far.card at h
    omega
  have index (j : ℕ) (hj : j ∈ good) : j < M ∧ j ∉ bad ∧ r ≤ τ-(t+j+1)+(t+j+1-τ) := by
    obtain ⟨hf,hb⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hf
    have hl' := Finset.mem_range.mp hl
    by_cases ht : τ ≤ t+2*r+1
    · simp only [shift,if_pos ht] at hb ⊢
      exact ⟨by omega,hb,by omega⟩
    · simp only [shift,if_neg ht,Nat.add_zero] at hb ⊢
      exact ⟨by omega,hb,by omega⟩
  refine ⟨good,fun j hj => Finset.mem_range.mpr (index j hj).1,goodCard,?_⟩
  intro j hj
  obtain ⟨hm,hb,gap⟩ := index j hj
  obtain ⟨i,hi,hit⟩ := live j hm hb
  have hB := (covers j hm i hi _ hit).1
  let time : Fin N := ⟨t+j,by omega⟩
  let v' : {l // wilsonShellInterior B l} := ⟨(time,e),by
    change (time.succ,e) ∈ B
    have same : (time.succ,e) = rail (j+1) := by
      apply Prod.ext
      · apply Fin.ext
        change t+j+1 = _
        rw [temporal_receipt_rail_clock e (by omega)]
        omega
      · rfl
    rwa [same]⟩
  have addr : heldReceiptAddress v' = rail (j+1) := by
    apply Prod.ext
    · apply Fin.ext
      change t+j+1 = _
      rw [temporal_receipt_rail_clock e (by omega)]
      omega
    · rfl
  have inc : heldReceiptAddress v' ∈ pinnedInteractionSupport i := by rwa [addr]
  have member : v' ∈ F.terminalReceiptMembers E j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,inc⟩
  have off : heldReceiptAddress v' ∉ H := by
    rw [addr]
    intro h
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,Or.inr h⟩)
  have wgt : (3/2:ℝ) ≤ F.terminalReceiptWeight E j v' := by
    have pos : 0 < ((F.terminalPaidInteractions E j).filter
        (fun i => heldReceiptAddress v' ∈ pinnedInteractionSupport i)).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,inc⟩⟩
    have one : (1:ℝ) ≤ (((F.terminalPaidInteractions E j).filter
      (fun i => heldReceiptAddress v' ∈ pinnedInteractionSupport i)).card : ℝ) := by exact_mod_cast pos
    unfold HeldShellForest.terminalReceiptWeight
    dsimp only
    rw [if_neg off]
    nlinarith only [one]
  have length := F.receipts_cover_clock_difference x hx v'.1 endx (s j v').castSucc
  change τ-(t+j+1)+(t+j+1-τ) ≤ _ at length
  have long : r ≤ (F.memberReceipts (s j v').castSucc v'.1).length := gap.trans length
  exact ⟨v',member,wgt,long⟩

set_option maxHeartbeats 1600000 in
/-- A fixed forest carries a cubic receipt cost on the latest
temporal rail. Even choosing a different anchor for every shell
cannot remove the time distance to that forest's fixed parent.
This concerns the receipt budget, before any Wilson average. -/
theorem HeldShellForest.terminal_receipt_load_cubic_lower
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) (M r : ℕ)
    (many : 4*r+3 ≤ M) (hn : 2 ≤ n.val)
    (late : ∀ v ∈ E, v.1.val+M ≤ N)
    (openCore : (E \ F.frameSupport).Nonempty)
    (covers : ∀ j < M, ∀ i ∈ F.terminalPaidInteractions E j,
      ∀ v ∈ pinnedInteractionSupport i, v ∈ B ∧ v.1 ≠ 0 ∧
        F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (s : ℕ → Fin N) :
    6*((r-2:ℕ):ℝ)*(r:ℝ)^2 ≤ ∑ p,F.terminalReceiptLoad E M s p := by
  classical
  obtain ⟨good,subset,goodCard,long⟩ :=
    F.terminal_many_long_receipt_members E M r many hn late openCore covers (fun j _ => s j)
  have demand (j : ℕ) (hj : j ∈ good) : 6*(r:ℝ)^2 ≤ F.terminalAnchorDemand E j (s j) := by
    obtain ⟨v,member,wgt,len⟩ := long j hj
    have square := pow_le_pow_left₀ (Nat.cast_nonneg r : 0 ≤ (r:ℝ))
      (show (r:ℝ) ≤ ((F.memberReceipts (s j).castSucc v.1).length:ℝ) by exact_mod_cast len) 2
    have point := mul_le_mul wgt square (sq_nonneg _) (F.terminalReceiptWeight_nonneg E j v)
    have each := Finset.single_le_sum (f := fun u => 4*F.terminalReceiptWeight E j u*
      (((F.memberReceipts (s j).castSucc u.1).length:ℝ)^2))
      (fun u _ => by have := F.terminalReceiptWeight_nonneg E j u; positivity) member
    calc
      _ = 4*((3/2:ℝ)*(r:ℝ)^2) := by ring
      _ ≤ 4*(F.terminalReceiptWeight E j v*
          (((F.memberReceipts (s j).castSucc v.1).length:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left point (by norm_num)
      _ = 4*F.terminalReceiptWeight E j v*
          (((F.memberReceipts (s j).castSucc v.1).length:ℝ)^2) := by ring
      _ ≤ _ := each
  rw [F.terminal_receipt_load_sum]
  calc
    _ ≤ ∑ _j ∈ good,6*(r:ℝ)^2 := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right (show ((r-2:ℕ):ℝ) ≤ (good.card:ℝ) by exact_mod_cast goodCard)
        (show (0:ℝ) ≤ 6*(r:ℝ)^2 by positivity)
      linarith only [h]
    _ ≤ ∑ j ∈ good,F.terminalAnchorDemand E j (s j) :=
      Finset.sum_le_sum demand
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact subset
      · intro j _ _
        exact Finset.sum_nonneg (fun v _ => by
          have := F.terminalReceiptWeight_nonneg E j v
          positivity)

/-- Receipt anchor for one return, independent of the other members
of its shell, using only the recorded addresses. -/
def HeldShellForest.shortestReturnReceiptAnchor (F : HeldShellForest B)
    (N0 : 0 < N) (v : WilsonFreeHistoryLink N a n) : Fin N :=
  (Finset.exists_min_image (Finset.univ : Finset (Fin N))
    (fun s => (F.memberReceipts s.castSucc v).length) ⟨⟨0,N0⟩,Finset.mem_univ _⟩).choose

theorem HeldShellForest.shortest_return_receipt_anchor_minimizes (F : HeldShellForest B)
    (N0 : 0 < N) (v : WilsonFreeHistoryLink N a n) (s : Fin N) :
    (F.memberReceipts (F.shortestReturnReceiptAnchor N0 v).castSucc v).length ≤
      (F.memberReceipts s.castSucc v).length :=
  (Finset.exists_min_image (Finset.univ : Finset (Fin N))
    (fun s => (F.memberReceipts s.castSucc v).length) ⟨⟨0,N0⟩,Finset.mem_univ _⟩).choose_spec.2
      s (Finset.mem_univ _)

private theorem return_receipt_list_price_bm (L : List (HeldReturnReceipt N a n)) :
    BM (fun w : PairedHistory N a n => (L.map (heldReturnReceiptPrice w.1 w.2)).sum) := by
  induction L with
  | nil => exact BM.const 0
  | cons r rs ih =>
    obtain ⟨hm,A,hA⟩ := held_return_receipt_price_bm r
    obtain ⟨ht,B,hB⟩ := ih
    refine ⟨hm.add ht,A+B,fun w => ?_⟩
    exact (abs_add_le _ _).trans (add_le_add (hA w) (hB w))

private theorem return_receipt_list_price_mean (L : List (HeldReturnReceipt N a n))
    (recorded : ∀ r ∈ L, ∀ s f, r = some (.inl (s,f)) → s.val < N)
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) :
    β*(∫ w : PairedHistory N a n,(L.map (heldReturnReceiptPrice w.1 w.2)).sum
        ∂wilsonStationaryPairPathLaw β N) ≤
      8*wilsonVacuumLocalThermalConstant a*L.length := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  induction L with
  | nil => simp
  | cons r rs ih =>
    have head := held_return_receipt_thermal_mean hn hβ r (recorded r (List.mem_cons_self ..))
    have tail := ih (fun x hx => recorded x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons] 
    rw [integral_add (held_return_receipt_price_bm r).int (return_receipt_list_price_bm rs).int,mul_add]
    simp only [List.length_cons,Nat.cast_succ]
    linarith only [head,tail]

private def HeldShellForest.shortenedReturnEnergy (F : HeldShellForest B) (N0 : 0 < N)
    (v : WilsonFreeHistoryLink N a n) (β : ℝ) (w : PairedHistory N a n) : ℝ :=
  let L := F.memberReceipts (F.shortestReturnReceiptAnchor N0 v).castSucc v
  (4*β*(L.length:ℝ)) * (L.map (heldReturnReceiptPrice w.1 w.2)).sum

private theorem HeldShellForest.shortened_return_energy_bm (F : HeldShellForest B) (N0 : 0 < N)
    (v : WilsonFreeHistoryLink N a n) (β : ℝ) : BM (F.shortenedReturnEnergy N0 v β) :=
  (BM.const _).mul (return_receipt_list_price_bm _)

private theorem HeldShellForest.shortened_return_energy_mean (F : HeldShellForest B) (N0 : 0 < N)
    (v : WilsonFreeHistoryLink N a n) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) :
    let L := F.memberReceipts (F.shortestReturnReceiptAnchor N0 v).castSucc v
    (∫ w,F.shortenedReturnEnergy N0 v β w ∂wilsonStationaryPairPathLaw β N) ≤
      32*wilsonVacuumLocalThermalConstant a*(L.length:ℝ)^2 := by
  intro L
  have bound := return_receipt_list_price_mean L
    (fun r hr s f eq => by
      rw [eq] at hr
      exact (held_member_spatial_receipt_time F _ v s f hr).symm ▸ (F.shortestReturnReceiptAnchor N0 v).isLt)
    hn hβ
  unfold HeldShellForest.shortenedReturnEnergy
  rw [integral_const_mul]
  change (4*β*(L.length:ℝ))*(∫ w : PairedHistory N a n,
    (L.map (heldReturnReceiptPrice w.1 w.2)).sum ∂wilsonStationaryPairPathLaw β N) ≤ _
  let p := ∫ w : PairedHistory N a n,(L.map (heldReturnReceiptPrice w.1 w.2)).sum
    ∂wilsonStationaryPairPathLaw β N
  calc
    _ = (4*(L.length:ℝ))*(β*p) := by dsimp only [p]; ring
    _ ≤ (4*(L.length:ℝ))*(8*wilsonVacuumLocalThermalConstant a*(L.length:ℝ)) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

private theorem HeldShellForest.based_chord_sq_le_four (F : HeldShellForest B)
    (v : {l // wilsonShellInterior B l}) (w : PairedHistory N a n) :
    heldBasedChordSq F v w ≤ 4 := by
  unfold heldBasedChordSq
  let x := F.basedLink ((joinStationaryShell B).symm w).1 v
  change (returnChord x.1 x.2)^2 ≤ _
  have c : 0 ≤ returnChord x.1 x.2 := norm_nonneg _
  have b : returnChord x.1 x.2 ≤ 2 := by
    unfold returnChord
    exact (norm_sub_le _ _).trans_eq (by rw [Orient.lift_norm,Orient.lift_norm]; norm_num)
  exact (pow_le_pow_left₀ c b 2).trans_eq (by norm_num)

private theorem HeldShellForest.based_chord_sq_le_shortened_return_energy (F : HeldShellForest B)
    (v : {l // wilsonShellInterior B l}) (N0 : 0 < N)
    (zero : ∀ d, signedAxisDisplacement (F.spatialCycle v.1) d = 0)
    (root : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2))
    {β : ℝ} (hβ : 0 ≤ β) (w : PairedHistory N a n) :
    β*heldBasedChordSq F v w ≤ F.shortenedReturnEnergy N0 v.1 β w := by
  let s := (F.shortestReturnReceiptAnchor N0 v.1).castSucc
  let L := F.memberReceipts s v.1
  have raw := F.based_return_excess_sq_le_receipts w.1 w.2 s v root
  have estimate : (F.returnExcess w.1 w.2 s v)^2 ≤
      4*(L.length:ℝ)*(L.map (heldReturnReceiptPrice w.1 w.2)).sum := raw
  rw [F.returnExcess_eq_chord_of_zero_displacement w.1 w.2 s v zero] at estimate
  have same : (fun u : {l // wilsonShellInterior B l} =>
      pinnedHistoryLink w.1 w.2 (u.1.1.succ,u.1.2)) = ((joinStationaryShell B).symm w).1 :=
    funext fun u => (shell_coordinate_read B w u).symm
  rw [same] at estimate
  change heldBasedChordSq F v w ≤ _ at estimate
  refine (mul_le_mul_of_nonneg_left estimate hβ).trans_eq ?_
  unfold HeldShellForest.shortenedReturnEnergy
  change β*(4*(L.length:ℝ)*(L.map (heldReturnReceiptPrice w.1 w.2)).sum) =
    (4*β*(L.length:ℝ))*(L.map (heldReturnReceiptPrice w.1 w.2)).sum
  ring

private theorem HeldShellForest.based_link_projection_congr (F : HeldShellForest B)
    (x y : ShellInteriorField B) (pr : WilsonPairedLink →* SUtwo.El)
    (reads : ∀ v, pr (x v) = pr (y v)) (v : {l // wilsonShellInterior B l}) :
    pr (F.basedLink x v) = pr (F.basedLink y v) := by
  have transport (u : Row a n) : pr (F.transport x u) = pr (F.transport y u) := by
    induction d : F.depth u using Nat.strong_induction_on generalizing u with
    | h k ih =>
      by_cases hu : F.depth u = 0
      · have px : F.transport x u = 1 := by rw [HeldShellForest.transport,dif_pos hu]
        have py : F.transport y u = 1 := by rw [HeldShellForest.transport,dif_pos hu]
        rw [px,py]
      · have prev := ih _ (d ▸ F.parent_lt u hu) _ rfl
        rw [F.transport_parent _ _ hu,F.transport_parent _ _ hu,map_mul,map_mul,prev]
        split <;> simp [reads]
  simp only [HeldShellForest.basedLink,map_mul,map_inv,transport,reads]

private def oneHistoryBasedReturn (F : HeldShellForest B)
    (v : {l // wilsonShellInterior B l})
    (p : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) : SUtwo.El :=
  (F.basedLink (fun u => let x := Fin.cons (α := fun _ => Leaf SUtwo a n) p.1 p.2 u.1.1.succ u.1.2
    (x,x)) v).1

private theorem one_history_based_return_continuous (F : HeldShellForest B)
    (v : {l // wilsonShellInterior B l}) : Continuous (oneHistoryBasedReturn F v) := by
  let H := Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)
  let X (p : H) (u : {l // wilsonShellInterior B l}) :=
    let x := p.2 u.1.1 u.1.2
    (x,x)
  have cx : Continuous X := by
    apply continuous_pi
    intro u
    have c := (continuous_apply u.1.2).comp ((continuous_apply u.1.1).comp
      (continuous_snd : Continuous (Prod.snd : H → _)))
    exact c.prodMk c
  have based : Continuous (fun x : ShellInteriorField B => F.basedLink x v) := by
    unfold HeldShellForest.basedLink
    exact (((F.continuous_transport v.1.2.1).mul (continuous_apply v)).mul
      (F.continuous_transport (forward a v.1.2.1 v.1.2.2)).inv)
  exact continuous_fst.comp (based.comp cx)

private theorem HeldShellForest.based_link_reads_two_histories (F : HeldShellForest B)
    (v : {l // wilsonShellInterior B l}) (w : PairedHistory N a n) :
    F.basedLink ((joinStationaryShell B).symm w).1 v =
      (oneHistoryBasedReturn F v (pairedHistoryFirst w),oneHistoryBasedReturn F v (pairedHistorySecond w)) := by
  let X := ((joinStationaryShell B).symm w).1
  let first : ShellInteriorField B := fun u => ((w.2 u.1.1).1 u.1.2,(w.2 u.1.1).1 u.1.2)
  let second : ShellInteriorField B := fun u => ((w.2 u.1.1).2 u.1.2,(w.2 u.1.1).2 u.1.2)
  have equal (f : ShellInteriorField B) (h : ∀ u, (f u).1 = (f u).2) :
      (F.basedLink f v).1 = (F.basedLink f v).2 := by
    have transport (x : Row a n) : (F.transport f x).1 = (F.transport f x).2 := by
      induction depth : F.depth x using Nat.strong_induction_on generalizing x with
      | h k ih =>
        by_cases hx : F.depth x = 0
        · have id : F.transport f x = 1 := by rw [HeldShellForest.transport,dif_pos hx]
          rw [id]
          rfl
        · have prev := ih _ (depth ▸ F.parent_lt x hx) _ rfl
          rw [F.transport_parent _ _ hx]
          cases b : F.forwardRead x <;>
            simp only [Bool.false_eq_true,if_false,if_true,
              Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,prev,h]
    simp only [HeldShellForest.basedLink,Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,transport,h]
  apply Prod.ext
  · have h := F.based_link_projection_congr X first (MonoidHom.fst _ _)
      (fun u => by unfold X; rw [shell_coordinate_read]; rfl) v
    exact h
  · have h := F.based_link_projection_congr X second (MonoidHom.snd _ _)
      (fun u => by unfold X; rw [shell_coordinate_read]; rfl) v
    exact h.trans (equal second (fun _ => rfl)).symm

private def wilsonReturnCoord (i : Fin 4) (q : ℍ[ℝ]) : ℝ :=
  ![q.re,q.imI,q.imJ,q.imK] i

private theorem wilson_return_coord_continuous (i : Fin 4) : Continuous (wilsonReturnCoord i) := by
  fin_cases i
  · exact Quaternion.continuous_re
  · exact Quaternion.continuous_imI
  · exact Quaternion.continuous_imJ
  · exact Quaternion.continuous_imK

private theorem wilson_return_coord_inner (q p : ℍ[ℝ]) :
    inner ℝ q p = ∑ i : Fin 4,wilsonReturnCoord i q*wilsonReturnCoord i p := by
  rw [Fin.sum_univ_four]
  simp [wilsonReturnCoord,Quaternion.inner_def,Quaternion.re_mul]

private def oneHistoryBasedCoord (F : HeldShellForest B)
    (v : {l // wilsonShellInterior B l}) (i : Fin 4)
    (p : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) : ℝ :=
  wilsonReturnCoord i (Orient.lift (oneHistoryBasedReturn F v p))

private theorem one_history_based_coord_bm (F : HeldShellForest B)
    (v : {l // wilsonShellInterior B l}) (i : Fin 4) :
    BM (oneHistoryBasedCoord F v i) := by
  have lc : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
    continuous_subtype_val.comp Orient.lift_cont
  have c := (wilson_return_coord_continuous i).comp (lc.comp (one_history_based_return_continuous F v))
  obtain ⟨A,bound⟩ := (isCompact_univ.image c.abs).bddAbove
  exact ⟨c.measurable,A,fun w => bound ⟨w,Set.mem_univ _,rfl⟩⟩

/-- The exact mean square for a paid return is twice the
one-replica quaternion variance. The forest is fixed before
both independent stationary histories are drawn. -/
theorem HeldShellForest.based_chord_sq_mean_eq_variance (F : HeldShellForest B)
    (v : {l // wilsonShellInterior B l}) {β : ℝ} (hβ : 0 ≤ β) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ w,heldBasedChordSq F v w ∂μ) =
      2-2*(∑ i : Fin 4,(∫ w,oneHistoryBasedCoord F v i (pairedHistoryFirst w) ∂μ)^2) := by
  intro μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let g := oneHistoryBasedCoord F v
  let p i (w : PairedHistory N a n) := g i (pairedHistoryFirst w)*g i (pairedHistorySecond w)
  have pb (i : Fin 4) : BM (p i) :=
    (Replica.bm_comp (one_history_based_coord_bm F v i) measurable_paired_history_first).mul
      (Replica.bm_comp (one_history_based_coord_bm F v i) measurable_paired_history_second)
  have point (w : PairedHistory N a n) : heldBasedChordSq F v w = 2-2*(∑ i : Fin 4,p i w) := by
    unfold heldBasedChordSq
    dsimp only
    rw [F.based_link_reads_two_histories]
    unfold returnChord
    rw [norm_sub_sq_real,Orient.lift_norm,Orient.lift_norm,wilson_return_coord_inner]
    norm_num [p,g,oneHistoryBasedCoord]
    ring
  simp_rw [point]
  rw [integral_sub (integrable_const _) ((integrable_finsetSum _ (fun i _ => (pb i).int)).const_mul 2),
    integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_finsetSum _ (fun i _ => (pb i).int)]
  have mean (i : Fin 4) : (∫ w,p i w ∂μ) = (∫ w,g i (pairedHistoryFirst w) ∂μ)^2 := by
    rw [pow_two]
    exact wilson_stationary_pair_history_product_mean hβ _ _ (one_history_based_coord_bm F v i)
      (one_history_based_coord_bm F v i)
  simp_rw [mean]
  rfl

theorem HeldShellForest.based_chord_sq_mean_le_two (F : HeldShellForest B)
    (v : {l // wilsonShellInterior B l}) {β : ℝ} (hβ : 0 ≤ β) :
    (∫ w,heldBasedChordSq F v w ∂wilsonStationaryPairPathLaw β N) ≤ 2 := by
  rw [F.based_chord_sq_mean_eq_variance v hβ]
  exact sub_le_self _ (by positivity)

private def basedChordTerminalEnergy (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (M : ℕ) (β : ℝ)
    (w : PairedHistory N a n) : ℝ :=
  ∑ j ∈ Finset.range M,∑ v ∈ F.terminalReceiptMembers E j,
    F.terminalReceiptWeight E j v*(β*heldBasedChordSq F v w)

private theorem HeldShellForest.based_chord_sq_is_bm (F : HeldShellForest B)
    (v : {l // wilsonShellInterior B l}) : BM (heldBasedChordSq F v) := by
  let x := fun z : ShellInteriorField B => F.basedLink z v
  have c : Continuous x := by
    unfold x HeldShellForest.basedLink
    exact (((F.continuous_transport v.1.2.1).mul (continuous_apply v)).mul
      (F.continuous_transport (forward a v.1.2.1 v.1.2.2)).inv)
  have lc : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
    continuous_subtype_val.comp Orient.lift_cont
  have cc : Continuous (fun z : ShellInteriorField B => (returnChord (x z).1 (x z).2)^2) :=
    (((lc.comp c.fst).sub (lc.comp c.snd)).norm.pow 2)
  have m := cc.measurable.comp (measurable_fst.comp (joinStationaryShell B).symm.measurable)
  unfold Function.comp at m
  refine ⟨m,4,fun w => ?_⟩
  have nonneg : 0 ≤ heldBasedChordSq F v w := sq_nonneg _
  rw [abs_of_nonneg nonneg]
  exact F.based_chord_sq_le_four v w

/-- After integrating, the compact-group cap can still be chosen
separately for each occurrence. Every receipt price is on the
original law, and no plaquette independence enters this estimate. -/
def HeldShellForest.cappedTerminalReceiptBudget (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (M : ℕ) (N0 : 0 < N) (β : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M,∑ v ∈ F.terminalReceiptMembers E j,
    let L := F.memberReceipts (F.shortestReturnReceiptAnchor N0 v.1).castSucc v.1
    F.terminalReceiptWeight E j v*min (2*β) (32*wilsonVacuumLocalThermalConstant a*(L.length:ℝ)^2)


/-- Optimizing the anchor and capping each individual receipt do
not bound the mean fixed-forest certificate. A linear number of
genuine temporal fronts still hit the cap when the clock grows. -/
theorem HeldShellForest.capped_terminal_receipt_budget_lower
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) (M r : ℕ)
    (many : 4*r+3 ≤ M) (hn : 2 ≤ n.val) (N0 : 0 < N)
    (late : ∀ v ∈ E, v.1.val+M ≤ N)
    (openCore : (E \ F.frameSupport).Nonempty)
    (covers : ∀ j < M, ∀ i ∈ F.terminalPaidInteractions E j,
      ∀ v ∈ pinnedInteractionSupport i, v ∈ B ∧ v.1 ≠ 0 ∧
        F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    {β : ℝ} (hβ : 0 ≤ β) :
    (3/2:ℝ)*((r-2:ℕ):ℝ)*min (2*β) (32*wilsonVacuumLocalThermalConstant a*(r:ℝ)^2) ≤
      F.cappedTerminalReceiptBudget E M N0 β := by
  classical
  obtain ⟨good,subset,goodCard,long⟩ :=
    F.terminal_many_long_receipt_members E M r many hn late openCore covers
      (fun _ v => F.shortestReturnReceiptAnchor N0 v.1)
  have c0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  let Q := min (2*β) (32*wilsonVacuumLocalThermalConstant a*(r:ℝ)^2)
  have Q0 : 0 ≤ Q := le_min (by positivity) (by positivity)
  let cost (k : ℕ) (v : {v // wilsonShellInterior B v}) :=
    let L := F.memberReceipts (F.shortestReturnReceiptAnchor N0 v.1).castSucc v.1
    F.terminalReceiptWeight E k v*min (2*β) (32*wilsonVacuumLocalThermalConstant a*(L.length:ℝ)^2)
  have cost0 (k) (v : {v // wilsonShellInterior B v}) : 0 ≤ cost k v :=
    mul_nonneg (F.terminalReceiptWeight_nonneg E k v) (le_min (by positivity) (by positivity))
  have paid (k : ℕ) (hk : k ∈ good) : (3/2:ℝ)*Q ≤ ∑ v ∈ F.terminalReceiptMembers E k,cost k v := by
    obtain ⟨v,member,wgt,len⟩ := long k hk
    let L := F.memberReceipts (F.shortestReturnReceiptAnchor N0 v.1).castSucc v.1
    have l : (r:ℝ) ≤ L.length := by exact_mod_cast len
    have q := min_le_min_left (2*β) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) l 2) (by positivity : 0 ≤ 32*wilsonVacuumLocalThermalConstant a))
    exact (mul_le_mul wgt q Q0 (F.terminalReceiptWeight_nonneg E k v)).trans
      (Finset.single_le_sum (fun v _ => cost0 k v) member)
  change (3/2:ℝ)*((r-2:ℕ):ℝ)*Q ≤ ∑ k ∈ Finset.range M,∑ v ∈ F.terminalReceiptMembers E k,cost k v
  calc
    _ ≤ ∑ k ∈ good,(3/2:ℝ)*Q := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right (show ((r-2:ℕ):ℝ) ≤ (good.card:ℝ) by exact_mod_cast goodCard)
        (show 0 ≤ (3/2:ℝ)*Q by positivity)
      linarith only [h]
    _ ≤ ∑ k ∈ good, ∑ v ∈ F.terminalReceiptMembers E k,cost k v := Finset.sum_le_sum paid
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset (fun k _ _ => Finset.sum_nonneg (fun v _ => cost0 k v))


/-- At the growing physical clock, the capped fixed-forest ledger
still has a divergent mean when both the number of cuts and the
Wilson coupling grow. This is a lower bound on the certificate. -/
theorem HeldShellForest.capped_terminal_receipt_mean_lower
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) (M : ℕ)
    (large : 32 ≤ M) (hn : 2 ≤ n.val) (N0 : 0 < N)
    (late : ∀ v ∈ E, v.1.val+M ≤ N)
    (openCore : (E \ F.frameSupport).Nonempty)
    (covers : ∀ j < M, ∀ i ∈ F.terminalPaidInteractions E j,
      ∀ v ∈ pinnedInteractionSupport i, v ∈ B ∧ v.1 ≠ 0 ∧
        F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2)) {β : ℝ} (hβ : 0 ≤ β) :
    (3/32:ℝ)*min (2*β) (wilsonVacuumLocalThermalConstant a*(M:ℝ)^2/2) ≤
      F.cappedTerminalReceiptBudget E M N0 β/(M:ℝ) := by
  let r := (M-3)/4
  have fit : 4*r+3 ≤ M := by dsimp [r]; omega
  have r₁ : (M:ℝ)/8 ≤ r := by
    have t : M ≤ 8*r := by dsimp [r]; omega
    have c : (M:ℝ) ≤ 8*(r:ℝ) := by exact_mod_cast t
    linarith only [c]
  have r₂ : (M:ℝ)/16 ≤ ((r-2:ℕ):ℝ) := by
    have t : M ≤ 16*(r-2) := by dsimp [r]; omega
    have c : (M:ℝ) ≤ 16*((r-2:ℕ):ℝ) := by exact_mod_cast t
    linarith only [c]
  have hl := F.capped_terminal_receipt_budget_lower E M r fit hn N0 late openCore covers hβ
  have c0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  let Q := min (2*β) (wilsonVacuumLocalThermalConstant a*(M:ℝ)^2/2)
  have real : wilsonVacuumLocalThermalConstant a*(M:ℝ)^2/2 ≤
      32*wilsonVacuumLocalThermalConstant a*(r:ℝ)^2 := by
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (M:ℝ)/8) r₁ 2) c0
    nlinarith only [e]
  have next := mul_le_mul (mul_le_mul_of_nonneg_left r₂ (by norm_num : (0:ℝ) ≤ 3/2))
    (min_le_min_left (2*β) real) (show 0 ≤ Q from le_min (by positivity) (by positivity))
    (by positivity : 0 ≤ (3/2:ℝ)*((r-2:ℕ):ℝ))
  apply (le_div_iff₀ (show (0:ℝ) < M by exact_mod_cast (show 0 < M by omega))).mpr
  calc
    (3/32:ℝ)*Q*(M:ℝ) = (3/2:ℝ)*((M:ℝ)/16)*Q := by ring
    _ ≤ _ := next.trans hl

set_option maxHeartbeats 1200000 in
/-- An explicit native bound on the off-tree collar bill that avoids
the cubic growth forced by the uncapped receipt count. -/
theorem HeldShellForest.exp_terminal_contour_score_integral_le_capped_receipts (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (M : ℕ) (M0 : 0 < M)
    (N0 : 0 < N) (hn : 2 ≤ n.val) (origin : Row a n)
    (nowrap : ∀ v ∈ B, ∀ i : Flat a, (v.2.1 i-origin i).val+1 < n.val)
    (covers : ∀ j < M, ∀ i ∈ F.terminalPaidInteractions E j,
      ∀ v ∈ pinnedInteractionSupport i, v ∈ B ∧ v.1 ≠ 0 ∧
        F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (vacuum : ∀ j < M, (Sum.inl () : PinnedInteraction N a n) ∉ F.terminalPaidInteractions E j)
    {β : ℝ} (hβ : 1 ≤ β) (cap : ℝ) (cap0 : 0 < cap) :
    let scoreFloor := (M:ℝ)*Real.exp (-(cap/(M:ℝ)))
    (∫ w,Real.exp (-F.terminalContourScore E β M w) ∂wilsonStationaryPairPathLaw β N) ≤
      Real.exp (-scoreFloor) + (1-Real.exp (-scoreFloor))*(F.cappedTerminalReceiptBudget E M N0 β/cap) := by
  intro scoreFloor
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let u (v : {l // wilsonShellInterior B l}) (w : PairedHistory N a n) :=
    β*heldBasedChordSq F v w
  let k (j : ℕ) (v : {l // wilsonShellInterior B l}) := F.terminalReceiptWeight E j v
  let energy := basedChordTerminalEnergy F E M β
  have uB (v : {l // wilsonShellInterior B l}) : BM (u v) :=
    (BM.const β).mul (F.based_chord_sq_is_bm v)
  have ub0 (v : {l // wilsonShellInterior B l}) (w : PairedHistory N a n) : 0 ≤ u v w :=
    mul_nonneg β0 (sq_nonneg _)
  have ub (j : ℕ) (v : {l // wilsonShellInterior B l}) : BM (fun w => k j v*u v w) :=
    (BM.const _).mul (uB v)
  have uI (j : ℕ) : Integrable (fun w => ∑ v ∈ F.terminalReceiptMembers E j,k j v*u v w) μ :=
    integrable_finsetSum _ (fun v _ => (ub j v).int)
  have eMeas : Measurable energy :=
    Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun v _ => (ub j v).1))
  have e0 (w : PairedHistory N a n) : 0 ≤ energy w :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun v _ =>
      mul_nonneg (F.terminalReceiptWeight_nonneg E j v) (ub0 v w)))
  have eb : BM energy := by
    refine ⟨eMeas,∑ j ∈ Finset.range M, ∑ v ∈ F.terminalReceiptMembers E j,k j v*(4*β),fun w => ?_⟩
    rw [abs_of_nonneg (e0 w)]
    exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun v _ =>
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (F.based_chord_sq_le_four v w) β0).trans_eq
        (mul_comm _ _)) (F.terminalReceiptWeight_nonneg E j v)))
  have mean : (∫ w,energy w ∂μ) ≤ F.cappedTerminalReceiptBudget E M N0 β := by
    unfold HeldShellForest.cappedTerminalReceiptBudget
    change (∫ w,∑ j ∈ Finset.range M,∑ v ∈ F.terminalReceiptMembers E j,k j v*u v w ∂μ) ≤ _
    rw [integral_finsetSum _ (fun j _ => uI j)]
    apply Finset.sum_le_sum
    intro j hj
    rw [integral_finsetSum _ (fun v _ => (ub j v).int)]
    apply Finset.sum_le_sum
    intro v hv
    rw [integral_const_mul]
    let L := F.memberReceipts (F.shortestReturnReceiptAnchor N0 v.1).castSucc v.1
    change k j v*(∫ w,u v w ∂μ) ≤ k j v*min (2*β) (32*wilsonVacuumLocalThermalConstant a*(L.length:ℝ)^2)
    apply mul_le_mul_of_nonneg_left _ (F.terminalReceiptWeight_nonneg E j v)
    apply le_min
    · have h := F.based_chord_sq_mean_le_two v β0
      change (∫ w,β*heldBasedChordSq F v w ∂μ) ≤ _
      rw [integral_const_mul,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left h β0
    · obtain ⟨i,hi,inc⟩ := (Finset.mem_filter.mp hv).2
      have hj' := Finset.mem_range.mp hj
      have root := (covers j hj' i hi _ inc).2.2
      have zero := F.spatial_cycle_zero_displacement_of_chart origin hn
        (fun x hx => nowrap _ (F.held x hx) _) v.1 root (nowrap _ v.2 _)
      exact (integral_mono (μ := μ) (uB v).int (F.shortened_return_energy_bm N0 v.1 β).int
        (fun w => F.based_chord_sq_le_shortened_return_energy v N0 zero root β0 w)).trans
          (F.shortened_return_energy_mean N0 v.1 hn hβ)
  have pay (w : PairedHistory N a n) :
      (∑ j ∈ Finset.range M,F.terminalPairExpense E β j w) ≤ energy w := by
    apply Finset.sum_le_sum
    intro j hj
    have jM := Finset.mem_range.mp hj
    have raw := F.terminal_pair_expense_le_return_receipt_weight E j hn β0
      (fun i hi v hv => let h := covers j jM i hi v hv; ⟨h.1,h.2.1⟩) w
    refine raw.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    rw [mul_left_comm β]
  exact F.exp_terminal_contour_score_integral_le_paid_expense E M M0 vacuum β0 energy eb e0
    _ cap cap0 pay mean

/-- The capped budget also improves the uncapped bound with any
choice of shell anchors. -/
theorem HeldShellForest.capped_terminal_receipt_budget_le_uncapped (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (M : ℕ) (N0 : 0 < N) (β : ℝ) (s : ℕ → Fin N) :
    F.cappedTerminalReceiptBudget E M N0 β ≤
      8*wilsonVacuumLocalThermalConstant a*(∑ r,F.terminalReceiptLoad E M s r) := by
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  unfold HeldShellForest.cappedTerminalReceiptBudget
  rw [F.terminal_receipt_load_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  unfold HeldShellForest.terminalAnchorDemand
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have h := F.shortest_return_receipt_anchor_minimizes N0 v.1 (s j)
  have h' := pow_le_pow_left₀ (Nat.cast_nonneg _ : 0 ≤
      ((F.memberReceipts (F.shortestReturnReceiptAnchor N0 v.1).castSucc v.1).length:ℝ))
    (by exact_mod_cast h : ((F.memberReceipts (F.shortestReturnReceiptAnchor N0 v.1).castSucc v.1).length:ℝ)
      ≤ ((F.memberReceipts (s j).castSucc v.1).length:ℝ)) 2
  have compared := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 32*wilsonVacuumLocalThermalConstant a)
  refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans compared)
    (F.terminalReceiptWeight_nonneg E j v)).trans_eq ?_
  ring

/-- A long receipt list carries at most the bounded chord cost
of its own member in the capped budget. -/
theorem HeldShellForest.capped_terminal_receipt_budget_le_incidence (F : HeldShellForest B)
    (E : Finset (PinnedLink N a n)) (M : ℕ) (N0 : 0 < N) (β : ℝ) :
    F.cappedTerminalReceiptBudget E M N0 β ≤
      2*β*(∑ j ∈ Finset.range M,∑ v ∈ F.terminalReceiptMembers E j,F.terminalReceiptWeight E j v) := by
  unfold HeldShellForest.cappedTerminalReceiptBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (F.terminalReceiptWeight_nonneg E j v)).trans_eq
    (mul_comm _ _)

/-- For a nonempty terminal residue the uncapped, fixed-forest load
cannot have subcubic growth along a rail that fits in the history. -/
theorem HeldShellForest.terminal_receipt_load_ge_cubic
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) (M : ℕ)
    (large : 32 ≤ M) (hn : 2 ≤ n.val)
    (late : ∀ v ∈ E, v.1.val+M ≤ N)
    (openCore : (E \ F.frameSupport).Nonempty)
    (covers : ∀ j < M, ∀ i ∈ F.terminalPaidInteractions E j,
      ∀ v ∈ pinnedInteractionSupport i, v ∈ B ∧ v.1 ≠ 0 ∧
        F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (s : ℕ → Fin N) :
    (M:ℝ)^3/1024 ≤ ∑ p,F.terminalReceiptLoad E M s p := by
  let r := (M-3)/4
  have ready : 4*r+3 ≤ M := by dsimp [r]; omega
  have r₁ : (M:ℝ)/8 ≤ (r:ℝ) := by
    have h : M ≤ 8*r := by dsimp [r]; omega
    have cast : (M:ℝ) ≤ 8*(r:ℝ) := by exact_mod_cast h
    linarith only [cast]
  have r₂ : (M:ℝ)/16 ≤ ((r-2:ℕ):ℝ) := by
    have h : M ≤ 16*(r-2) := by dsimp [r]; omega
    have cast : (M:ℝ) ≤ 16*((r-2:ℕ):ℝ) := by exact_mod_cast h
    linarith only [cast]
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ (M:ℝ)/8) r₁ 2
  have p := mul_le_mul r₂ sq (by positivity) (Nat.cast_nonneg _)
  have h := mul_le_mul_of_nonneg_left p (by norm_num : 0 ≤ (6:ℝ))
  have lower := F.terminal_receipt_load_cubic_lower E M r ready hn late openCore covers s
  have lower' : 6*(((r-2:ℕ):ℝ)*(r:ℝ)^2) ≤ ∑ j,F.terminalReceiptLoad E M s j := by
    simpa only [mul_assoc] using lower
  refine le_trans ?_ (le_trans h lower')
  have positive : 0 ≤ (M:ℝ)^3 := by positivity
  nlinarith only [positive]

set_option maxHeartbeats 1000000 in
/-- The physical cut estimate with independently anchored returns
and the stationary two-replica variance cap. It uses the same full Wilson histories
and the same physical scale for the number of ordered collars. -/
theorem pisot_refined_wilson_covariance_le_terminal_capped_receipt_cost
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (b : Row a n) (hn : 2 ≤ n.val) (direction : Flat a)
    (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) :
    ∃ speed offset : ℝ, 0 < speed ∧ 0 ≤ offset ∧ ∀ u : Fin (N+1), ∃ K, ∀ m ≥ K,
      ∀ M : ℕ, 0 < M → (M:ℝ) < ((u.val:ℝ)*speed-offset)*lambda^m →
      ∃ (t : Cover) (limit : ℕ), ∀ (nf : Side) (Nf : ℕ), limit < nf.val → limit ≤ Nf →
        let E := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
        ∃ (K : HeldShellForest (pinnedContourLayers E M)) (N0 : 0 < Nf),
          (32 ≤ M → (E \ K.frameSupport).Nonempty →
            ∀ s : ℕ → Fin Nf, (M:ℝ)^3/1024 ≤ ∑ p,K.terminalReceiptLoad E M s p) ∧
          ∀ {β : ℝ}, 1 ≤ β → ∀ cap : ℝ, 0 < cap →
            let floor := (M:ℝ)*Real.exp (-(cap/(M:ℝ)))
            |refinedWilsonCovariance β sigma m t b nf Nf 0 u f g| ≤
              (Df*Dg)/2*(Real.exp (-floor)+(1-Real.exp (-floor))*
                (K.cappedTerminalReceiptBudget E M N0 β/cap)) := by
  obtain ⟨speed,offset,speed0,offset0,geometry⟩ :=
    pisot_refined_wilson_covariance_le_terminal_forest_score sigma pisot irreducible lengths b hn direction
      S D srcChart endChart f g fb gb Df0 Dg0 fosc gosc fLocal gLocal fInv gInv
  refine ⟨speed,offset,speed0,offset0,fun u => ?_⟩
  obtain ⟨K,depth⟩ := geometry u
  refine ⟨K,fun m hm M M0 hM => ?_⟩
  obtain ⟨t,B,placed⟩ := depth m hm M hM
  refine ⟨t,max B 2,fun nf Nf hn' hN => ?_⟩
  intro E
  obtain ⟨F,origin,late,nowrap,charged,noVac,cov⟩ := placed nf Nf (by omega) (by omega)
  have too := (le_max_right B 2).trans_lt hn'
  have fine : 2 ≤ nf.val := too.le
  have N0 : 0 < Nf := (Nat.zero_le (F.link 0).1.val).trans_lt (F.link 0).1.isLt
  refine ⟨F,N0,fun large openCore s =>
    F.terminal_receipt_load_ge_cubic E M large fine late openCore charged s,?_⟩
  intro β hβ cap cap0
  have pay := F.exp_terminal_contour_score_integral_le_capped_receipts E M M0
    N0 fine origin nowrap charged noVac hβ cap cap0
  exact (cov (zero_le_one.trans hβ)).trans
    (mul_le_mul_of_nonneg_left pay (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))



end
end Foundations.Substitutions.WilsonTick
