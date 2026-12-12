import Foundations.Substitutions.WilsonTick.FieldContinuumJointMatch

/-! First-arrival placement and likelihood transfer for reciprocal native caps. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- The price of transferring an acceptance between two cuts is the
rejected part of their relative exchange on the same survivor. -/
theorem held_framed_survivor_payment_sub_le_relative_rejection
    {β : ℝ} (β0 : 0 ≤ β) (H P R : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (pH : Disjoint P H) (rH : Disjoint R H)
    (p0 : ∀ e : Tile a n, (0,e) ∉ P) (r0 : ∀ e : Tile a n, (0,e) ∉ R)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ z, 0 ≤ W z) (w1 : ∀ z, W z ≤ 1)
    (keepP : ∀ z, W (exchangeHeldFramedLinks H U P z) = W z)
    (keepR : ∀ z, W (exchangeHeldFramedLinks H U R z) = W z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    let pay (D : Finset (PinnedLink N a n)) := ∫ z,W z*(1-|contourOdds (A D z)|) ∂μ
    pay P ≤ pay R+∫ z,W z*|contourOdds (A (P ∆ R) z)| ∂μ := by
  intro μ A pay
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let v (D : Finset (PinnedLink N a n)) (z : PairedHistory N a n) := |contourOdds (A D z)|
  let c (D : Finset (PinnedLink N a n)) (z : PairedHistory N a n) := min 1 (Real.exp (-A D z))
  let Δ := P ∆ R
  have rb (D : Finset (PinnedLink N a n)) : BM (A D) := held_framed_mask_action_bm β0 H U Um D
  have vb (D) : BM (v D) :=
    ⟨(continuous_contourOdds.measurable.comp (rb D).1).abs,1,fun z => by
      rw [abs_abs]
      exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  have c0 (D) (z) : 0 ≤ c D z := le_min zero_le_one (Real.exp_nonneg _)
  have cb (D) : BM (c D) :=
    ⟨measurable_const.min (rb D).1.neg.exp,1,fun z =>
      (abs_of_nonneg (c0 D z)).trans_le (min_le_left _ _)⟩
  have dH : Disjoint Δ H := (Finset.disjoint_union_left.mpr ⟨pH,rH⟩).mono_left Finset.symmDiff_subset_union
  have d0 (e : Tile a n) : (0,e) ∉ Δ := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun h => p0 e h.1) (fun h => r0 e h.1)
  have keepD (z : PairedHistory N a n) : W (exchangeHeldFramedLinks H U Δ z) = W z := by
    unfold Δ
    rw [← exchange_held_framed_links_symmDiff H U P R pH rH z,keepP,keepR]
  have payment (D : Finset (PinnedLink N a n)) (dH : Disjoint D H)
      (d0 : ∀ e : Tile a n, (0,e) ∉ D)
      (keep : ∀ z, W (exchangeHeldFramedLinks H U D z) = W z) :
      pay D = ∫ z,W z*c D z ∂μ := by
    have total := native_weighted_common_is_survivor_decrement β0 H D U Um dH d0 W wb w0 w1 keep
    let ρ := μ.withDensity (fun z => ENNReal.ofReal (W z))
    let T := exchangeHeldFramedLinks H U D
    have eq := (stationary_weighted_involution_common β0 T (A D) W (rb D).1 wb.1 w0 w1
      (exchange_held_framed_links_preserving β0 H U Um D)
      (exchange_held_framed_links_involutive H U D dH)
      (held_framed_mask_density β0 H U D dH d0) keep).2
    have commonReal : (ρ ⊓ ρ.map T).real Set.univ = ∫ z,W z*c D z ∂μ := by
      unfold Measure.real
      rw [eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (wb.mul (cb D)).int
          (Eventually.of_forall (fun z => mul_nonneg (w0 z) (c0 D z))),
        ENNReal.toReal_ofReal (integral_nonneg (fun z => mul_nonneg (w0 z) (c0 D z)))]
    change (ρ ⊓ ρ.map T).real Set.univ + (∫ z,W z*v D z ∂μ) = ∫ z,W z ∂μ at total
    rw [commonReal] at total
    unfold pay
    simp_rw [mul_sub,mul_one]
    rw [integral_sub wb.int (wb.mul (vb D)).int]
    linarith only [total]
  let φ (x : ℝ) := 1-min 1 (Real.exp (-x))
  have φm : Measurable φ := measurable_const.sub (measurable_const.min continuous_neg.measurable.exp)
  have f0 (x : ℝ) : 0 ≤ φ x := sub_nonneg.mpr (min_le_left _ _)
  have point (z : PairedHistory N a n) :
      W z*c P z ≤ W z*c R z+W z*c P z*φ (A R z-A P z) := by
    have exp : Real.exp (-(A R z-A P z))*Real.exp (-A P z) = Real.exp (-A R z) := by
      rw [← Real.exp_add]; congr 1; ring
    have factor : c P z*min 1 (Real.exp (-(A R z-A P z))) ≤ c R z := by
      apply le_min
      · exact (mul_le_of_le_one_left (le_min zero_le_one (Real.exp_nonneg _)) (min_le_left _ _)).trans
          (min_le_left _ _)
      · have h := mul_le_mul (min_le_right 1 (Real.exp (-A P z)))
          (min_le_right 1 (Real.exp (-(A R z-A P z))))
          (le_min zero_le_one (Real.exp_nonneg _)) (Real.exp_nonneg _)
        rwa [mul_comm (Real.exp (-A P z)), exp] at h
    have h := mul_le_mul_of_nonneg_left factor (w0 z)
    unfold φ
    nlinarith only [h]
  have φB (a : PairedHistory N a n → ℝ) (am : Measurable a) : BM (fun z => φ (a z)) :=
    ⟨φm.comp am,1,fun z =>
      (abs_of_nonneg (f0 _)).trans_le (sub_le_self _ (le_min zero_le_one (Real.exp_nonneg _)))⟩
  have diffB := φB (fun z => A R z-A P z) ((rb R).1.sub (rb P).1)
  have billB := φB (A Δ) (rb Δ).1
  have cp := wb.mul (cb P)
  have cr := wb.mul (cb R)
  have bound := integral_mono (μ := μ) cp.int (cr.int.add (cp.mul diffB).int) point
  change (∫ z,W z*c P z ∂μ) ≤ ∫ z,W z*c R z+W z*c P z*φ (A R z-A P z) ∂μ at bound
  rw [integral_add (f := fun z => W z*c R z) (g := fun z => W z*c P z*φ (A R z-A P z))
    cr.int (cp.mul diffB).int] at bound
  have move := held_framed_recut_on_weighted_common β0 H P R U Um pH rH p0 r0 W wb.1 φ φm
  change (∫ z,W z*c P z*φ (A R z-A P z) ∂μ) =
    ∫ z,W (exchangeHeldFramedLinks H U P z)*c P z*φ (A Δ z) ∂μ at move
  rw [move] at bound
  simp_rw [keepP] at bound
  have relative := integral_mono (μ := μ) (cp.mul billB).int (wb.mul billB).int (fun z =>
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (w0 z) (min_le_left _ _)) (f0 _))
  have loss : (∫ z,W z*φ (A Δ z) ∂μ) = ∫ z,W z*v Δ z ∂μ := by
    have e := payment Δ dH d0 keepD
    unfold pay at e
    change (∫ z,W z*(1-v Δ z) ∂μ) = _ at e
    simp_rw [mul_sub,mul_one] at e
    rw [integral_sub wb.int (wb.mul (vb Δ)).int] at e
    change (∫ z,W z*(1-c Δ z) ∂μ) = _
    simp_rw [mul_sub,mul_one]
    rw [integral_sub wb.int (wb.mul (cb Δ)).int]
    linarith only [e]
  rw [payment P pH p0 keepP,payment R rH r0 keepR,← loss]
  exact bound.trans (add_le_add_right relative _)

private theorem cap_layer_survivor_bm {β : ℝ} (β0 : 0 ≤ β)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (k : ℕ) :
    BM (nativeRepairSurvivor β H B U (fun _ => 1) k) := by
  unfold nativeRepairSurvivor
  apply (BM.const 1).mul
  have f (j : ℕ) : Measurable (fun z => |contourOdds (heldFramedMaskAction β H U (nativeFreeLayerCut H B j) z)|) :=
    (continuous_contourOdds.measurable.comp
      (held_framed_mask_action_bm β0 H U Um (nativeFreeLayerCut H B j)).1).abs
  refine ⟨Finset.measurable_prod _ (fun j _ => f j),1,fun z => ?_⟩
  rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))

private theorem cap_layer_survivor_nonneg {β : ℝ}
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (k : ℕ)
    (z : PairedHistory N a n) :
    0 ≤ nativeRepairSurvivor β H B U (fun _ => 1) k z := by
  unfold nativeRepairSurvivor
  exact mul_nonneg zero_le_one (Finset.prod_nonneg (fun _ _ => abs_nonneg _))

private theorem cap_layer_survivor_le_one {β : ℝ}
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (k : ℕ)
    (z : PairedHistory N a n) :
    nativeRepairSurvivor β H B U (fun _ => 1) k z ≤ 1 := by
  unfold nativeRepairSurvivor
  rw [one_mul]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))

private theorem cap_layer_survivor_antitone {β : ℝ}
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (z : PairedHistory N a n) :
    Antitone (fun k => nativeRepairSurvivor β H B U (fun _ => 1) k z) := by
  apply antitone_nat_of_succ_le
  intro k
  have h : nativeRepairSurvivor β H B U (fun _ => 1) (k+1) z =
      nativeRepairSurvivor β H B U (fun _ => 1) k z*
        |contourOdds (heldFramedMaskAction β H U (nativeFreeLayerCut H B k) z)| := by
    unfold nativeRepairSurvivor
    rw [Finset.prod_range_succ,mul_assoc]
  rw [h]
  exact mul_le_of_le_one_right (cap_layer_survivor_nonneg H B U k z)
    ((abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))

/-- The first-arrival index belongs to the later cap. Both caps
are still fresh at this stage. Any survivor lost between the start
of the block and this index already counts towards the payment. -/
theorem reciprocal_cap_first_arrival_payment
    {β : ℝ} (β0 : 0 ≤ β)
    {Fset : Finset (PinnedLink N a n)} (F : HeldShellForest Fset)
    (B P₁ P₂ : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (slice : ∀ e : Tile a n, (t,e) ∈ B)
    (later : ∀ v ∈ B, t.val ≤ v.1.val)
    (τ₁ τ₂ s : ℕ) (past : 0 < τ₁) (order : τ₁ ≤ τ₂) (inBlock : τ₂+s < t.val)
    (i₁ : ∀ v ∈ P₁, v.1.val = τ₁) (i₂ : ∀ v ∈ P₂, v.1.val = τ₂)
    (fresh₁ : Disjoint P₁ F.frameSupport) (fresh₂ : Disjoint P₂ F.frameSupport)
    {δ : ℝ} :
    let k := t.val-τ₂-1
    let H := F.frameSupport
    let U := F.onFrameSupport.frame
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := nativeRepairSurvivor β H B U (fun _ => 1)
    let P := P₁ ∆ P₂
    let L := nativeFreeLayerCut H B k
    let A := heldFramedMaskAction β H U
    δ ≤ (∫ z,W s z*(1-|contourOdds (A P z)|) ∂μ) →
    s ≤ k ∧ Disjoint P (H ∪ pinnedContourLayers B k) ∧
      δ ≤ ((∫ z,W s z ∂μ)-(∫ z,W (k+1) z ∂μ))+
        ∫ z,W k z*|contourOdds (A (P ∆ L) z)| ∂μ := by
  classical
  intro k H U μ W P L A paid
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have ks : s ≤ k := by dsimp [k]; omega
  have kt : τ₂+k < t.val := by dsimp [k]; omega
  have bore (v : PinnedLink N a n) (hv : v ∈ P) : 0 < v.1.val ∧ v.1.val ≤ τ₂ := by
    rcases Finset.mem_symmDiff.mp hv with h|h
    · rw [i₁ v h.1]
      exact ⟨past,order⟩
    · rw [i₂ v h.1]
      exact ⟨past.trans_le order,le_rfl⟩
  have pH : Disjoint P H :=
    (Finset.disjoint_union_left.mpr ⟨fresh₁,fresh₂⟩).mono_left Finset.symmDiff_subset_union
  have fresh : Disjoint P (H ∪ pinnedContourLayers B k) := by
    apply Finset.disjoint_left.mpr
    intro v hp hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.disjoint_left.mp pH hp h
    · have dt := (bore v hp).2
      have earlier : v.1.val ≤ t.val := by omega
      have h' := (pinned_layers_reach_before_terminal_slice B t slice later v earlier k).mp h
      omega
  have p0 (e : Tile a n) : (0,e) ∉ P := fun on => Nat.lt_irrefl 0 (bore _ on).1
  have l0 (e : Tile a n) : (0,e) ∉ L := by
    intro on
    obtain ⟨v,hv,_,dt⟩ :=
      pinned_contour_layers_time_witness B k (0,e) ((Finset.mem_sdiff.mp on).1)
    have lower := later v hv
    simp only [Fin.val_zero,zero_add] at dt
    omega
  have lH : Disjoint L H := Finset.disjoint_left.mpr fun _ on off =>
    (Finset.mem_sdiff.mp on).2 off
  have keepP (z : PairedHistory N a n) : W k (exchangeHeldFramedLinks H U P z) = W k z := by
    apply native_repair_survivor_congr_on_held β H B U (fun _ => 1) k _ z rfl
    intro v hv
    exact framed_exchange_link_fixed_off_mask H P U pH p0 v
      (fun h => Finset.disjoint_left.mp fresh h hv) z
  have keepL (z : PairedHistory N a n) : W k (exchangeHeldFramedLinks H U L z) = W k z := by
    unfold W nativeRepairSurvivor
    apply congrArg (1 * ·)
    apply Finset.prod_congr rfl
    intro j hj
    rw [held_framed_layer_action_fixed_by_later_cut H B L U (Finset.mem_range.mp hj)
      (subset_refl _) l0 lH z (fun v hv => F.frameSupport_agrees z v hv)]
  have wb (i : ℕ) : BM (W i) := cap_layer_survivor_bm β0 H B U
    F.onFrameSupport.continuous_frame.measurable i
  have w0 (i : ℕ) (z) : 0 ≤ W i z := cap_layer_survivor_nonneg H B U i z
  have w1 (i : ℕ) (z) : W i z ≤ 1 := cap_layer_survivor_le_one H B U i z
  have relay := held_framed_survivor_payment_sub_le_relative_rejection β0 H P L U
    F.onFrameSupport.continuous_frame.measurable pH lH p0 l0 (W k) (wb k) (w0 k) (w1 k) keepP keepL
  have qB (S : Finset (PinnedLink N a n)) : BM (fun z => |contourOdds (A S z)|) := by
    have a := held_framed_mask_action_bm β0 H U F.onFrameSupport.continuous_frame.measurable S
    refine ⟨(continuous_contourOdds.measurable.comp a.1).abs,1,fun z => ?_⟩
    rw [abs_abs]
    exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  let weight (S : Finset (PinnedLink N a n)) (z : PairedHistory N a n) :=
    1-|contourOdds (A S z)|
  have bb (S) : BM (weight S) := (BM.const 1).sub (qB S)
  have lost (z : PairedHistory N a n) :
      W s z*weight P z ≤ W k z*weight P z+(W s z-W k z) := by
    have h := cap_layer_survivor_antitone (β := β) H B U z ks
    have c : weight P z ≤ 1 := sub_le_self _ (abs_nonneg _)
    have comp := mul_le_of_le_one_right (sub_nonneg.mpr h) c
    linarith only [comp]
  have deb := integral_mono (μ := μ) ((wb s).mul (bb P)).int
    (((wb k).mul (bb P)).int.add ((wb s).int.sub (wb k).int)) lost
  change (∫ z,W s z*weight P z ∂μ) ≤ ∫ z,W k z*weight P z+(W s z-W k z) ∂μ at deb
  rw [integral_add (f := fun z => W k z*weight P z) (g := fun z => W s z-W k z)
    (((wb k).mul (bb P)).int) ((wb s).int.sub (wb k).int),
    integral_sub (f := W s) (g := W k) (wb s).int (wb k).int] at deb
  have step (z : PairedHistory N a n) : W k z*weight L z = W k z-W (k+1) z := by
    unfold weight
    have update : W (k+1) z = W k z*|contourOdds (A L z)| := by
      unfold W nativeRepairSurvivor
      rw [Finset.prod_range_succ,mul_assoc]
    rw [update,mul_sub,mul_one]
  have cap : (∫ z,W k z*weight L z ∂μ) = (∫ z,W k z ∂μ)-(∫ z,W (k+1) z ∂μ) := by
    simp_rw [step,integral_sub (wb k).int (wb (k+1)).int]
  change (∫ z,W k z*weight P z ∂μ) ≤
    (∫ z,W k z*weight L z ∂μ)+(∫ z,W k z*|contourOdds (A (P ∆ L) z)| ∂μ) at relay
  rw [cap] at relay
  refine ⟨ks,fresh,?_⟩
  change δ ≤ (∫ z,W s z*weight P z ∂μ) at paid
  linarith only [paid,deb,relay]

open PisotSpec.Subst in
/-- Select the reciprocal pair at the beginning of a dated block.
Its later cap determines the first-arrival layer. The actual loss
while waiting for that layer is credited on the original survivor. -/
theorem pisot_reciprocal_caps_assigned_to_layer
    (σ : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly lambda)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover))
    (L J : Type*) [Fintype L] [Fintype J] (capSize : ℕ)
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    ∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (F : HeldShellForest S),
          let H := F.frameSupport
          let U := F.onFrameSupport.frame
          NativeChartSurvivorBudget H Chart U (debit*lambda^m) ∧
          ∀ (seed : Finset (PinnedLink N a n)) (terminal : Fin (N+1)),
            (∀ e : Tile a n, (terminal,e) ∈ seed) →
            (∀ v ∈ seed, terminal.val ≤ v.1.val) →
          ∀ (first stop : ℕ) (dates : Fin M → ℕ)
            (caps : Fin M → Finset (PinnedLink N a n))
            (_ports : ∀ j, L ≃ ↥(nativeCutReadSupport (caps j)))
            (_faces : ∀ j, J ≃ ↥(pinnedCutInteractions (caps j))),
            (∀ j, 0 < dates j ∧ dates j+first < terminal.val ∧ terminal.val ≤ dates j+stop) →
            (∀ i j, i < j → dates i+1 < dates j) →
            (∀ j v, v ∈ caps j → v.1.val = dates j) →
            (∀ j, caps j ⊆ Chart \ H) →
            (∀ j, (caps j).card ≤ capSize) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              let W := nativeRepairSurvivor β H seed U (fun _ => 1)
              let A := heldFramedMaskAction β H U
              η ≤ ∫ z,W first z ∂μ →
                ∃ i j : Fin M, i < j ∧
                  let k := terminal.val-dates j-1
                  let P := caps i ∆ caps j
                  let R := nativeFreeLayerCut H seed k
                  first ≤ k ∧ k < stop ∧ Disjoint P (H ∪ pinnedContourLayers seed k) ∧
                    δ ≤ ((∫ z,W first z ∂μ)-(∫ z,W (k+1) z ∂μ))+
                      ∫ z,W k z*|contourOdds (A (P ∆ R) z)| ∂μ := by
  classical
  obtain ⟨M,depth,δ,M0,δ0,place⟩ :=
    pisot_native_complete_cap_forced_match σ pisot irr lengths a E L J capSize η ε debit η0 ε0 debit0
  let pay := δ*Real.exp (-(2*(Fintype.card J:ℝ)*ε))
  have pay0 : 0 < pay := mul_pos δ0 (Real.exp_pos _)
  refine ⟨M,depth,pay,M0,pay0,fun m hm margin => ?_⟩
  obtain ⟨origin,Lm,native⟩ := place m hm margin
  refine ⟨origin,Lm,fun n N hn hN inside => ?_⟩
  intro Chart
  obtain ⟨S,F,budget,force⟩ := native n N hn hN inside
  refine ⟨S,F,budget,?_⟩
  let H := F.frameSupport
  let U := F.onFrameSupport.frame
  intro seed terminal slice later first stop dates caps ports faces datesOK spaced time fit cap β β1 μ W A live
  have fresh (j) : caps j ⊆ Chart \ (H ∪ pinnedContourLayers seed first) := by
    intro v hv
    have fitv := Finset.mem_sdiff.mp (fit j hv)
    refine Finset.mem_sdiff.mpr ⟨fitv.1,?_⟩
    intro h
    rcases Finset.mem_union.mp h with hH|hL
    · exact fitv.2 hH
    · have past : v.1.val ≤ terminal.val := by have := (datesOK j).2.1; rw [time j v hv]; omega
      have early := (pinned_layers_reach_before_terminal_slice seed terminal slice later v past first).mp hL
      rw [time j v hv] at early
      exact (not_le_of_gt (datesOK j).2.1) early
  have apart (i j : Fin M) (lt : i < j) (x) (hx : x ∈ caps i) (y) (hy : y ∈ caps j) :
      x.1.val+1 < y.1.val := by
    rw [time i x hx,time j y hy]
    exact spaced i j lt
  obtain ⟨i,j,lt,G,Gm,close,signal,common,payment⟩ :=
    force seed first caps ports faces fresh cap apart β1 live
  have hi : Disjoint (caps i) H :=
    Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (fit i h)).2
  have hj : Disjoint (caps j) H :=
    Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (fit j h)).2
  have order : dates i ≤ dates j := by have h := spaced i j lt; omega
  have recut (z : PairedHistory N a n) :
      W first z*(1-|contourOdds (A (caps i ∆ caps j) z)|) =
        W first z-W first z*|contourOdds (A (caps i ∆ caps j) z)| := by ring
  have β0 := zero_le_one.trans β1
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have wb := cap_layer_survivor_bm β0 H seed U F.onFrameSupport.continuous_frame.measurable first
  have oddsB : BM (fun z => |contourOdds (A (caps i ∆ caps j) z)|) :=
    ⟨(continuous_contourOdds.measurable.comp (held_framed_mask_action_bm β0 H U
      F.onFrameSupport.continuous_frame.measurable (caps i ∆ caps j)).1).abs,1,fun z => by
        rw [abs_abs]
        exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  have paid : pay ≤ (∫ z,W first z*(1-|contourOdds (A (caps i ∆ caps j) z)|) ∂μ) := by
    simp_rw [recut]
    rw [integral_sub wb.int (wb.mul oddsB).int]
    change (∫ z,W first z*|contourOdds (A (caps i ∆ caps j) z)| ∂μ)+pay ≤ ∫ z,W first z ∂μ at payment
    linarith only [payment]
  have ⟨start,freshK,rel⟩ := reciprocal_cap_first_arrival_payment β0 F seed (caps i) (caps j)
    terminal slice later (dates i) (dates j) first (datesOK i).1 order (datesOK j).2.1
    (time i) (time j) hi hj paid
  exact ⟨i,j,lt,start,by have := (datesOK j).2.2; have := (datesOK j).2.1; omega,freshK,rel⟩

/-- The block payments add on the original survivor. Each piece of
survivor loss is counted once by its interval of native layers. -/
theorem cap_block_schedule_total_recut_lower {β : ℝ} (β0 : 0 ≤ β)
    (H B : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) {ι : Type*} (I : Finset ι)
    (first last : ι → ℕ) (P : ι → Finset (PinnedLink N a n)) (M : ℕ) (δ : ℝ)
    (range : ∀ i ∈ I, first i ≤ last i ∧ last i < M)
    (apart : (↑I : Set ι).PairwiseDisjoint (fun i => Finset.Ico (first i) (last i+1))) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := nativeRepairSurvivor β H B U (fun _ => 1)
    let A := heldFramedMaskAction β H U
    let bill (i : ι) := ∫ z,W (last i) z*|contourOdds (A (P i ∆ nativeFreeLayerCut H B (last i)) z)| ∂μ
    (∀ i ∈ I, δ ≤ ((∫ z,W (first i) z ∂μ)-(∫ z,W (last i+1) z ∂μ))+bill i) →
      δ*(I.card:ℝ) ≤ 1-(∫ z,W M z ∂μ)+∑ i ∈ I,bill i := by
  classical
  intro μ W A bill paid
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let mass (k : ℕ) := ∫ z,W k z ∂μ
  let drop (k : ℕ) := mass k-mass (k+1)
  let block (i : ι) := Finset.Ico (first i) (last i+1)
  have mono : Antitone mass := fun i j h =>
    integral_mono (cap_layer_survivor_bm β0 H B U Um j).int
      (cap_layer_survivor_bm β0 H B U Um i).int (fun z => cap_layer_survivor_antitone H B U z h)
  have all : I.biUnion block ⊆ Finset.range M := by
    intro x hx
    obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hx
    have h := (Finset.mem_Ico.mp mem).2
    exact Finset.mem_range.mpr (by have := (range i hi).2; omega)
  have cut (i) (hi : i ∈ I) : (∑ k ∈ block i,drop k) = mass (first i)-mass (last i+1) := by
    have e := PisotSpec.RecurrentLoops.sum_Ico_tel mass
      (i := first i) (j := last i+1) (Nat.le_succ_of_le (range i hi).1)
    unfold block drop
    simp_rw [← neg_sub (mass (_+1)) (mass _)]
    rw [Finset.sum_neg_distrib,e,neg_sub]
  have telescoped (m) : (∑ j ∈ Finset.range m,drop j) = mass 0-mass m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; unfold drop; ring
  have budget : (∑ i ∈ I,(mass (first i)-mass (last i+1))) ≤ 1-mass M := by
    have bound := Finset.sum_le_sum_of_subset_of_nonneg all
      (fun j _ _ => sub_nonneg.mpr (mono (Nat.le_succ j)))
    rw [Finset.sum_biUnion apart,telescoped] at bound
    have b : mass 0 = 1 := by simp [mass,W,nativeRepairSurvivor]
    rw [b] at bound
    apply le_trans _ bound
    exact le_of_eq (Finset.sum_congr rfl (fun i hi => (cut i hi).symm))
  have h := Finset.sum_le_sum paid
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at h
  have q := h.trans (add_le_add_left budget _)
  simpa only [mul_comm (I.card:ℝ) δ] using q

/-- Charge the cap recuts using the forest that selected the caps.
The marked chart loss is paid once and the signed exterior term
keeps the survivor of the particular assigned native layer. -/
theorem native_reciprocal_recut_total_le_chart_and_exterior {β : ℝ} (β1 : 1 ≤ β)
    (H B Chart : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (amount : ℝ) (budget : NativeChartSurvivorBudget H Chart U amount)
    (M : ℕ) (k : ℕ → ℕ) (P : ℕ → Finset (PinnedLink N a n))
    (fit : ∀ j < M, P j ⊆ Chart \ H)
    (separated : ∀ i < M, ∀ j < M, i ≠ j → Disjoint (P i) (P j))
    (guard : ∀ j < M, ∀ e : Tile a n, (Fin.last N,e) ∉ P j ∪ pinnedContourLayers B (k j)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := nativeRepairSurvivor β H B U (fun _ => 1)
    let A := heldFramedMaskAction β H U
    let D j := P j ∆ nativeFreeLayerCut H B (k j)
    (∑ j ∈ Finset.range M,∫ z,W (k j) z*|contourOdds (A (D j) z)| ∂μ) ≤
      amount+∑ j ∈ Finset.range M,∫ z,W (k j) z*|nativeFramedExteriorAction β H (P j) (D j) U z| ∂μ := by
  classical
  intro μ W A D
  have β0 := zero_le_one.trans β1
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have h (j) (hj : j < M) : Disjoint (P j) H :=
    Finset.disjoint_left.mpr fun _ mem hi => (Finset.mem_sdiff.mp (fit j hj mem)).2 hi
  have cap (j) (hj : j < M) (e : Tile a n) : (Fin.last N,e) ∉ D j := by
    intro on
    rcases Finset.mem_symmDiff.mp on with inP|inL
    · exact guard j hj e (Finset.mem_union_left _ inP.1)
    · exact guard j hj e (Finset.mem_union_right _ (Finset.mem_sdiff.mp inL.1).1)
  have paid := budget D P M (fun j hj => (fit j hj).trans Finset.sdiff_subset)
    h separated cap β1 (fun j => W (k j))
    (fun j _ => cap_layer_survivor_bm β0 H B U Um (k j))
    (fun j => cap_layer_survivor_nonneg H B U (k j)) (fun j => cap_layer_survivor_le_one H B U (k j))
  refine (Finset.sum_le_sum ?_).trans paid
  intro j _
  have aB := held_framed_mask_action_bm β0 H U Um (D j)
  obtain ⟨C,ac⟩ := aB.2
  have vB : BM (fun z => |A (D j) z|) :=
    ⟨aB.1.abs,C,fun z => by simpa only [abs_abs] using ac z⟩
  have qB : BM (fun z => |contourOdds (A (D j) z)|) :=
    ⟨(continuous_contourOdds.measurable.comp aB.1).abs,1,fun z => by
      rw [abs_abs]
      exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  have wB := cap_layer_survivor_bm β0 H B U Um (k j)
  exact integral_mono (μ := μ) (wB.mul qB).int (wB.mul vB).int fun z =>
    mul_le_mul_of_nonneg_left ((abs_contourOdds_le _).trans (by
      linarith only [Real.add_one_le_exp (-|A (D j) z|)]))
      (cap_layer_survivor_nonneg H B U (k j) z)

/-- Combine the selected cap payments and the complete chart bill
in one inequality for the original survivor. The only remaining
term is the signed exterior action on the selected physical layers. -/
theorem native_dated_cap_sweep_bound {β : ℝ} (β1 : 1 ≤ β)
    (H B Chart : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (amount δ : ℝ) (budget : NativeChartSurvivorBudget H Chart U amount)
    (groups layers : ℕ) (first last : ℕ → ℕ) (P : ℕ → Finset (PinnedLink N a n))
    (range : ∀ j < groups, first j ≤ last j ∧ last j < layers)
    (apart : (↑(Finset.range groups) : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Ico (first j) (last j+1)))
    (fit : ∀ j < groups, P j ⊆ Chart \ H)
    (owned : ∀ i < groups, ∀ j < groups, i ≠ j → Disjoint (P i) (P j))
    (guard : ∀ j < groups, ∀ e : Tile a n, (Fin.last N,e) ∉ P j ∪ pinnedContourLayers B (last j)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := nativeRepairSurvivor β H B U (fun _ => 1)
    let A := heldFramedMaskAction β H U
    let D j := P j ∆ nativeFreeLayerCut H B (last j)
    (∀ j < groups,
      δ ≤ ((∫ z,W (first j) z ∂μ)-(∫ z,W (last j+1) z ∂μ))+
        ∫ z,W (last j) z*|contourOdds (A (D j) z)| ∂μ) →
    (∫ z,W layers z ∂μ)+δ*(groups:ℝ) ≤ 1+amount+
      ∑ j ∈ Finset.range groups,∫ z,W (last j) z*|nativeFramedExteriorAction β H (P j) (D j) U z| ∂μ := by
  intro μ W A D paid
  have count := cap_block_schedule_total_recut_lower (zero_le_one.trans β1) H B U Um
    (Finset.range groups) first last P layers δ (fun j hj => range j (Finset.mem_range.mp hj))
    apart (fun j hj => paid j (Finset.mem_range.mp hj))
  rw [Finset.card_range] at count
  have cost := native_reciprocal_recut_total_le_chart_and_exterior β1 H B Chart U Um
    amount budget groups last P fit owned guard
  linarith only [count,cost]

/-- A chart cap preserves the exterior crossing roster. Individual
charges on faces with a chart port can also see the changed port. -/
theorem reciprocal_recut_exterior_roster_eq
    (H G P R : Finset (PinnedLink N a n)) (fit : P ⊆ G) :
    pinnedCutInteractionsOffMatches (H ∪ G) (P ∆ R) =
      pinnedCutInteractionsOffMatches (H ∪ G) R := by
  classical
  ext i
  have same (v) (hv : v ∈ pinnedUnmatchedSupport (H ∪ G) i) :
      v ∈ P ∆ R ↔ v ∈ R := by
    have off : v ∉ P := fun on => (Finset.mem_sdiff.mp hv).2
      (Finset.mem_union_right _ (fit on))
    simp [Finset.mem_symmDiff,off]
  constructor <;> intro h
  · obtain ⟨_,⟨v,hv,inP⟩,w,hw,out⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨v,hv,(same v hv).mp inP⟩,
      w,hw,fun he => out ((same w hw).mpr he)⟩
  · obtain ⟨_,⟨v,hv,inR⟩,w,hw,out⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨v,hv,(same v hv).mpr inR⟩,
      w,hw,fun he => out ((same w hw).mp he)⟩

/-- If the entire face is outside the cap, its original physical
charge is copied exactly to the relative exchange. -/
theorem reciprocal_recut_keeps_charge_off_cap
    (β : ℝ) (P R : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n)
    (off : Disjoint P (pinnedInteractionSupport i)) (z : PairedHistory N a n) :
    pinnedInteractionLogCharge β z.1 z.2 (P ∆ R) i =
      pinnedInteractionLogCharge β z.1 z.2 R i := by
  classical
  apply pinned_interaction_log_charge_eq_of_unmatched_colors β (H := ∅) i (by simp)
  apply Or.inl
  intro v hv
  have no : v ∉ P := fun on => Finset.disjoint_left.mp off on (Finset.mem_sdiff.mp hv).1
  simp [Finset.mem_symmDiff,no]

/-- A complete column untouched by the chart still crosses the
full relative cut at its first-arrival date. -/
theorem full_slice_recut_unmarked_column_ownership
    (H B G P : Finset (PinnedLink N a n)) (fit : P ⊆ G)
    (t : Fin (N+1)) (slice : ∀ e : Tile a n, (t,e) ∈ B)
    (last : ∀ v ∈ B, t.val ≤ v.1.val) (τ : Fin N) (ht : τ.val < t.val)
    (e : Tile a n) (clear : e ∉ (H ∪ G).image Prod.snd) :
    let k := t.val-τ.val-1
    let D := P ∆ nativeFreeLayerCut H B k
    (τ.succ,e) ∈ D ∧ (τ.castSucc,e) ∉ D := by
  classical
  intro k D
  have arrive : τ.val+1+k = t.val := by dsimp [k]; omega
  have before : τ.val+k < t.val := by omega
  have off (j : Fin (N+1)) : (j,e) ∉ H ∪ G := fun h =>
    clear (Finset.mem_image_of_mem Prod.snd h)
  have clearP (j : Fin (N+1)) : (j,e) ∉ P := fun h => off j (Finset.mem_union_right _ (fit h))
  have clearH (j : Fin (N+1)) : (j,e) ∉ H := fun h => off j (Finset.mem_union_left _ h)
  have earlier : (τ.castSucc,e) ∉ pinnedContourLayers B k := by
    intro h
    have ge := (pinned_layers_reach_before_terminal_slice B t slice last _ (by exact ht.le) k).mp h
    exact not_le_of_gt before ge
  have atFront : (τ.succ,e) ∈ pinnedContourLayers B k :=
    (pinned_layers_reach_before_terminal_slice B t slice last _ (by exact Nat.succ_le_of_lt ht) k).mpr
      (by exact arrive.ge)
  have p : (τ.succ,e) ∈ D :=
    Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨atFront,clearH _⟩,clearP _⟩)
  have q : (τ.castSucc,e) ∉ D := by
    intro h
    exact (Finset.mem_symmDiff.mp h).elim (fun h => clearP _ h.1)
      (fun h => earlier (Finset.mem_sdiff.mp h.1).1)
  exact ⟨p,q⟩

/-- In the whole-terminal-slice placement, a chart-supported cap
pair leaves every temporal column outside the held and marked
spatial addresses crossing the relative cut at its first arrival. -/
theorem full_slice_cap_recut_keeps_exterior_front
    (H B G P : Finset (PinnedLink N a n)) (fit : P ⊆ G)
    (t : Fin (N+1)) (slice : ∀ e : Tile a n, (t,e) ∈ B)
    (last : ∀ v ∈ B, t.val ≤ v.1.val) (τ : Fin N) (ht : τ.val < t.val) :
    let k := t.val-τ.val-1
    let D := P ∆ nativeFreeLayerCut H B k
    let marked := (H ∪ G).image Prod.snd
    Fintype.card (Tile a n) ≤
      (pinnedCutInteractionsOffMatches (H ∪ G) D).card+marked.card := by
  classical
  intro k D marked
  let face : Tile a n ↪ PinnedInteraction N a n :=
    ⟨fun e => .inr (τ,.inl e),fun x y h => by simpa using h⟩
  let openCols := (Finset.univ : Finset (Tile a n)) \ marked
  have on (e : Tile a n) (he : e ∈ openCols) : face e ∈ pinnedCutInteractionsOffMatches (H ∪ G) D := by
    have clear (j : Fin (N+1)) : (j,e) ∉ H ∪ G := fun h =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_image_of_mem Prod.snd h)
    obtain ⟨p,q⟩ := full_slice_recut_unmarked_column_ownership H B G P fit t slice last τ ht e
      (Finset.mem_sdiff.mp he).2
    have key (j : Fin (N+1)) (h : j = τ.succ ∨ j = τ.castSucc) :
        (j,e) ∈ pinnedInteractionSupport (face e) := by
      change (j,e) ∈ ({(τ.castSucc,e),(τ.succ,e)} : Finset (PinnedLink N a n))
      rcases h with rfl|rfl <;> simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(τ.succ,e),Finset.mem_sdiff.mpr ⟨key _ (Or.inl rfl),clear _⟩,p⟩,
      (τ.castSucc,e),Finset.mem_sdiff.mpr ⟨key _ (Or.inr rfl),clear _⟩,q⟩
  have sub : openCols.map face ⊆ pinnedCutInteractionsOffMatches (H ∪ G) D := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hi
    exact on e he
  have count : openCols.card ≤ (pinnedCutInteractionsOffMatches (H ∪ G) D).card := by
    simpa only [Finset.card_map] using Finset.card_le_card sub
  have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ marked)
  change openCols.card+marked.card = (Finset.univ : Finset (Tile a n)).card at total
  rw [Finset.card_univ] at total
  exact (le_of_eq total.symm).trans (Nat.add_le_add_right count _)


/-- A temporal straddler at a row unseen by the held frame forces
rejection on a positive part of the original law. The bound holds
with any retained weight between zero and one. -/
theorem exposed_temporal_recut_rejection_on_survivor
    (hn : 2 ≤ n.val) {β : ℝ} (β1 : 1 ≤ β)
    (H D : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (vac : ∀ e : Tile a n, (Fin.last N,e) ∉ D)
    (j : Fin N) (e : Tile a n)
    (unseen : rowUnseenByHeldFrame H e.1)
    (nonloop : forward a e.1 e.2 ≠ e.1)
    (cross : ((j.castSucc,e) ∈ D ↔ (j.succ,e) ∉ D))
    (W : PairedHistory N a n → ℝ) (wb : BM W)
    (w0 : ∀ z, 0 ≤ W z) (w1 : ∀ z, W z ≤ 1) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U D
    contourOdds β*((∫ z,W z ∂μ)-1/2-
      (4*(pinnedCutInteractions D).card*wilsonVacuumLocalThermalConstant a)/β) ≤
      ∫ z,W z*|contourOdds (A z)| ∂μ := by
  classical
  intro μ A
  have β0 := zero_le_one.trans β1
  have βp := zero_lt_one.trans_le β1
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let J := pinnedCutInteractions D
  let price (z : PairedHistory N a n) := ∑ l ∈ J,pinnedPairPlaquettePrice z.1 z.2 l
  obtain ⟨T,stationary,paired⟩ := exposed_temporal_recut_repaint_pair_bound β0 H D U vac j e unseen nonloop cross
  have pB : BM price := by
    unfold price
    choose C cb using fun l : PinnedInteraction N a n => (pinned_pair_plaquette_price_bm l).2
    exact ⟨Finset.measurable_sum _ (fun l _ => (pinned_pair_plaquette_price_bm l).1),
      ∑ l ∈ J,C l,fun z => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun l _ => cb l z))⟩
  have p0 (z : PairedHistory N a n) : 0 ≤ price z := by
    unfold price
    apply Finset.sum_nonneg
    intro l _
    rcases l with _|⟨j,e|f|f⟩
    · exact le_rfl
    all_goals exact add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1
  have mean : (∫ z,price z ∂μ) ≤ (8*(J.card:ℝ)*wilsonVacuumLocalThermalConstant a)/β := by
    apply (le_div_iff₀ βp).mpr
    unfold price
    rw [integral_finsetSum _ (fun l _ => (pinned_pair_plaquette_price_bm l).int),Finset.sum_mul]
    have each (l : PinnedInteraction N a n) (hl : l ∈ J) :
        (∫ z,pinnedPairPlaquettePrice z.1 z.2 l ∂μ)*β ≤ 8*wilsonVacuumLocalThermalConstant a := by
      rw [mul_comm]
      exact buffered_cut_fast_thermal hn β1 D vac l hl
    refine (Finset.sum_le_sum each).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    ring
  let G := {z : PairedHistory N a n | price z ≤ 1}
  let K := {z : PairedHistory N a n | β ≤ A z}
  have Gm : MeasurableSet G := measurableSet_le pB.1 measurable_const
  have Ab : BM A := held_framed_mask_action_bm β0 H U Um D
  have Km : MeasurableSet K := measurableSet_le measurable_const Ab.1
  have crossing (z : PairedHistory N a n) (hz : z ∈ G) : z ∈ K ∪ T ⁻¹' K := by
    have r : 4*β-2*β*price z ≤ A z+A (T z) := paired z
    by_contra h
    rw [Set.mem_union,not_or] at h
    obtain ⟨h₁,h₂⟩ := h
    change ¬ β ≤ A z at h₁
    change ¬ β ≤ A (T z) at h₂
    have h₃ : price z ≤ 1 := hz
    have left := mul_le_mul_of_nonneg_left h₃ β0
    linarith only [r,lt_of_not_ge h₁,lt_of_not_ge h₂,left]
  have Gbad : μ.real Gᶜ ≤ (8*(J.card:ℝ)*wilsonVacuumLocalThermalConstant a)/β := by
    have sub : Gᶜ ⊆ {z | (1:ℝ) ≤ price z} := by
      intro z hz
      change ¬ price z ≤ 1 at hz
      exact (lt_of_not_ge hz).le
    have mark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Eventually.of_forall p0) pB.int 1
    rw [one_mul] at mark
    exact (measureReal_mono sub).trans (mark.trans mean)
  have KmLow : 1/2-(4*(J.card:ℝ)*wilsonVacuumLocalThermalConstant a)/β ≤ μ.real K := by
    have sub := measureReal_mono (μ := μ) crossing
    have area := measureReal_union_le (μ := μ) K (T ⁻¹' K)
    have same : μ.real (T ⁻¹' K) = μ.real K := by
      unfold Measure.real
      rw [← Measure.map_apply stationary.measurable Km,stationary.map_eq]
    rw [same] at area
    rw [measureReal_compl Gm,probReal_univ] at Gbad
    have two : (8*(J.card:ℝ)*wilsonVacuumLocalThermalConstant a)/β =
        2*((4*(J.card:ℝ)*wilsonVacuumLocalThermalConstant a)/β) := by ring
    rw [two] at Gbad
    linarith only [sub,area,Gbad]
  let qβ := contourOdds β
  have qβ0 : 0 ≤ qβ := div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr β0))) (by positivity)
  have odds (z : PairedHistory N a n) (hz : z ∈ K) : qβ ≤ |contourOdds (A z)| := by
    have h : Real.exp (-A z) ≤ Real.exp (-β) := Real.exp_le_exp.mpr (neg_le_neg hz)
    have ratio : qβ ≤ contourOdds (A z) := by
      unfold qβ contourOdds
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [h]
    exact ratio.trans (le_abs_self _)
  have qB : BM (fun z => |contourOdds (A z)|) :=
    ⟨(continuous_contourOdds.measurable.comp Ab.1).abs,1,fun z => by
      rw [abs_abs]
      exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  have kept : (∫ z,W z ∂μ)-1+μ.real K ≤ ∫ z in K,W z ∂μ := by
    have compl := setIntegral_mono_on (μ := μ) wb.int.integrableOn
      (integrable_const (1:ℝ)).integrableOn Km.compl (fun z _ => w1 z)
    rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_compl Km,probReal_univ] at compl
    have eq := integral_add_compl Km (wb.int (μ := μ))
    linarith only [compl,eq]
  have floor : ((∫ z,W z ∂μ)-1)+(1/2-(4*(J.card:ℝ)*wilsonVacuumLocalThermalConstant a)/β) ≤
      ∫ z in K,W z ∂μ := by linarith only [KmLow,kept]
  have step := setIntegral_mono_on (μ := μ) (wb.int.const_mul qβ).integrableOn
    (wb.mul qB).int.integrableOn Km
      (fun z hz => by simpa only [mul_comm qβ] using mul_le_mul_of_nonneg_left (odds z hz) (w0 z))
  rw [integral_const_mul] at step
  have all := setIntegral_le_integral (μ := μ) (s := K) (wb.mul qB).int
    (Eventually.of_forall (fun z => mul_nonneg (w0 z) (abs_nonneg _)))
  change qβ*((∫ z,W z ∂μ)-1/2-(4*(J.card:ℝ)*wilsonVacuumLocalThermalConstant a)/β) ≤ _
  have eq : (∫ z,W z ∂μ)-1/2-(4*(J.card:ℝ)*wilsonVacuumLocalThermalConstant a)/β =
    ((∫ z,W z ∂μ)-1)+(1/2-(4*(J.card:ℝ)*wilsonVacuumLocalThermalConstant a)/β) := by ring
  rw [eq]
  exact (mul_le_mul_of_nonneg_left floor qβ0).trans (step.trans all)

/-- Apply the exposed-row estimate to the same first-arrival recut
and its actual native survivor. -/
theorem full_slice_cap_survivor_bill_lower
    (hn : 2 ≤ n.val) {β : ℝ} (β1 : 1 ≤ β)
    (H B G P : Finset (PinnedLink N a n)) (fit : P ⊆ G)
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (t : Fin (N+1)) (slice : ∀ e : Tile a n, (t,e) ∈ B)
    (last : ∀ v ∈ B, t.val ≤ v.1.val) (τ : Fin N) (ht : τ.val < t.val)
    (e : Tile a n) (clear : e ∉ (H ∪ G).image Prod.snd)
    (unseen : rowUnseenByHeldFrame H e.1) (nonloop : forward a e.1 e.2 ≠ e.1) :
    let k := t.val-τ.val-1
    let D := P ∆ nativeFreeLayerCut H B k
    (∀ f : Tile a n, (Fin.last N,f) ∉ D) →
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    let W := nativeRepairSurvivor β H B U (fun _ => 1) k
    contourOdds β*((∫ z,W z ∂μ)-1/2-
      (4*(pinnedCutInteractions D).card*wilsonVacuumLocalThermalConstant a)/β) ≤
      ∫ z,W z*|contourOdds (A D z)| ∂μ := by
  intro k D guard μ A W
  obtain ⟨on,off⟩ := full_slice_recut_unmarked_column_ownership H B G P fit t slice last τ ht e clear
  have crosses : ((τ.castSucc,e) ∈ D ↔ (τ.succ,e) ∉ D) := by
    change (τ.succ,e) ∈ D at on
    change (τ.castSucc,e) ∉ D at off
    simp [on,off]
  exact exposed_temporal_recut_rejection_on_survivor hn β1 H D U Um guard τ e unseen nonloop crosses W
    (cap_layer_survivor_bm (zero_le_one.trans β1) H B U Um k)
    (cap_layer_survivor_nonneg H B U k) (cap_layer_survivor_le_one H B U k)

/-- An exposed column can make the survivor's relative bill order
one even though the two reference caps have bounded width. -/
theorem full_slice_cap_exposed_bill_ge_sixteenth
    (hn : 2 ≤ n.val) {β : ℝ} (β1 : 1 ≤ β) (temperature : Real.exp (-β) ≤ 1/3)
    (H B G P : Finset (PinnedLink N a n)) (fit : P ⊆ G)
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (t : Fin (N+1)) (slice : ∀ e : Tile a n, (t,e) ∈ B)
    (last : ∀ v ∈ B, t.val ≤ v.1.val) (τ : Fin N) (ht : τ.val < t.val)
    (e : Tile a n) (clear : e ∉ (H ∪ G).image Prod.snd)
    (unseen : rowUnseenByHeldFrame H e.1) (nonloop : forward a e.1 e.2 ≠ e.1) :
    let k := t.val-τ.val-1
    let D := P ∆ nativeFreeLayerCut H B k
    (∀ f : Tile a n, (Fin.last N,f) ∉ D) →
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    let W := nativeRepairSurvivor β H B U (fun _ => 1) k
    (3/4:ℝ) ≤ (∫ z,W z ∂μ) →
    (4*(pinnedCutInteractions D).card*wilsonVacuumLocalThermalConstant a)/β ≤ 1/8 →
    (1/16:ℝ) ≤ ∫ z,W z*|contourOdds (A D z)| ∂μ := by
  intro k D guard μ A W mass heat
  have old := full_slice_cap_survivor_bill_lower hn β1 H B G P fit U Um t slice last τ ht
    e clear unseen nonloop guard
  change contourOdds β*((∫ z,W z ∂μ)-1/2-
    (4*(pinnedCutInteractions D).card*wilsonVacuumLocalThermalConstant a)/β) ≤
    ∫ z,W z*|contourOdds (A D z)| ∂μ at old
  have odds : (1/2:ℝ) ≤ contourOdds β := by
    unfold contourOdds
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [temperature]
  have rem : (1/8:ℝ) ≤ (∫ z,W z ∂μ)-1/2-
      (4*(pinnedCutInteractions D).card*wilsonVacuumLocalThermalConstant a)/β := by
    linarith only [mass,heat]
  exact (mul_le_mul odds rem (by norm_num) (by linarith only [odds])).trans' (by norm_num)
    |>.trans old

/-- Pisot `Comp.row`: when the relative cap/layer masks are sets of chart
rows off the held frame, and different caps have disjoint masks, the
chart budget pays the whole recut. Each mask is its own mark set, so its
exterior roster is empty and no exterior action remains. -/
theorem native_row_recut_total_le_chart {β : ℝ} (β1 : 1 ≤ β)
    (H B Chart : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (amount : ℝ) (budget : NativeChartSurvivorBudget H Chart U amount)
    (M : ℕ) (k : ℕ → ℕ) (P : ℕ → Finset (PinnedLink N a n))
    (rows : ∀ j < M, P j ∆ nativeFreeLayerCut H B (k j) ⊆ Chart \ H)
    (apart : ∀ i < M, ∀ j < M, i ≠ j →
      Disjoint (P i ∆ nativeFreeLayerCut H B (k i)) (P j ∆ nativeFreeLayerCut H B (k j)))
    (guard : ∀ j < M, ∀ e : Tile a n, (Fin.last N,e) ∉ P j ∪ pinnedContourLayers B (k j)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := nativeRepairSurvivor β H B U (fun _ => 1)
    let A := heldFramedMaskAction β H U
    let D j := P j ∆ nativeFreeLayerCut H B (k j)
    (∑ j ∈ Finset.range M,∫ z,W (k j) z*|contourOdds (A (D j) z)| ∂μ) ≤ amount := by
  classical
  intro μ W A D
  have β0 := zero_le_one.trans β1
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have offH (j) (hj : j < M) : Disjoint (D j) H :=
    Finset.disjoint_left.mpr fun _ mem hi => (Finset.mem_sdiff.mp (rows j hj mem)).2 hi
  have cap (j) (hj : j < M) (e : Tile a n) : (Fin.last N,e) ∉ D j := by
    intro on
    rcases Finset.mem_symmDiff.mp on with inP|inL
    · exact guard j hj e (Finset.mem_union_left _ inP.1)
    · exact guard j hj e (Finset.mem_union_right _ (Finset.mem_sdiff.mp inL.1).1)
  have paid := budget D D M (fun j hj => (rows j hj).trans Finset.sdiff_subset)
    offH apart cap β1 (fun j => W (k j))
    (fun j _ => cap_layer_survivor_bm β0 H B U Um (k j))
    (fun j => cap_layer_survivor_nonneg H B U (k j)) (fun j => cap_layer_survivor_le_one H B U (k j))
  have quiet (j : ℕ) (z : PairedHistory N a n) : nativeFramedExteriorAction β H (D j) (D j) U z = 0 := by
    unfold nativeFramedExteriorAction
    have empty : pinnedCutInteractionsOffMatches (H ∪ D j) (D j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,⟨v,hv,inside⟩,_⟩ := Finset.mem_filter.mp hi
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ inside)
    simp only [empty,Finset.sum_empty]
  simp only [quiet,abs_zero,mul_zero,integral_zero,Finset.sum_const_zero,add_zero] at paid
  refine (Finset.sum_le_sum ?_).trans paid
  intro j _
  have aB := held_framed_mask_action_bm β0 H U Um (D j)
  obtain ⟨C,ac⟩ := aB.2
  have vB : BM (fun z => |A (D j) z|) :=
    ⟨aB.1.abs,C,fun z => by simpa only [abs_abs] using ac z⟩
  have qB : BM (fun z => |contourOdds (A (D j) z)|) :=
    ⟨(continuous_contourOdds.measurable.comp aB.1).abs,1,fun z => by
      rw [abs_abs]
      exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  have wB := cap_layer_survivor_bm β0 H B U Um (k j)
  exact integral_mono (μ := μ) (wB.mul qB).int (wB.mul vB).int fun z =>
    mul_le_mul_of_nonneg_left ((abs_contourOdds_le _).trans (by
      linarith only [Real.add_one_le_exp (-|A (D j) z|)]))
      (cap_layer_survivor_nonneg H B U (k j) z)

/-- The cap sweep on chart rows. With the relative masks placed on the
chart (Pisot `Comp.row`) and disjoint across caps, the selected cap
payments and the chart budget bound the original survivor with no
exterior term left. -/
theorem native_dated_cap_row_sweep_bound {β : ℝ} (β1 : 1 ≤ β)
    (H B Chart : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (amount δ : ℝ) (budget : NativeChartSurvivorBudget H Chart U amount)
    (groups layers : ℕ) (first last : ℕ → ℕ) (P : ℕ → Finset (PinnedLink N a n))
    (range : ∀ j < groups, first j ≤ last j ∧ last j < layers)
    (blocks : (↑(Finset.range groups) : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Ico (first j) (last j+1)))
    (rows : ∀ j < groups, P j ∆ nativeFreeLayerCut H B (last j) ⊆ Chart \ H)
    (apart : ∀ i < groups, ∀ j < groups, i ≠ j →
      Disjoint (P i ∆ nativeFreeLayerCut H B (last i)) (P j ∆ nativeFreeLayerCut H B (last j)))
    (guard : ∀ j < groups, ∀ e : Tile a n, (Fin.last N,e) ∉ P j ∪ pinnedContourLayers B (last j)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := nativeRepairSurvivor β H B U (fun _ => 1)
    let A := heldFramedMaskAction β H U
    let D j := P j ∆ nativeFreeLayerCut H B (last j)
    (∀ j < groups,
      δ ≤ ((∫ z,W (first j) z ∂μ)-(∫ z,W (last j+1) z ∂μ))+
        ∫ z,W (last j) z*|contourOdds (A (D j) z)| ∂μ) →
    (∫ z,W layers z ∂μ)+δ*(groups:ℝ) ≤ 1+amount := by
  intro μ W A D paid
  have count := cap_block_schedule_total_recut_lower (zero_le_one.trans β1) H B U Um
    (Finset.range groups) first last P layers δ (fun j hj => range j (Finset.mem_range.mp hj))
    blocks (fun j hj => paid j (Finset.mem_range.mp hj))
  rw [Finset.card_range] at count
  have cost := native_row_recut_total_le_chart β1 H B Chart U Um amount budget groups last P
    rows apart guard
  linarith only [count,cost]

end
end Foundations.Substitutions.WilsonTick
