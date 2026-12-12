import Foundations.Substitutions.WilsonTick.FieldContinuumUnmatchedDecay
import Foundations.Substitutions.WilsonTick.FieldContinuumLayerCapRecut
import Foundations.Substitutions.Dynamics.SadicCommonMatrixBlackBox

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

set_option maxHeartbeats 4000000 in
/-- Placed chart-cap iterated decay: on the Pisot refined chart and its held
forest, any time-ordered sequence of `R` blocks of `M` bounded chart caps
(`cuts r j ⊆ Chart \ H`, `(cuts r j).card ≤ capSize`) yields compound stages
`D r` (`∅` or `cuts r i ∆ cuts r j`) whose survivor mass decays as
`max η (1 - R · δ · exp(-2 |J| ε))`, with `M` and `δ` uniform in refinement
`m`, spatial volume `n`, time horizon `N`, and coupling `β ≥ 1`. -/
theorem pisot_chart_caps_iterated_decay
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
          ∀ (cuts : ℕ → Fin M → Finset (PinnedLink N a n))
            (_ports : ∀ r j, L ≃ ↥(nativeCutReadSupport (cuts r j)))
            (_faces : ∀ r j, J ≃ ↥(pinnedCutInteractions (cuts r j))),
            (∀ r j, cuts r j ⊆ Chart \ H) →
            (∀ r j, (cuts r j).card ≤ capSize) →
            (∀ r i j, i < j → ∀ x ∈ cuts r i, ∀ y ∈ cuts r j, x.1.val+1 < y.1.val) →
            (∀ s r, s < r → ∀ i k, ∀ x ∈ cuts s i, ∀ y ∈ cuts r k, x.1.val+1 < y.1.val) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              ∀ R : ℕ, ∃ D : ℕ → Finset (PinnedLink N a n),
                (∀ r, D r = ∅ ∨ ∃ i j : Fin M, i < j ∧ D r = cuts r i ∆ cuts r j) ∧
                (∫ z, stageSurvivor β H U D R z ∂μ) ≤
                  max η (1 - (R:ℝ)*(δ*Real.exp (-(2*(Fintype.card J:ℝ)*ε)))) := by
  classical
  obtain ⟨_,C,_,C0,place⟩ := pisot_refined_chart_sparse_action_buffered_with_survivor σ pisot irr lengths a E
  obtain ⟨M,δ,M0,δ0,decay⟩ := native_forced_match_iterated_decay a L J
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
  have Um := F.onFrameSupport.continuous_frame.measurable
  intro cuts ports faces sub card dIn dOut β β1 μ R
  have inChart (r) (j) : cuts r j ⊆ Chart := (sub r j).trans Finset.sdiff_subset
  have dH (r) (j) : Disjoint (cuts r j) H :=
    Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (sub r j h)).2
  have d0 (r) (j) (e : Tile a n) : (0,e) ∉ cuts r j := by
    intro hit
    exact (Nat.not_lt_zero margin) (buffer _ (inChart r j hit)).1
  have dT (r) (j) (e : Tile a n) : (Fin.last N,e) ∉ cuts r j := by
    intro hit
    have hb := (buffer _ (inChart r j hit)).2
    simp only [Fin.val_last] at hb
    omega
  have dEnds (r) (i j : Fin M) (lt : i < j) (l : L) : (ports r j l).1 ∉ cuts r i :=
    fun h => Finset.disjoint_left.mp (native_cut_read_support_off_earlier_mask _ _
      (dIn r i j lt)) h (ports r j l).2
  have small (r) (j) : (∫ z, |heldFramedMaskAction β H U (cuts r j) z| ∂μ) ≤ (capSize:ℝ)*C :=
    (thermal (cuts r j) (inChart r j) β1).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card r j) C0)
  exact decay hn β1 H U Um cuts (fun r j l => (ports r j l).1) faces dH d0 dT dEnds dIn dOut small R

/-- Generalization of `reciprocal_cap_first_arrival_payment` to any target seed `B`
(such as `refinedWilsonSliceCoreSupport`) without requiring `B` to contain a full
spatial slice: `pinned_contour_layers_time_witness` suffices for freshness. -/
theorem target_reciprocal_cap_first_arrival_payment
    {β : ℝ} (β0 : 0 ≤ β)
    {Fset : Finset (PinnedLink N a n)} (F : HeldShellForest Fset)
    (B P₁ P₂ : Finset (PinnedLink N a n)) (t_min : ℕ)
    (later : ∀ v ∈ B, t_min ≤ v.1.val)
    (τ₁ τ₂ s : ℕ) (past : 0 < τ₁) (order : τ₁ ≤ τ₂) (inBlock : τ₂+s < t_min)
    (i₁ : ∀ v ∈ P₁, v.1.val = τ₁) (i₂ : ∀ v ∈ P₂, v.1.val = τ₂)
    (fresh₁ : Disjoint P₁ F.frameSupport) (fresh₂ : Disjoint P₂ F.frameSupport)
    {δ : ℝ} :
    let k := t_min-τ₂-1
    let H := F.frameSupport
    let U := F.onFrameSupport.frame
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := nativeRepairSurvivor β H B U (fun _ => 1)
    let P := P₁ ∆ P₂
    let L := nativeFreeLayerCut H B k
    let A := heldFramedMaskAction β H U
    δ ≤ (∫ z, W s z*(1-|contourOdds (A P z)|) ∂μ) →
    s ≤ k ∧ Disjoint P (H ∪ pinnedContourLayers B k) ∧
      δ ≤ ((∫ z, W s z ∂μ)-(∫ z, W (k+1) z ∂μ))+
        ∫ z, W k z*|contourOdds (A (P ∆ L) z)| ∂μ := by
  classical
  intro k H U μ W P L A paid
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have ks : s ≤ k := by dsimp [k]; omega
  have kt : τ₂+k < t_min := by dsimp [k]; omega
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
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.disjoint_left.mp pH hp h
    · have dt := (bore v hp).2
      obtain ⟨u,hu,_,early⟩ := pinned_contour_layers_time_witness B k v h
      have hu' := later u hu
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
  have bmW (i : ℕ) : BM (W i) := by
    unfold W nativeRepairSurvivor
    apply (BM.const 1).mul
    have f (j : ℕ) : Measurable (fun z => |contourOdds (A (nativeFreeLayerCut H B j) z)|) :=
      (continuous_contourOdds.measurable.comp
        (held_framed_mask_action_bm β0 H U F.onFrameSupport.continuous_frame.measurable
          (nativeFreeLayerCut H B j)).1).abs
    refine ⟨Finset.measurable_prod _ (fun j _ => f j),1,fun z => ?_⟩
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
      (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  have w0 (i : ℕ) (z : PairedHistory N a n) : 0 ≤ W i z := by
    unfold W nativeRepairSurvivor
    exact mul_nonneg zero_le_one (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
  have w1 (i : ℕ) (z : PairedHistory N a n) : W i z ≤ 1 := by
    unfold W nativeRepairSurvivor
    rw [one_mul]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
      (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  have relay := held_framed_survivor_payment_sub_le_relative_rejection β0 H P L U
    F.onFrameSupport.continuous_frame.measurable pH lH p0 l0 (W k) (bmW k) (w0 k) (w1 k) keepP keepL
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
    have h : W k z ≤ W s z := by
      unfold W nativeRepairSurvivor
      rw [mul_le_mul_iff_right₀ zero_lt_one]
      have sub : Finset.range s ⊆ Finset.range k := Finset.range_mono ks
      rw [← Finset.prod_sdiff sub]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
          (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))))
    have c : weight P z ≤ 1 := sub_le_self _ (abs_nonneg _)
    have comp := mul_le_of_le_one_right (sub_nonneg.mpr h) c
    linarith only [comp]
  have deb := integral_mono (μ := μ) ((bmW s).mul (bb P)).int
    (((bmW k).mul (bb P)).int.add ((bmW s).int.sub (bmW k).int)) lost
  change (∫ z,W s z*weight P z ∂μ) ≤ ∫ z,W k z*weight P z+(W s z-W k z) ∂μ at deb
  rw [integral_add (f := fun z => W k z*weight P z) (g := fun z => W s z-W k z)
    (((bmW k).mul (bb P)).int) ((bmW s).int.sub (bmW k).int),
    integral_sub (f := W s) (g := W k) (bmW s).int (bmW k).int] at deb
  have step (z : PairedHistory N a n) : W k z*weight L z = W k z-W (k+1) z := by
    unfold weight
    have update : W (k+1) z = W k z*|contourOdds (A L z)| := by
      unfold W nativeRepairSurvivor
      rw [Finset.prod_range_succ,mul_assoc]
    rw [update,mul_sub,mul_one]
  have cap : (∫ z,W k z*weight L z ∂μ) = (∫ z,W k z ∂μ)-(∫ z,W (k+1) z ∂μ) := by
    simp_rw [step,integral_sub (bmW k).int (bmW (k+1)).int]
  change (∫ z,W k z*weight P z ∂μ) ≤
    (∫ z,W k z*weight L z ∂μ)+(∫ z,W k z*|contourOdds (A (P ∆ L) z)| ∂μ) at relay
  rw [cap] at relay
  refine ⟨ks,fresh,?_⟩
  change δ ≤ (∫ z,W s z*weight P z ∂μ) at paid
  linarith only [paid,deb,relay]

open PisotSpec.Subst in
/-- Target-seed version of `pisot_reciprocal_caps_assigned_to_layer`: removes the
full-slice assumption `∀ e, (terminal, e) ∈ seed` using `pinned_contour_layers_time_witness`. -/
theorem pisot_target_caps_assigned_to_layer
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
          ∀ (seed : Finset (PinnedLink N a n)) (t_min : ℕ),
            (∀ v ∈ seed, t_min ≤ v.1.val) →
          ∀ (first stop : ℕ) (dates : Fin M → ℕ)
            (caps : Fin M → Finset (PinnedLink N a n))
            (_ports : ∀ j, L ≃ ↥(nativeCutReadSupport (caps j)))
            (_faces : ∀ j, J ≃ ↥(pinnedCutInteractions (caps j))),
            (∀ j, 0 < dates j ∧ dates j+first < t_min ∧ t_min ≤ dates j+stop) →
            (∀ i j, i < j → dates i+1 < dates j) →
            (∀ j v, v ∈ caps j → v.1.val = dates j) →
            (∀ j, caps j ⊆ Chart \ H) →
            (∀ j, (caps j).card ≤ capSize) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              let W := nativeRepairSurvivor β H seed U (fun _ => 1)
              let A := heldFramedMaskAction β H U
              η ≤ ∫ z, W first z ∂μ →
                ∃ i j : Fin M, i < j ∧
                  let k := t_min-dates j-1
                  let P := caps i ∆ caps j
                  let R := nativeFreeLayerCut H seed k
                  first ≤ k ∧ k < stop ∧ Disjoint P (H ∪ pinnedContourLayers seed k) ∧
                    δ ≤ ((∫ z, W first z ∂μ)-(∫ z, W (k+1) z ∂μ))+
                      ∫ z, W k z*|contourOdds (A (P ∆ R) z)| ∂μ := by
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
  intro seed t_min later first stop dates caps ports faces datesOK spaced time fit cap β β1 μ W A live
  have fresh (j) : caps j ⊆ Chart \ (H ∪ pinnedContourLayers seed first) := by
    intro v hv
    have fitv := Finset.mem_sdiff.mp (fit j hv)
    refine Finset.mem_sdiff.mpr ⟨fitv.1,?_⟩
    intro h
    rcases Finset.mem_union.mp h with hH|hL
    · exact fitv.2 hH
    · obtain ⟨u,hu,_,early⟩ := pinned_contour_layers_time_witness seed first v hL
      have hu' := later u hu
      have dt := (datesOK j).2.1
      rw [time j v hv] at early
      omega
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
  have wb : BM (W first) := by
    unfold W nativeRepairSurvivor
    apply (BM.const 1).mul
    have f (q : ℕ) : Measurable (fun z => |contourOdds (A (nativeFreeLayerCut H seed q) z)|) :=
      (continuous_contourOdds.measurable.comp
        (held_framed_mask_action_bm β0 H U F.onFrameSupport.continuous_frame.measurable
          (nativeFreeLayerCut H seed q)).1).abs
    refine ⟨Finset.measurable_prod _ (fun q _ => f q),1,fun z => ?_⟩
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
      (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  have oddsB : BM (fun z => |contourOdds (A (caps i ∆ caps j) z)|) :=
    ⟨(continuous_contourOdds.measurable.comp (held_framed_mask_action_bm β0 H U
      F.onFrameSupport.continuous_frame.measurable (caps i ∆ caps j)).1).abs,1,fun z => by
        rw [abs_abs]
        exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  have paid : pay ≤ (∫ z, W first z*(1-|contourOdds (A (caps i ∆ caps j) z)|) ∂μ) := by
    simp_rw [recut]
    rw [integral_sub wb.int (wb.mul oddsB).int]
    change (∫ z, W first z*|contourOdds (A (caps i ∆ caps j) z)| ∂μ)+pay ≤ ∫ z, W first z ∂μ at payment
    linarith only [payment]
  have ⟨start,freshK,rel⟩ := target_reciprocal_cap_first_arrival_payment β0 F seed (caps i) (caps j)
    t_min later (dates i) (dates j) first (datesOK i).1 order (datesOK j).2.1
    (time i) (time j) hi hj paid
  exact ⟨i,j,lt,start,by have := (datesOK j).2.2; have := (datesOK j).2.1; omega,freshK,rel⟩

/-- Wire `refined_wilson_covariance_le_native_layer_survival` with `native_dated_cap_sweep_bound`:
any block schedule of chart-cap pairs assigned to native layers bounds
`refinedWilsonCovariance` up to the chart budget and the remaining signed exterior action. -/
theorem refined_wilson_covariance_le_target_cap_sweep
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (_hfine : 2 ≤ nf.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    (Chart : Finset (PinnedLink Nf a nf))
    {β : ℝ} (β1 : 1 ≤ β) (amount δ : ℝ)
    (budget : NativeChartSurvivorBudget K.frameSupport Chart K.onFrameSupport.frame amount)
    (groups layers : ℕ) (first last : ℕ → ℕ) (P : ℕ → Finset (PinnedLink Nf a nf)) :
    let Target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let H := K.frameSupport
    let U := K.onFrameSupport.frame
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let W := nativeRepairSurvivor β H Target U (fun _ => 1)
    let A := heldFramedMaskAction β H U
    let D' j := P j ∆ nativeFreeLayerCut H Target (last j)
    (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < Nf) →
    (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
    (∀ j < groups, first j ≤ last j ∧ last j < layers) →
    (↑(Finset.range groups) : Set ℕ).PairwiseDisjoint (fun j => Finset.Ico (first j) (last j+1)) →
    (∀ j < groups, P j ⊆ Chart \ H) →
    (∀ i < groups, ∀ j < groups, i ≠ j → Disjoint (P i) (P j)) →
    (∀ j < groups, ∀ e : Tile a nf, (Fin.last Nf,e) ∉ P j ∪ pinnedContourLayers Target (last j)) →
    (∀ j < groups,
      δ ≤ ((∫ z, W (first j) z ∂μ)-(∫ z, W (last j+1) z ∂μ))+
        ∫ z, W (last j) z*|contourOdds (A (D' j) z)| ∂μ) →
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(1+amount-δ*(groups:ℝ)+
        ∑ j ∈ Finset.range groups,
          ∫ z, W (last j) z*|nativeFramedExteriorAction β H (P j) (D' j) U z| ∂μ) := by
  intro Target Source H U μ W A D' window sep range apart fit owned guard paid
  have cov := refined_wilson_covariance_le_native_layer_survival sigma m t b direction nf Nf hn
    s u S D srcChart endChart recordSrc recordEnd f g fb gb Df0 fosc gosc fLocal gLocal fInv gInv
    K layers (zero_le_one.trans β1) window sep
  have sweep := native_dated_cap_sweep_bound β1 H Target Chart U K.onFrameSupport.continuous_frame.measurable
    amount δ budget groups layers first last P range apart fit owned guard paid
  have dfg : 0 ≤ (Df*Dg)/2 := by positivity
  refine cov.trans (mul_le_mul_of_nonneg_left ?_ dfg)
  linarith only [sweep]

open PisotSpec.Subst in
/-- Inductive block-schedule theorem: given `groups` time-ordered blocks of `M`
chart caps between `Source` and `Target`, running `pisot_target_caps_assigned_to_layer`
across the blocks yields either `|refinedWilsonCovariance| ≤ (Df*Dg)/2 * η`
immediately or the `refined_wilson_covariance_le_target_cap_sweep` bound with
`amount = debit * lambda^m` and `P j = caps j i ∆ caps j k`. -/
theorem pisot_target_cap_blocks_covariance_bound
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
          ∀ (_hn : 2 ≤ n.val) (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            ∀ (groups layers t_min : ℕ) (first stop : ℕ → ℕ)
              (dates : ℕ → Fin M → ℕ)
              (caps : ℕ → Fin M → Finset (PinnedLink N a n))
              (_ports : ∀ g j, L ≃ ↥(nativeCutReadSupport (caps g j)))
              (_faces : ∀ g j, J ≃ ↥(pinnedCutInteractions (caps g j))),
              (∀ v ∈ Target, t_min ≤ v.1.val) →
              (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < N) →
              (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
              (∀ g < groups, first g ≤ stop g ∧ stop g ≤ layers) →
              (∀ g, g + 1 < groups → stop g ≤ first (g + 1)) →
              (∀ g < groups, ∀ j, 0 < dates g j ∧ dates g j + first g < t_min ∧ t_min ≤ dates g j + stop g) →
              (∀ g < groups, ∀ i j, i < j → dates g i + 1 < dates g j) →
              (∀ g < groups, ∀ j v, v ∈ caps g j → v.1.val = dates g j) →
              (∀ g < groups, ∀ j, caps g j ⊆ Chart \ H) →
              (∀ g < groups, ∀ j, (caps g j).card ≤ capSize) →
              (∀ g < groups, ∀ j e, (Fin.last N, e) ∉ caps g j) →
              (∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k) →
              ∀ {β : ℝ}, 1 ≤ β →
                let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
                let W := nativeRepairSurvivor β H Target U (fun _ => 1)
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * η ∨
                ∃ (last : ℕ → ℕ) (P : ℕ → Finset (PinnedLink N a n)),
                  (∀ g < groups, first g ≤ last g ∧ last g < stop g ∧ P g ⊆ Chart \ H ∧
                    ∃ i j : Fin M, i < j ∧ P g = caps g i ∆ caps g j) ∧
                  |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤
                    (Df*Dg)/2*(1 + debit*lambda^m - δ*(groups:ℝ) +
                      ∑ g ∈ Finset.range groups,
                        ∫ z, W (last g) z *
                          |nativeFramedExteriorAction β H (P g) (P g ∆ nativeFreeLayerCut H Target (last g)) U z| ∂μ) := by
  classical
  obtain ⟨M,depth,δ,M0,δ0,assign⟩ :=
    pisot_target_caps_assigned_to_layer σ pisot irr lengths a E L J capSize η ε debit η0 ε0 debit0
  refine ⟨M,depth,δ,M0,δ0,fun m hm margin => ?_⟩
  obtain ⟨origin,limit,native⟩ := assign m hm margin
  refine ⟨origin,limit,fun n N hn' hN inside => ?_⟩
  intro Chart
  obtain ⟨S,F,budget,step⟩ := native n N hn' hN inside
  refine ⟨S,F,?_⟩
  intro H U hn direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df Dg Df0 Dg0
    fosc gosc fLocal gLocal fInv gInv Target Source groups layers t_min first stop dates caps
    ports faces later window sep rangeOK monoBlock datesOK spaced time fit cap
    capTerm layerTerm β β1 μ W
  by_cases early : ∃ b < groups, ∫ z, W (first b) z ∂μ < η
  · left
    obtain ⟨b,hb,small⟩ := early
    have cov := refined_wilson_covariance_le_native_layer_survival σ m origin 0 direction n N hn
      s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df0 fosc gosc fLocal gLocal fInv gInv
      F layers (zero_le_one.trans β1) window sep
    have le_layers : first b ≤ layers := (rangeOK b hb).1.trans (rangeOK b hb).2
    have β0 := zero_le_one.trans β1
    let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
    have monoW : ∫ z, W layers z ∂μ ≤ ∫ z, W (first b) z ∂μ := by
      have bmW (k : ℕ) : BM (W k) := by
        unfold W nativeRepairSurvivor
        apply (BM.const 1).mul
        have q (j : ℕ) : Measurable (fun z => |contourOdds (heldFramedMaskAction β H U (nativeFreeLayerCut H Target j) z)|) :=
          (continuous_contourOdds.measurable.comp
            (held_framed_mask_action_bm β0 H U F.onFrameSupport.continuous_frame.measurable
              (nativeFreeLayerCut H Target j)).1).abs
        refine ⟨Finset.measurable_prod _ (fun j _ => q j),1,fun z => ?_⟩
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)]
        exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
          (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
      refine integral_mono (bmW layers).int (bmW (first b)).int fun z => ?_
      unfold W nativeRepairSurvivor
      rw [mul_le_mul_iff_right₀ zero_lt_one]
      have sub : Finset.range (first b) ⊆ Finset.range layers := Finset.range_mono le_layers
      rw [← Finset.prod_sdiff sub]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
          (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))))
    have dfg : 0 ≤ (Df*Dg)/2 := by positivity
    exact cov.trans (mul_le_mul_of_nonneg_left (monoW.trans small.le) dfg)
  · right
    push Not at early
    have pick (g : ℕ) (hg : g < groups) :
        ∃ (k : ℕ) (P : Finset (PinnedLink N a n)),
          first g ≤ k ∧ k < stop g ∧ P ⊆ Chart \ H ∧
          (∀ v ∈ P, ∃ i, v.1.val = dates g i) ∧
          (∀ e : Tile a n, (Fin.last N, e) ∉ P) ∧
          (∃ i j : Fin M, i < j ∧ P = caps g i ∆ caps g j) ∧
          δ ≤ ((∫ z, W (first g) z ∂μ) - (∫ z, W (k+1) z ∂μ)) +
            ∫ z, W k z * |contourOdds (heldFramedMaskAction β H U (P ∆ nativeFreeLayerCut H Target k) z)| ∂μ := by
      obtain ⟨i,j,hij,fk,klt,_,paid⟩ := step Target t_min later (first g) (stop g) (dates g) (caps g)
        (ports g) (faces g) (datesOK g hg) (spaced g hg) (time g hg) (fit g hg) (cap g hg) β1 (early g hg)
      refine ⟨t_min - dates g j - 1, caps g i ∆ caps g j, fk, klt, ?_, ?_, ?_, ⟨i, j, hij, rfl⟩, paid⟩
      · intro v hv
        rcases Finset.mem_symmDiff.mp hv with h|h
        · exact fit g hg i h.1
        · exact fit g hg j h.1
      · intro v hv
        rcases Finset.mem_symmDiff.mp hv with h|h
        · exact ⟨i, time g hg i v h.1⟩
        · exact ⟨j, time g hg j v h.1⟩
      · intro e he
        rcases Finset.mem_symmDiff.mp he with h|h
        · exact capTerm g hg i e h.1
        · exact capTerm g hg j e h.1
    let last (g : ℕ) : ℕ := if hg : g < groups then (pick g hg).choose else 0
    let P (g : ℕ) : Finset (PinnedLink N a n) :=
      if hg : g < groups then (pick g hg).choose_spec.choose else ∅
    have lastSpec (g : ℕ) (hg : g < groups) :
        first g ≤ last g ∧ last g < stop g ∧ P g ⊆ Chart \ H ∧
        (∀ v ∈ P g, ∃ i, v.1.val = dates g i) ∧
        (∀ e : Tile a n, (Fin.last N, e) ∉ P g) ∧
        (∃ i j : Fin M, i < j ∧ P g = caps g i ∆ caps g j) ∧
        δ ≤ ((∫ z, W (first g) z ∂μ) - (∫ z, W (last g + 1) z ∂μ)) +
          ∫ z, W (last g) z * |contourOdds (heldFramedMaskAction β H U (P g ∆ nativeFreeLayerCut H Target (last g)) z)| ∂μ := by
      simpa only [last, P, dif_pos hg] using (pick g hg).choose_spec.choose_spec
    refine ⟨last, P, fun g hg => ⟨(lastSpec g hg).1, (lastSpec g hg).2.1, (lastSpec g hg).2.2.1, (lastSpec g hg).2.2.2.2.2.1⟩, ?_⟩
    have range' : ∀ g < groups, first g ≤ last g ∧ last g < layers := fun g hg =>
      ⟨(lastSpec g hg).1, (lastSpec g hg).2.1.trans_le (rangeOK g hg).2⟩
    have stepOrder : ∀ a b : ℕ, a < b → b < groups → stop a ≤ first b := by
      intro a b hab hb
      induction b, hab using Nat.le_induction with
      | base => exact monoBlock a hb
      | succ k hk ih =>
        have hk' : k < groups := by omega
        exact (ih hk').trans ((rangeOK k hk').1.trans (monoBlock k hb))
    have apart : (↑(Finset.range groups) : Set ℕ).PairwiseDisjoint (fun g => Finset.Ico (first g) (last g + 1)) := by
      intro g₁ hg₁ g₂ hg₂ ne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_Ico] at hx₁ hx₂
      rcases lt_or_gt_of_ne ne with h|h
      · have s₁ := (lastSpec g₁ (Finset.mem_range.mp hg₁)).2.1
        have m := stepOrder g₁ g₂ h (Finset.mem_range.mp hg₂)
        omega
      · have s₂ := (lastSpec g₂ (Finset.mem_range.mp hg₂)).2.1
        have m := stepOrder g₂ g₁ h (Finset.mem_range.mp hg₁)
        omega
    have owned : ∀ g₁ < groups, ∀ g₂ < groups, g₁ ≠ g₂ → Disjoint (P g₁) (P g₂) := by
      intro g₁ hg₁ g₂ hg₂ ne
      apply Finset.disjoint_left.mpr
      intro v hv₁ hv₂
      obtain ⟨i₁, hi₁⟩ := (lastSpec g₁ hg₁).2.2.2.1 v hv₁
      obtain ⟨i₂, hi₂⟩ := (lastSpec g₂ hg₂).2.2.2.1 v hv₂
      rcases lt_or_gt_of_ne ne with h|h
      · have h1 := (datesOK g₁ hg₁ i₁).2.2
        have h2 := stepOrder g₁ g₂ h hg₂
        have h3 := (datesOK g₂ hg₂ i₂).2.1
        omega
      · have h1 := (datesOK g₂ hg₂ i₂).2.2
        have h2 := stepOrder g₂ g₁ h hg₁
        have h3 := (datesOK g₁ hg₁ i₁).2.1
        omega
    exact refined_wilson_covariance_le_target_cap_sweep σ m origin 0 direction n N hn hn'
      s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df0 Dg0 fosc gosc fLocal gLocal fInv gInv
      F Chart β1 (debit * lambda^m) δ budget groups layers first last P window sep range' apart
      (fun g hg => (lastSpec g hg).2.2.1) owned
      (fun g hg e => by
        intro h
        rcases Finset.mem_union.mp h with hP|hL
        · exact (lastSpec g hg).2.2.2.2.1 e hP
        · exact layerTerm (last g) (range' g hg).2 e hL)
      (fun g hg => (lastSpec g hg).2.2.2.2.2.2)

/-- Under the black-box S-adic extension (`PisotSpec.SadicCommonMatrix`),
any substitution in a compatible 4-letter family inherits the uniform-in-`(m, n, N, β ≥ 1)`
chart-cap iterated decay. -/
theorem sadic_periodic_block_chart_caps_iterated_decay
    (F : PisotSpec.SadicCommonMatrix.CompatibleSubstFamily 4)
    (s : F.ι) (a : Axis) (E : Finset (Edge Cover))
    (L J : Type*) [Fintype L] [Fintype J] (capSize : ℕ)
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    let σ := F.subst s
    ∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (o : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N o (pisotRefinedCoverEdges σ m E)
        ∃ (B : Finset (PinnedLink N a n)) (H_forest : HeldShellForest B),
          let H := H_forest.frameSupport
          let U := H_forest.onFrameSupport.frame
          NativeChartSurvivorBudget H Chart U (debit * F.beta ^ m) ∧
          ∀ (cuts : ℕ → Fin M → Finset (PinnedLink N a n))
            (_ports : ∀ r j, L ≃ ↥(nativeCutReadSupport (cuts r j)))
            (_faces : ∀ r j, J ≃ ↥(pinnedCutInteractions (cuts r j))),
            (∀ r j, cuts r j ⊆ Chart \ H) →
            (∀ r j, (cuts r j).card ≤ capSize) →
            (∀ r i j, i < j → ∀ x ∈ cuts r i, ∀ y ∈ cuts r j, x.1.val + 1 < y.1.val) →
            (∀ r₁ r₂, r₁ < r₂ → ∀ i k, ∀ x ∈ cuts r₁ i, ∀ y ∈ cuts r₂ k, x.1.val + 1 < y.1.val) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              ∀ R : ℕ, ∃ D : ℕ → Finset (PinnedLink N a n),
                (∀ r, D r = ∅ ∨ ∃ i j : Fin M, i < j ∧ D r = cuts r i ∆ cuts r j) ∧
                (∫ z, stageSurvivor β H U D R z ∂μ) ≤
                  max η (1 - (R : ℝ) * (δ * Real.exp (-(2 * (Fintype.card J : ℝ) * ε)))) := by
  intro σ
  have pisot' : PisotSpec.IsPisotPoly σ.mat.charpoly F.beta := by
    rw [F.same_mat s]; exact F.pisot
  have irr' : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly) := by
    rw [F.same_mat s]; exact F.irreducible
  exact pisot_chart_caps_iterated_decay σ pisot' irr' (F.lengths s) a E
    L J capSize η ε debit η0 ε0 debit0

/-- Wire `refined_wilson_covariance_le_native_layer_survival` with `native_dated_cap_row_sweep_bound`:
when the relative cap/layer masks `D' j := P j ∆ nativeFreeLayerCut H Target (last j)` lie in
`Chart \ H` and are pairwise disjoint, `refinedWilsonCovariance` is bounded with no exterior action left. -/
theorem refined_wilson_covariance_le_target_cap_row_sweep
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    (Chart : Finset (PinnedLink Nf a nf))
    {β : ℝ} (β1 : 1 ≤ β) (amount δ : ℝ)
    (budget : NativeChartSurvivorBudget K.frameSupport Chart K.onFrameSupport.frame amount)
    (groups layers : ℕ) (first last : ℕ → ℕ) (P : ℕ → Finset (PinnedLink Nf a nf)) :
    let Target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let H := K.frameSupport
    let U := K.onFrameSupport.frame
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let W := nativeRepairSurvivor β H Target U (fun _ => 1)
    let A := heldFramedMaskAction β H U
    let D' j := P j ∆ nativeFreeLayerCut H Target (last j)
    (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < Nf) →
    (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
    (∀ j < groups, first j ≤ last j ∧ last j < layers) →
    (↑(Finset.range groups) : Set ℕ).PairwiseDisjoint (fun j => Finset.Ico (first j) (last j+1)) →
    (∀ j < groups, D' j ⊆ Chart \ H) →
    (∀ i < groups, ∀ j < groups, i ≠ j → Disjoint (D' i) (D' j)) →
    (∀ j < groups, ∀ e : Tile a nf, (Fin.last Nf,e) ∉ P j ∪ pinnedContourLayers Target (last j)) →
    (∀ j < groups,
      δ ≤ ((∫ z, W (first j) z ∂μ)-(∫ z, W (last j+1) z ∂μ))+
        ∫ z, W (last j) z*|contourOdds (A (D' j) z)| ∂μ) →
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(1+amount-δ*(groups:ℝ)) := by
  intro Target Source H U μ W A D' window sep range apart rows owned guard paid
  have cov := refined_wilson_covariance_le_native_layer_survival sigma m t b direction nf Nf hn
    s u S D srcChart endChart recordSrc recordEnd f g fb gb Df0 fosc gosc fLocal gLocal fInv gInv
    K layers (zero_le_one.trans β1) window sep
  have sweep := native_dated_cap_row_sweep_bound β1 H Target Chart U K.onFrameSupport.continuous_frame.measurable
    amount δ budget groups layers first last P range apart rows owned guard paid
  have dfg : 0 ≤ (Df*Dg)/2 := by positivity
  refine cov.trans (mul_le_mul_of_nonneg_left ?_ dfg)
  linarith only [sweep]

open PisotSpec.Subst in
/-- When the relative cap/layer masks `P g ∆ nativeFreeLayerCut H Target (last g)` lie in
`Chart \ H` and are pairwise disjoint across `groups` blocks, and `1 + debit * lambda^m ≤ δ * groups + η`,
`pisot_target_caps_assigned_to_layer` + `refined_wilson_covariance_le_target_cap_row_sweep`
yields `|refinedWilsonCovariance| ≤ (Df*Dg)/2 * η` directly with no exterior action term. -/
theorem pisot_target_cap_row_blocks_covariance_bound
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
          ∀ (_hn : 2 ≤ n.val) (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            ∀ (groups layers t_min : ℕ) (first stop : ℕ → ℕ)
              (dates : ℕ → Fin M → ℕ)
              (caps : ℕ → Fin M → Finset (PinnedLink N a n))
              (_ports : ∀ g j, L ≃ ↥(nativeCutReadSupport (caps g j)))
              (_faces : ∀ g j, J ≃ ↥(pinnedCutInteractions (caps g j))),
              (∀ v ∈ Target, t_min ≤ v.1.val) →
              (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < N) →
              (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
              (∀ g < groups, first g ≤ stop g ∧ stop g ≤ layers) →
              (∀ g, g + 1 < groups → stop g ≤ first (g + 1)) →
              (∀ g < groups, ∀ j, 0 < dates g j ∧ dates g j + first g < t_min ∧ t_min ≤ dates g j + stop g) →
              (∀ g < groups, ∀ i j, i < j → dates g i + 1 < dates g j) →
              (∀ g < groups, ∀ j v, v ∈ caps g j → v.1.val = dates g j) →
              (∀ g < groups, ∀ j, caps g j ⊆ Chart \ H) →
              (∀ g < groups, ∀ j, (caps g j).card ≤ capSize) →
              (∀ g < groups, ∀ i j : Fin M, i < j →
                ∀ k, first g ≤ k → k < stop g →
                  (caps g i ∆ caps g j) ∆ nativeFreeLayerCut H Target k ⊆ Chart \ H) →
              (∀ g₁ g₂ k₁ k₂, g₁ < groups → g₂ < groups → g₁ ≠ g₂ →
                first g₁ ≤ k₁ → k₁ < stop g₁ → first g₂ ≤ k₂ → k₂ < stop g₂ →
                ∀ i₁ j₁ i₂ j₂ : Fin M, i₁ < j₁ → i₂ < j₂ →
                  Disjoint ((caps g₁ i₁ ∆ caps g₁ j₁) ∆ nativeFreeLayerCut H Target k₁)
                    ((caps g₂ i₂ ∆ caps g₂ j₂) ∆ nativeFreeLayerCut H Target k₂)) →
              (∀ g < groups, ∀ j e, (Fin.last N, e) ∉ caps g j) →
              (∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k) →
              1 + debit * lambda^m ≤ δ * (groups : ℝ) + η →
              ∀ {β : ℝ}, 1 ≤ β →
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * η := by
  classical
  obtain ⟨M,depth,δ,M0,δ0,assign⟩ :=
    pisot_target_caps_assigned_to_layer σ pisot irr lengths a E L J capSize η ε debit η0 ε0 debit0
  refine ⟨M,depth,δ,M0,δ0,fun m hm margin => ?_⟩
  obtain ⟨origin,limit,native⟩ := assign m hm margin
  refine ⟨origin,limit,fun n N hn' hN inside => ?_⟩
  intro Chart
  obtain ⟨S,F,budget,step⟩ := native n N hn' hN inside
  refine ⟨S,F,?_⟩
  intro H hn direction s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df Dg Df0 Dg0
    fosc gosc fLocal gLocal fInv gInv Target Source groups layers t_min first stop dates caps
    ports faces later window sep rangeOK monoBlock datesOK spaced time fit cap rowsOK disjointRows
    capTerm layerTerm enoughGroups β β1
  let U := F.onFrameSupport.frame
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let W := nativeRepairSurvivor β H Target U (fun _ => 1)
  by_cases early : ∃ b < groups, ∫ z, W (first b) z ∂μ < η
  · obtain ⟨b,hb,small⟩ := early
    have cov := refined_wilson_covariance_le_native_layer_survival σ m origin 0 direction n N hn
      s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df0 fosc gosc fLocal gLocal fInv gInv
      F layers (zero_le_one.trans β1) window sep
    have le_layers : first b ≤ layers := (rangeOK b hb).1.trans (rangeOK b hb).2
    have β0 := zero_le_one.trans β1
    let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
    have monoW : ∫ z, W layers z ∂μ ≤ ∫ z, W (first b) z ∂μ := by
      have bmW (k : ℕ) : BM (W k) := by
        unfold W nativeRepairSurvivor
        apply (BM.const 1).mul
        have q (j : ℕ) : Measurable (fun z => |contourOdds (heldFramedMaskAction β H U (nativeFreeLayerCut H Target j) z)|) :=
          (continuous_contourOdds.measurable.comp
            (held_framed_mask_action_bm β0 H U F.onFrameSupport.continuous_frame.measurable
              (nativeFreeLayerCut H Target j)).1).abs
        refine ⟨Finset.measurable_prod _ (fun j _ => q j),1,fun z => ?_⟩
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)]
        exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
          (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
      refine integral_mono (bmW layers).int (bmW (first b)).int fun z => ?_
      unfold W nativeRepairSurvivor
      rw [mul_le_mul_iff_right₀ zero_lt_one]
      have sub : Finset.range (first b) ⊆ Finset.range layers := Finset.range_mono le_layers
      rw [← Finset.prod_sdiff sub]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ =>
          (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))))
    have dfg : 0 ≤ (Df*Dg)/2 := by positivity
    exact cov.trans (mul_le_mul_of_nonneg_left (monoW.trans small.le) dfg)
  · push Not at early
    have pick (g : ℕ) (hg : g < groups) :
        ∃ (i j : Fin M) (k : ℕ), i < j ∧ first g ≤ k ∧ k < stop g ∧
          (∀ e : Tile a n, (Fin.last N, e) ∉ caps g i ∆ caps g j) ∧
          δ ≤ ((∫ z, W (first g) z ∂μ) - (∫ z, W (k+1) z ∂μ)) +
            ∫ z, W k z * |contourOdds (heldFramedMaskAction β H U ((caps g i ∆ caps g j) ∆ nativeFreeLayerCut H Target k) z)| ∂μ := by
      obtain ⟨i,j,lt,fk,klt,_,paid⟩ := step Target t_min later (first g) (stop g) (dates g) (caps g)
        (ports g) (faces g) (datesOK g hg) (spaced g hg) (time g hg) (fit g hg) (cap g hg) β1 (early g hg)
      refine ⟨i,j,t_min - dates g j - 1,lt,fk,klt,?_,paid⟩
      intro e he
      rcases Finset.mem_symmDiff.mp he with h|h
      · exact capTerm g hg i e h.1
      · exact capTerm g hg j e h.1
    let idxI (g : ℕ) : Fin M := if hg : g < groups then (pick g hg).choose else ⟨0, M0⟩
    let idxJ (g : ℕ) : Fin M := if hg : g < groups then (pick g hg).choose_spec.choose else ⟨0, M0⟩
    let last (g : ℕ) : ℕ := if hg : g < groups then (pick g hg).choose_spec.choose_spec.choose else 0
    let P (g : ℕ) : Finset (PinnedLink N a n) := caps g (idxI g) ∆ caps g (idxJ g)
    have lastSpec (g : ℕ) (hg : g < groups) :
        idxI g < idxJ g ∧ first g ≤ last g ∧ last g < stop g ∧
        (∀ e : Tile a n, (Fin.last N, e) ∉ P g) ∧
        δ ≤ ((∫ z, W (first g) z ∂μ) - (∫ z, W (last g + 1) z ∂μ)) +
          ∫ z, W (last g) z * |contourOdds (heldFramedMaskAction β H U (P g ∆ nativeFreeLayerCut H Target (last g)) z)| ∂μ := by
      simpa only [idxI, idxJ, last, P, dif_pos hg] using (pick g hg).choose_spec.choose_spec.choose_spec
    have range' : ∀ g < groups, first g ≤ last g ∧ last g < layers := fun g hg =>
      ⟨(lastSpec g hg).2.1, (lastSpec g hg).2.2.1.trans_le (rangeOK g hg).2⟩
    have stepOrder : ∀ a b : ℕ, a < b → b < groups → stop a ≤ first b := by
      intro a b hab hb
      induction b, hab using Nat.le_induction with
      | base => exact monoBlock a hb
      | succ k hk ih =>
        have hk' : k < groups := by omega
        exact (ih hk').trans ((rangeOK k hk').1.trans (monoBlock k hb))
    have apart : (↑(Finset.range groups) : Set ℕ).PairwiseDisjoint (fun g => Finset.Ico (first g) (last g + 1)) := by
      intro g₁ hg₁ g₂ hg₂ ne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_Ico] at hx₁ hx₂
      rcases lt_or_gt_of_ne ne with h|h
      · have s₁ := (lastSpec g₁ (Finset.mem_range.mp hg₁)).2.2.1
        have m := stepOrder g₁ g₂ h (Finset.mem_range.mp hg₂)
        omega
      · have s₂ := (lastSpec g₂ (Finset.mem_range.mp hg₂)).2.2.1
        have m := stepOrder g₂ g₁ h (Finset.mem_range.mp hg₁)
        omega
    have covRow := refined_wilson_covariance_le_target_cap_row_sweep σ m origin 0 direction n N hn
      s u Src D srcChart endChart recordSrc recordEnd f gObs fb gb Df0 Dg0 fosc gosc fLocal gLocal fInv gInv
      F Chart β1 (debit * lambda^m) δ budget groups layers first last P window sep range' apart
      (fun g hg => rowsOK g hg (idxI g) (idxJ g) (lastSpec g hg).1 (last g) (lastSpec g hg).2.1 (lastSpec g hg).2.2.1)
      (fun g₁ hg₁ g₂ hg₂ ne => disjointRows g₁ g₂ (last g₁) (last g₂) hg₁ hg₂ ne
        (lastSpec g₁ hg₁).2.1 (lastSpec g₁ hg₁).2.2.1 (lastSpec g₂ hg₂).2.1 (lastSpec g₂ hg₂).2.2.1
        (idxI g₁) (idxJ g₁) (idxI g₂) (idxJ g₂) (lastSpec g₁ hg₁).1 (lastSpec g₂ hg₂).1)
      (fun g hg e h => by
        rcases Finset.mem_union.mp h with hP|hL
        · exact (lastSpec g hg).2.2.2.1 e hP
        · exact layerTerm (last g) (range' g hg).2 e hL)
      (fun g hg => (lastSpec g hg).2.2.2.2)
    have dfg : 0 ≤ (Df*Dg)/2 := by positivity
    exact covRow.trans (mul_le_mul_of_nonneg_left (by linarith only [enoughGroups]) dfg)

/-- S-adic lift of `pisot_target_cap_row_blocks_covariance_bound` under `SadicCommonMatrixBlackBox`. -/
theorem sadic_target_cap_row_blocks_covariance_bound
    (F : PisotSpec.SadicCommonMatrix.CompatibleSubstFamily 4)
    (s_idx : F.ι) (a : Axis) (E : Finset (Edge Cover))
    (L J : Type*) [Fintype L] [Fintype J] (capSize : ℕ)
    (η ε debit : ℝ) (η0 : 0 < η) (ε0 : 0 < ε) (debit0 : 0 < debit) :
    let σ := F.subst s_idx
    ∃ (M depth : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ m ≥ depth, ∀ _margin : ℕ,
      ∃ (origin : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ), 2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N origin (pisotRefinedCoverEdges σ m E)
        ∃ (S : Finset (PinnedLink N a n)) (H_forest : HeldShellForest S),
          let H := H_forest.frameSupport
          ∀ (_hn : 2 ≤ n.val) (_direction : Flat a)
            (s u : Fin (N+1)) (Src D : Finset (Tile a n))
            (_srcChart : ∀ e ∈ Src, (e.1 e.2 - 0).val + 1 < n.val)
            (_endChart : ∀ e ∈ D, (e.1 e.2 - 0).val + 1 < n.val)
            (_recordSrc : ∀ e ∈ Src, let c := refinedWilsonCoreRoute σ m origin 0 n (s,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (_recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute σ m origin 0 n (u,e)
              ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < N+1)
            (f g : Leaf SUtwo a n → ℝ) (_fb : BM f) (_gb : BM g)
            {Df Dg : ℝ} (_Df0 : 0 ≤ Df) (_Dg0 : 0 ≤ Dg)
            (_fosc : ∀ X Y, |f X-f Y| ≤ Df) (_gosc : ∀ X Y, |g X-g Y| ≤ Dg)
            (_fLocal : ∀ X Y, (∀ e ∈ Src, X e = Y e) → f X = f Y)
            (_gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
            (_fInv : ∀ c X, f (repaint a X c) = f X)
            (_gInv : ∀ c X, g (repaint a X c) = g X),
            let Target := refinedWilsonSliceCoreSupport σ m origin 0 n N u D
            let Source := refinedWilsonSliceCoreSupport σ m origin 0 n N s Src
            ∀ (groups layers t_min : ℕ) (first stop : ℕ → ℕ)
              (dates : ℕ → Fin M → ℕ)
              (caps : ℕ → Fin M → Finset (PinnedLink N a n))
              (_ports : ∀ g j, L ≃ ↥(nativeCutReadSupport (caps g j)))
              (_faces : ∀ g j, J ≃ ↥(pinnedCutInteractions (caps g j))),
              (∀ v ∈ Target, t_min ≤ v.1.val) →
              (∀ r ∈ Target, layers < r.1.val ∧ r.1.val+layers < N) →
              (∀ l ∈ Source, ∀ r ∈ Target, l.1.val+layers < r.1.val) →
              (∀ g < groups, first g ≤ stop g ∧ stop g ≤ layers) →
              (∀ g, g + 1 < groups → stop g ≤ first (g + 1)) →
              (∀ g < groups, ∀ j, 0 < dates g j ∧ dates g j + first g < t_min ∧ t_min ≤ dates g j + stop g) →
              (∀ g < groups, ∀ i j, i < j → dates g i + 1 < dates g j) →
              (∀ g < groups, ∀ j v, v ∈ caps g j → v.1.val = dates g j) →
              (∀ g < groups, ∀ j, caps g j ⊆ Chart \ H) →
              (∀ g < groups, ∀ j, (caps g j).card ≤ capSize) →
              (∀ g < groups, ∀ i j : Fin M, i < j →
                ∀ k, first g ≤ k → k < stop g →
                  (caps g i ∆ caps g j) ∆ nativeFreeLayerCut H Target k ⊆ Chart \ H) →
              (∀ g₁ g₂ k₁ k₂, g₁ < groups → g₂ < groups → g₁ ≠ g₂ →
                first g₁ ≤ k₁ → k₁ < stop g₁ → first g₂ ≤ k₂ → k₂ < stop g₂ →
                ∀ i₁ j₁ i₂ j₂ : Fin M, i₁ < j₁ → i₂ < j₂ →
                  Disjoint ((caps g₁ i₁ ∆ caps g₁ j₁) ∆ nativeFreeLayerCut H Target k₁)
                    ((caps g₂ i₂ ∆ caps g₂ j₂) ∆ nativeFreeLayerCut H Target k₂)) →
              (∀ g < groups, ∀ j e, (Fin.last N, e) ∉ caps g j) →
              (∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k) →
              1 + debit * F.beta^m ≤ δ * (groups : ℝ) + η →
              ∀ {β : ℝ}, 1 ≤ β →
                |refinedWilsonCovariance β σ m origin 0 n N s u f g| ≤ (Df*Dg)/2 * η := by
  intro σ
  have pisot' : PisotSpec.IsPisotPoly σ.mat.charpoly F.beta := by
    rw [F.same_mat s_idx]; exact F.pisot
  have irr' : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly) := by
    rw [F.same_mat s_idx]; exact F.irreducible
  exact pisot_target_cap_row_blocks_covariance_bound σ pisot' irr' (F.lengths s_idx) a E
    L J capSize η ε debit η0 ε0 debit0

end
end Foundations.Substitutions.WilsonTick
