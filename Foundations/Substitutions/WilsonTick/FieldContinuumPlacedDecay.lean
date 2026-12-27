import Foundations.Substitutions.WilsonTick.FieldContinuumUnmatchedDecay
import Foundations.Substitutions.WilsonTick.FieldContinuumLayerCapRecut
import Foundations.Substitutions.Dynamics.SadicCommonMatrixBlackBox

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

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

end
end Foundations.Substitutions.WilsonTick
