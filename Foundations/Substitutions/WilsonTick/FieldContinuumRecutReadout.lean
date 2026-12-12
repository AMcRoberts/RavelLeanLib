import Foundations.Substitutions.WilsonTick.FieldContinuumTemporalReframe
/-! Physical Wilson covariance on the placed refinement chart. The endpoint
repaints use the recorded temporal transport. The contour exchanges and
centered exchanges act on the same stationary histories. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators Quaternion
noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}


/-- The fine root and ordered positive spatial core of a recorded read.
The temporal legs still determine its endpoint frames. -/
def refinedWilsonCoreRoute (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (nf : Side) (v : PinnedLink N a n) : Site nf × Walk :=
  let root := (refinedWilsonReadRoute sigma m t b nf v).1
  (stop root (refinedTimePrefix sigma m a v.1.val),substitutionReturnPath sigma m v.2.2.val)

/-- Both coarse endpoint frames after a fine exchange. The two
temporal transports are read on the actual histories before and
after the exchange. They need no coloring assumption. -/
def refinedRecordedCoreFrame (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (direction : Flat a) {nf : Side} {Nf : ℕ}
    (z z' : PairedHistory Nf a nf) (u : Thread SUtwo a nf) (held : Bool)
    (s : Fin (N+1)) (x : Row a n) : WilsonPairedLink :=
  let v : PinnedLink N a n := (s,(x,direction))
  let base := (refinedWilsonReadRoute sigma m t b nf v).1
  let rise := refinedTimePrefix sigma m a s.val
  let before := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) base rise
  let after := travel (HeldShellForest.nativeHistoryLinks z'.1 z'.2) base rise
  if held then after*before⁻¹
  else after*fineExchangeRouteFrame u (stop base rise)*before.swap⁻¹

private theorem travel_core_between_temporal_frames {G : Type*} [Group G] {nf : Side}
    (V : Links (Per nf) G) (x y : Site nf) (rise core : Walk)
    (arrive : stop (stop x rise) core = stop y rise) :
    travel V x ((rise++core)++reverse rise) =
      travel V x rise*travel V (stop x rise) core*(travel V y rise)⁻¹ := by
  rw [travel_append,stop_append,arrive,travel_reverse,travel_append]

set_option maxHeartbeats 1000000 in
private theorem refined_wilson_link_of_core_exchange (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a)
    {nf : Side} {Nf : ℕ} (z z' : PairedHistory Nf a nf)
    (u : Thread SUtwo a nf) (v : PinnedLink N a n) (hn : 2 ≤ n.val)
    (nowrap : (v.2.1 v.2.2-b v.2.2).val+1 < n.val) (held : Bool)
    (coreExchange : let p := refinedWilsonCoreRoute sigma m t b nf v
      let S := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) p.1 p.2
      let g := fineExchangeRouteFrame u
      travel (HeldShellForest.nativeHistoryLinks z'.1 z'.2) p.1 p.2 =
        if held then S else g p.1*S.swap*(g (stop p.1 p.2))⁻¹) :
    let π := refinedWilsonHistory (N := N) sigma m t b z
    let π' := refinedWilsonHistory (N := N) sigma m t b z'
    let old := pinnedHistoryLink π.1 π.2 v
    let frame := refinedRecordedCoreFrame sigma m t b direction z z' u held v.1
    pinnedHistoryLink π'.1 π'.2 v =
      frame v.2.1*(if held then old else old.swap)*(frame (forward a v.2.1 v.2.2))⁻¹ := by
  intro π π' old frame
  let route := refinedWilsonReadRoute sigma m t b nf v
  let target := refinedWilsonReadRoute sigma m t b nf (v.1,(forward a v.2.1 v.2.2,v.2.2))
  let rise := refinedTimePrefix sigma m a v.1.val
  let core := substitutionReturnPath sigma m v.2.2.val
  let V := HeldShellForest.nativeHistoryLinks z.1 z.2
  let V' := HeldShellForest.nativeHistoryLinks z'.1 z'.2
  let P := travel V route.1 rise
  let Q := travel V target.1 rise
  let P' := travel V' route.1 rise
  let Q' := travel V' target.1 rise
  let S := travel V (stop route.1 rise) core
  let S' := travel V' (stop route.1 rise) core
  let g := fineExchangeRouteFrame u
  have arrive : stop (stop route.1 rise) core = stop target.1 rise :=
    (refined_wilson_read_temporal_endpoints sigma m t b nf v hn nowrap).1
  have word : route.2 = (rise++core)++reverse rise :=
    refined_wilson_read_temporal_core sigma m v.1.val v.2.2.val
  have pre : old = P*S*Q⁻¹ := by
    have read := refined_wilson_history_link_read (N := N) sigma m t b z v
    change old = travel V route.1 route.2 at read
    rw [word,travel_core_between_temporal_frames V _ _ _ _ arrive] at read
    exact read
  have post : pinnedHistoryLink π'.1 π'.2 v = P'*S'*Q'⁻¹ := by
    have read := refined_wilson_history_link_read (N := N) sigma m t b z' v
    change pinnedHistoryLink π'.1 π'.2 v = travel V' route.1 route.2 at read
    rw [word,travel_core_between_temporal_frames V' _ _ _ _ arrive] at read
    exact read
  have moved : S' = if held then S else g (stop route.1 rise)*S.swap*(g (stop target.1 rise))⁻¹ := by
    have h := coreExchange
    change S' = if held then S else g (stop route.1 rise)*S.swap*(g (stop (stop route.1 rise) core))⁻¹ at h
    rw [arrive] at h
    exact h
  rw [post,pre,moved]
  cases held
  · change P'*(g (stop route.1 rise)*S.swap*(g (stop target.1 rise))⁻¹)*Q'⁻¹ =
      (P'*g (stop route.1 rise)*P.swap⁻¹)*(P*S*Q⁻¹).swap*
        (Q'*g (stop target.1 rise)*Q.swap⁻¹)⁻¹
    rw [show (P*S*Q⁻¹).swap = P.swap*S.swap*Q.swap⁻¹ from rfl]
    group
  · change P'*S*Q'⁻¹ = (P'*P⁻¹)*(P*S*Q⁻¹)*(Q'*Q⁻¹)⁻¹
    group

set_option maxHeartbeats 1000000 in
/-- A pure spatial core suffices to transport the whole recut link.
The two temporal legs contribute only coherent site frames. -/
theorem refined_wilson_link_exchange_in_core_frame (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a)
    {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf)
    (Rf : Finset (PinnedLink Nf a nf)) (U : ShellInteriorField Rf → Thread SUtwo a nf)
    (noParent : ∀ e : Tile a nf, (0,e) ∉ Rf) (v : PinnedLink N a n) (hn : 2 ≤ n.val)
    (nowrap : (v.2.1 v.2.2-b v.2.2).val+1 < n.val) (held : Bool)
    (sides : let core := refinedWilsonCoreRoute sigma m t b nf v
      WilsonFineRouteColor Rf core.1 core.2 held) :
    let z' := exchangeSelectedShell Rf U z
    let π := refinedWilsonHistory (N := N) sigma m t b z
    let π' := refinedWilsonHistory (N := N) sigma m t b z'
    let old := pinnedHistoryLink π.1 π.2 v
    let frame := refinedRecordedCoreFrame sigma m t b direction z z'
      (U ((joinStationaryShell Rf).symm z).1) held v.1
    pinnedHistoryLink π'.1 π'.2 v =
      frame v.2.1*(if held then old else old.swap)*(frame (forward a v.2.1 v.2.2))⁻¹ := by
  exact refined_wilson_link_of_core_exchange sigma m t b direction z (exchangeSelectedShell Rf U z)
    (U ((joinStationaryShell Rf).symm z).1) v hn nowrap held
    (fine_route_exchange_read Rf U noParent z (refinedWilsonCoreRoute sigma m t b nf v).1
      (refinedWilsonCoreRoute sigma m t b nf v).2 held sides)

/-- The two original leaves of a recorded slice. -/
def recordedHistorySlice (w : PairedHistory N a n) (s : Fin (N+1)) : WilsonSlicePair a n :=
  Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 s

theorem recorded_history_slice_continuous (s : Fin (N+1)) :
    Continuous (fun w : PairedHistory N a n => recordedHistorySlice w s) := by
  induction s using Fin.cases
  · exact continuous_fst
  · rename_i j
    change Continuous (fun w : PairedHistory N a n => w.2 j)
    exact (continuous_apply j).comp continuous_snd

private theorem refined_core_slice_read_of_core_exchange (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a) {nf : Side} {Nf : ℕ}
    (z z' : PairedHistory Nf a nf) (u : Thread SUtwo a nf) (hn : 2 ≤ n.val)
    (s : Fin (N+1)) (S : Finset (Tile a n)) (held : Bool)
    (nowrap : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (cores : ∀ e ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,e)
      let S := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) p.1 p.2
      let g := fineExchangeRouteFrame u
      travel (HeldShellForest.nativeHistoryLinks z'.1 z'.2) p.1 p.2 =
        if held then S else g p.1*S.swap*(g (stop p.1 p.2))⁻¹)
    (f : Leaf SUtwo a n → ℝ)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gaugeInv : ∀ u X, f (repaint a X u) = f X) :
    let π := refinedWilsonHistory (N := N) sigma m t b
    let old := recordedHistorySlice (π z) s
    let new := recordedHistorySlice (π z') s
    (f new.1,f new.2) = if held then (f old.1,f old.2) else (f old.2,f old.1) := by
  intro π old new
  let frames := refinedRecordedCoreFrame sigma m t b direction z z' u held s
  let X := if held then old else old.swap
  have one (e : Tile a n) (he : e ∈ S) : new.1 e =
      repaint a X.1 (fun v => (frames v).1) e := by
    have h := refined_wilson_link_of_core_exchange sigma m t b direction z z' u
      (s,e) hn (nowrap e he) held (cores e he)
    have a := congrArg Prod.fst h
    cases held <;> exact a
  have two (e : Tile a n) (he : e ∈ S) : new.2 e =
      repaint a X.2 (fun v => (frames v).2) e := by
    have h := refined_wilson_link_of_core_exchange sigma m t b direction z z' u
      (s,e) hn (nowrap e he) held (cores e he)
    have a := congrArg Prod.snd h
    cases held <;> exact a
  have f₁ := (localRead _ _ one).trans (gaugeInv (fun v => (frames v).1) X.1)
  have f₂ := (localRead _ _ two).trans (gaugeInv (fun v => (frames v).2) X.2)
  have pair : (f new.1,f new.2) = (f X.1,f X.2) := Prod.ext f₁ f₂
  cases held <;> exact pair

/-- A physical slice test depends only on its supported spatial
cores. Its two scalar readings either both stay fixed or exchange.
All temporal prefixes may be changed by the fine involution. -/
theorem refined_core_slice_read_exchange (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (direction : Flat a) {nf : Side} {Nf : ℕ}
    (z : PairedHistory Nf a nf)
    (Rf : Finset (PinnedLink Nf a nf)) (U : ShellInteriorField Rf → Thread SUtwo a nf)
    (noParent : ∀ e : Tile a nf, (0,e) ∉ Rf) (hn : 2 ≤ n.val)
    (s : Fin (N+1)) (S : Finset (Tile a n)) (held : Bool)
    (nowrap : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (cores : ∀ e ∈ S, let core := refinedWilsonCoreRoute sigma m t b nf (s,e)
      WilsonFineRouteColor Rf core.1 core.2 held)
    (f : Leaf SUtwo a n → ℝ)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gaugeInv : ∀ u X, f (repaint a X u) = f X) :
    let π := refinedWilsonHistory (N := N) sigma m t b
    let old := recordedHistorySlice (π z) s
    let new := recordedHistorySlice (π (exchangeSelectedShell Rf U z)) s
    (f new.1,f new.2) = if held then (f old.1,f old.2) else (f old.2,f old.1) := by
  exact refined_core_slice_read_of_core_exchange sigma m t b direction z (exchangeSelectedShell Rf U z)
    (U ((joinStationaryShell Rf).symm z).1) hn s S held nowrap
    (fun e he => fine_route_exchange_read Rf U noParent z (refinedWilsonCoreRoute sigma m t b nf (s,e)).1
      (refinedWilsonCoreRoute sigma m t b nf (s,e)).2 held (cores e he)) f localRead gaugeInv

/-- The physical two-point difference on the two replicas of the
recut chart. The factor of two is removed when taking covariance. -/
def refinedWilsonPairReadout (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (s u : Fin (N+1))
    (f g : Leaf SUtwo a n → ℝ) (z : PairedHistory Nf a nf) : ℝ :=
  let π := refinedWilsonHistory (N := N) sigma m t b z
  let x := recordedHistorySlice π s
  let y := recordedHistorySlice π u
  (f x.1-f x.2)*(g y.1-g y.2)

theorem refined_wilson_pair_readout_bm (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (s u : Fin (N+1))
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g) :
    BM (refinedWilsonPairReadout (nf := nf) (Nf := Nf) sigma m t b s u f g) := by
  have πm := (continuous_refined_wilson_history (N := N) (nf := nf) (Nf := Nf) sigma m t b).measurable
  have sm := (recorded_history_slice_continuous (a := a) (n := n) s).measurable.comp πm
  have um := (recorded_history_slice_continuous (a := a) (n := n) u).measurable.comp πm
  exact ((Replica.bm_comp fb sm.fst).sub (Replica.bm_comp fb sm.snd)).mul
    ((Replica.bm_comp gb um.fst).sub (Replica.bm_comp gb um.snd))

/-- Holding the source cores and exchanging the terminal cores flips
the actual two-point read. The endpoint gauges disappear from the
scalar observables. -/
theorem refined_wilson_pair_readout_odd (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (direction : Flat a) {nf : Side} {Nf : ℕ} (hn : 2 ≤ n.val)
    (R : Finset (PinnedLink Nf a nf)) (U : ShellInteriorField R → Thread SUtwo a nf)
    (noParent : ∀ e : Tile a nf, (0,e) ∉ R)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (srcCores : ∀ e ∈ S, let core := refinedWilsonCoreRoute sigma m t b nf (s,e)
      WilsonFineRouteColor R core.1 core.2 true)
    (endCores : ∀ e ∈ D, let core := refinedWilsonCoreRoute sigma m t b nf (u,e)
      WilsonFineRouteColor R core.1 core.2 false)
    (f g : Leaf SUtwo a n → ℝ)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    (z : PairedHistory Nf a nf) :
    refinedWilsonPairReadout sigma m t b s u f g (exchangeSelectedShell R U z) =
      -refinedWilsonPairReadout sigma m t b s u f g z := by
  have first := refined_core_slice_read_exchange sigma m t b direction z R U noParent hn
    s S true srcChart srcCores f fLocal fInv
  have second := refined_core_slice_read_exchange sigma m t b direction z R U noParent hn
    u D false endChart endCores g gLocal gInv
  simp only [if_true] at first
  simp only [Bool.false_eq_true,if_false] at second
  have f₁ := congrArg (fun p : ℝ × ℝ => p.1) first
  have f₂ := congrArg (fun p : ℝ × ℝ => p.2) first
  have g₁ := congrArg (fun p : ℝ × ℝ => p.1) second
  have g₂ := congrArg (fun p : ℝ × ℝ => p.2) second
  dsimp only at f₁ f₂ g₁ g₂
  dsimp only [refinedWilsonPairReadout]
  rw [f₁,f₂,g₁,g₂]
  ring

set_option synthInstance.maxHeartbeats 200000 in
/-- Independence of the two physical histories for arbitrary bounded
reads. The two stationary parents are both included. -/
theorem wilson_stationary_pair_history_product_mean {β : ℝ} (hβ : 0 ≤ β)
    (F G : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) → ℝ) (fb : BM F) (gb : BM G) :
    let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ w,F (pairedHistoryFirst w)*G (pairedHistorySecond w) ∂law) =
      (∫ w,F (pairedHistoryFirst w) ∂law)*(∫ w,G (pairedHistoryFirst w) ∂law) := by
  intro law
  let R : Finset (PinnedLink N a n) := ∅
  let x : ShellInteriorField R := fun _ => 1
  let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
  let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
  have same : Q = L := rfl
  let _ : IsProbabilityMeasure L := wilson_single_shell_exterior_probability hβ R _
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ N
  let J (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :=
    joinStationaryShell R (x,zipShellExterior R y)
  let q (y : WilsonShellExteriorLeaf R) := joinSingleShell R (fun v => (x v).1) y
  let H := wilsonHeldPairWeight β R x
  have unique (y : ShellInteriorField R) : y = x := by
    funext v
    exact (Finset.notMem_empty _ v.2).elim
  have split (P : PairedHistory N a n → ℝ) (pb : BM P) :
      (∫ w,P w ∂law) = H*(∫ y,P (J y) ∂L.prod L) := by
    change (∫ w,P w ∂wilsonStationaryPairPathLaw β N) = _
    rw [wilson_stationary_pair_path_integral_normalized_shell hβ R P pb]
    have e (y : ShellInteriorField R) : y = x := unique y
    simp_rw [e]
    rw [integral_const,probReal_univ,one_smul]
    change H*(∫ y,P (J y) ∂L.prod Q) = _
    rw [same]
  have H1 : H = 1 := by
    simpa using (split (fun _ => (1:ℝ)) (BM.const 1)).symm
  have first (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      pairedHistoryFirst (J y) = q y.1 :=
    (join_shell_replica_projection R x y).1
  have second (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      pairedHistorySecond (J y) = q y.2 :=
    (join_shell_replica_projection R x y).2
  have one (P : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) → ℝ) (pb : BM P) :
      (∫ w,P (pairedHistoryFirst w) ∂law) = ∫ y,P (q y) ∂L := by
    have h := split (P ∘ pairedHistoryFirst) (Replica.bm_comp pb measurable_paired_history_first)
    simp_rw [Function.comp_apply,first,H1,one_mul] at h
    rw [h]
    simpa only [mul_one,integral_const,probReal_univ,one_smul] using
      (integral_prod_mul (μ := L) (ν := L) (fun y => P (q y)) (fun _ => (1:ℝ)))
  have fb' := Replica.bm_comp fb measurable_paired_history_first
  have gb' := Replica.bm_comp gb measurable_paired_history_second
  have eq := split (fun w => F (pairedHistoryFirst w)*G (pairedHistorySecond w)) (fb'.mul gb')
  simp_rw [first,second,H1,one_mul] at eq
  rw [eq,one F fb,one G gb]
  exact integral_prod_mul (μ := L) (ν := L) (fun y => F (q y)) (fun y => G (q y))

/-- The product of the two replica differences is exactly twice
the connected read on the original single-sheet marginal. -/
theorem wilson_stationary_pair_single_history_covariance {β : ℝ} (hβ : 0 ≤ β)
    (F G : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) → ℝ) (fb : BM F) (gb : BM G) :
    let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let single := law.map pairedHistoryFirst
    (∫ w,(F (pairedHistoryFirst w)-F (pairedHistorySecond w))*
      (G (pairedHistoryFirst w)-G (pairedHistorySecond w)) ∂law) =
      2*((∫ z,F z*G z ∂single)-(∫ z,F z ∂single)*(∫ z,G z ∂single)) := by
  intro law single
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ N
  let f₁ (w : PairedHistory N a n) := F (pairedHistoryFirst w)
  let f₂ (w : PairedHistory N a n) := F (pairedHistorySecond w)
  let g₁ (w : PairedHistory N a n) := G (pairedHistoryFirst w)
  let g₂ (w : PairedHistory N a n) := G (pairedHistorySecond w)
  have f₁b : BM f₁ := Replica.bm_comp fb measurable_paired_history_first
  have f₂b : BM f₂ := Replica.bm_comp fb measurable_paired_history_second
  have g₁b : BM g₁ := Replica.bm_comp gb measurable_paired_history_first
  have g₂b : BM g₂ := Replica.bm_comp gb measurable_paired_history_second
  have both : (∫ w,f₂ w*g₂ w ∂law) = ∫ w,f₁ w*g₁ w ∂law := by
    have h := wilson_stationary_pair_history_marginals_eq (a := a) (n := n) (N := N) hβ
    change law.map pairedHistorySecond = law.map pairedHistoryFirst at h
    calc
      _ = ∫ z,F z*G z ∂law.map pairedHistorySecond := by
        rw [integral_map measurable_paired_history_second.aemeasurable (fb.mul gb).1.aestronglyMeasurable]
      _ = _ := by
        rw [h,integral_map measurable_paired_history_first.aemeasurable (fb.mul gb).1.aestronglyMeasurable]
  change (∫ w,(f₁ w-f₂ w)*(g₁ w-g₂ w) ∂law) = _
  simp_rw [sub_mul,mul_sub]
  have I₁ : Integrable (fun w => f₁ w*g₁ w-f₁ w*g₂ w) law :=
    (f₁b.mul g₁b).int.sub (f₁b.mul g₂b).int
  have I₂ : Integrable (fun w => f₂ w*g₁ w-f₂ w*g₂ w) law :=
    (f₂b.mul g₁b).int.sub (f₂b.mul g₂b).int
  rw [integral_sub I₁ I₂,
    integral_sub (f₁b.mul g₁b).int (f₁b.mul g₂b).int,
    integral_sub (f₂b.mul g₁b).int (f₂b.mul g₂b).int,both]
  have cross₁ : (∫ w,f₁ w*g₂ w ∂law) = (∫ w,f₁ w ∂law)*(∫ w,g₁ w ∂law) :=
    wilson_stationary_pair_history_product_mean hβ F G fb gb
  have cross₂ : (∫ w,f₂ w*g₁ w ∂law) = (∫ w,g₁ w ∂law)*(∫ w,f₁ w ∂law) := by
    simp_rw [mul_comm (f₂ _) (g₁ _)]
    exact wilson_stationary_pair_history_product_mean hβ G F gb fb
  rw [cross₁,cross₂]
  unfold single
  rw [integral_map measurable_paired_history_first.aemeasurable (fb.mul gb).1.aestronglyMeasurable,
    integral_map measurable_paired_history_first.aemeasurable fb.1.aestronglyMeasurable,
    integral_map measurable_paired_history_first.aemeasurable gb.1.aestronglyMeasurable]
  change _ = 2*(∫ w,f₁ w*g₁ w ∂law)-2*((∫ w,f₁ w ∂law)*(∫ w,g₁ w ∂law))
  ring

/-- A single sheet read in the same recorded chart used for the pair
history. The diagonal input only supplies the unused second sheet. -/
def refinedWilsonSingleSlice (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (s : Fin (N+1))
    (z : Leaf SUtwo a nf × (Fin Nf → Leaf SUtwo a nf)) : Leaf SUtwo a n :=
  let w : PairedHistory Nf a nf := ((z.1,z.1),fun j => (z.2 j,z.2 j))
  (recordedHistorySlice (refinedWilsonHistory sigma m t b w) s).1

theorem refined_wilson_single_slice_continuous (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (s : Fin (N+1)) :
    Continuous (refinedWilsonSingleSlice sigma m t b (nf := nf) (Nf := Nf) s) := by
  have diag : Continuous (fun z : Leaf SUtwo a nf × (Fin Nf → Leaf SUtwo a nf) =>
      ((z.1,z.1),fun j => (z.2 j,z.2 j))) :=
    (continuous_fst.prodMk continuous_fst).prodMk (continuous_pi fun j =>
      let h := (continuous_apply j).comp continuous_snd
      h.prodMk h)
  exact (recorded_history_slice_continuous (a := a) (n := n) s).fst.comp
    ((continuous_refined_wilson_history sigma m t b).comp diag)

theorem refined_wilson_single_slice_first (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (s : Fin (N+1)) (z : PairedHistory Nf a nf) :
    refinedWilsonSingleSlice sigma m t b s (pairedHistoryFirst z) =
      (recordedHistorySlice (refinedWilsonHistory sigma m t b z) s).1 := by
  funext e
  let y : PairedHistory Nf a nf := ((z.1.1,z.1.1),fun j => ((z.2 j).1,(z.2 j).1))
  let route := refinedWilsonReadRoute sigma m t b nf (s,e)
  have read (w : PairedHistory Nf a nf) :
      (recordedHistorySlice (refinedWilsonHistory sigma m t b w) s).1 e =
        (travel (HeldShellForest.nativeHistoryLinks w.1 w.2) route.1 route.2).1 :=
    congrArg Prod.fst (refined_wilson_history_link_read sigma m t b w (s,e))
  change (recordedHistorySlice (refinedWilsonHistory sigma m t b y) s).1 e = _
  rw [read y,read z,HeldShellForest.travel_pair_components,HeldShellForest.travel_pair_components]
  rfl

theorem refined_wilson_single_slice_second (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (s : Fin (N+1)) (z : PairedHistory Nf a nf) :
    refinedWilsonSingleSlice sigma m t b s (pairedHistorySecond z) =
      (recordedHistorySlice (refinedWilsonHistory sigma m t b z) s).2 := by
  have h := refined_wilson_single_slice_first sigma m t b s (swapPairedHistory z)
  rw [refined_wilson_history_swap] at h
  have node (w : PairedHistory N a n) : (recordedHistorySlice (swapPairedHistory w) s).1 =
      (recordedHistorySlice w s).2 := by
    induction s using Fin.cases <;> rfl
  rwa [node] at h

set_option maxHeartbeats 1000000 in
/-- The ordered stationary exchange identity before taking absolute odds. -/
theorem wilson_stationary_ordered_odd_read_identity {β : ℝ} (hβ : 0 ≤ β)
    (M : ℕ) (A : ℕ → PairedHistory N a n → ℝ) (T : ℕ → PairedHistory N a n → PairedHistory N a n)
    (Am : ∀ k < M, Measurable (A k))
    (pres : ∀ k < M,
      let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
      MeasurePreserving (T k) base base)
    (inv : ∀ k < M, Function.Involutive (T k))
    (weight : ∀ k < M, ∀ w,
      wilsonHistoryDensity (wilsonDirectPairRow β) (T k w).1 (T k w).2 =
        Real.exp (-A k w)*wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2)
    (earlier : ∀ i k, i < k → k < M → ∀ w, A i (T k w) = A i w)
    (F : PairedHistory N a n → ℝ) (fb : BM F)
    (odd : ∀ k < M, ∀ w, F (T k w) = -F w) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ w,F w ∂μ) = ∫ w,F w*(∏ i ∈ Finset.range M,contourOdds (A i w)) ∂μ := by
  intro μ
  let ν := Slice.trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let d (w : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have reverse (k) (hk : k < M) (w) : A k (T k w) = -A k w := by
    have eq : Real.exp (-A k (T k w)+ -A k w) = 1 := by
      apply mul_right_cancel₀ (pinned_direct_history_density_pos hβ w.1 w.2).ne'
      rw [Real.exp_add,mul_assoc,← weight k hk w,← weight k hk (T k w),inv k hk w,one_mul]
    have expEq := Real.exp_injective (eq.trans Real.exp_zero.symm)
    linarith only [expEq]
  have signed := integral_eq_ordered_contourOdds_product (μ := base) db fb M A T
    Am pres odd weight reverse earlier
  have integralNative (G : PairedHistory N a n → ℝ) (Gb : BM G) :
      (∫ w,G w ∂μ) = ∫ w,d w*G w ∂base := by
    rw [wilson_stationary_pair_path_integral hβ Gb]
    exact (integral_prod _ ((db.mul Gb).int (μ := base))).symm
  let Q (w : PairedHistory N a n) := ∏ i ∈ Finset.range M,contourOdds (A i w)
  have point (k) (w : PairedHistory N a n) : |contourOdds (A k w)| ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)
  have qb : BM Q := ⟨Finset.measurable_prod _ (fun i hi => continuous_contourOdds.measurable.comp (Am i (Finset.mem_range.mp hi))),1,
    fun w => by
      unfold Q
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => point i w)⟩
  have eq : (∫ w,F w ∂μ) = ∫ w,F w*Q w ∂μ := by
    rw [integralNative F fb,integralNative _ (fb.mul qb)]
    simpa only [Q,mul_assoc] using signed
  exact eq

/-- Ordered odd exchanges on the original stationary path law give
the native absolute-odds bound. Only earlier actions must be fixed
by later exchanges. -/
theorem wilson_stationary_ordered_odd_read_survival {β : ℝ} (hβ : 0 ≤ β)
    (M : ℕ) (A : ℕ → PairedHistory N a n → ℝ) (T : ℕ → PairedHistory N a n → PairedHistory N a n)
    (Am : ∀ k < M, Measurable (A k))
    (pres : ∀ k < M,
      let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
      MeasurePreserving (T k) base base)
    (inv : ∀ k < M, Function.Involutive (T k))
    (weight : ∀ k < M, ∀ w,
      wilsonHistoryDensity (wilsonDirectPairRow β) (T k w).1 (T k w).2 =
        Real.exp (-A k w)*wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2)
    (earlier : ∀ i k, i < k → k < M → ∀ w, A i (T k w) = A i w)
    (F : PairedHistory N a n → ℝ) (fb : BM F)
    (odd : ∀ k < M, ∀ w, F (T k w) = -F w)
    {L : ℝ} (bound : ∀ w, |F w| ≤ L) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    |∫ w,F w ∂μ| ≤ L*(∫ w,∏ i ∈ Finset.range M,|contourOdds (A i w)| ∂μ) := by
  intro μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let Q (w : PairedHistory N a n) := ∏ i ∈ Finset.range M,contourOdds (A i w)
  have point (k) (w : PairedHistory N a n) : |contourOdds (A k w)| ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)
  have qb : BM Q := ⟨Finset.measurable_prod _ (fun i hi => continuous_contourOdds.measurable.comp (Am i (Finset.mem_range.mp hi))),1,
    fun w => by
      unfold Q
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => point i w)⟩
  have qabs : BM (fun w => |Q w|) := ⟨qb.1.abs,1,fun w => by
    rw [abs_abs]
    unfold Q
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => point i w)⟩
  have eq := wilson_stationary_ordered_odd_read_identity hβ M A T Am pres inv weight earlier F fb odd
  have absI : Integrable (fun w => |F w*Q w|) μ := (fb.mul qb).int.abs
  have cmp := integral_mono absI (qabs.int.const_mul L) fun w => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bound w) (abs_nonneg _)
  change (∫ w,|F w*Q w| ∂μ) ≤ ∫ w,L*|Q w| ∂μ at cmp
  rw [integral_const_mul] at cmp
  rw [eq]
  have absolute : |∫ w,F w*Q w ∂μ| ≤ ∫ w,|F w*Q w| ∂μ := abs_integral_le_integral_abs
  exact absolute.trans (by simpa only [Q,Finset.abs_prod] using cmp)

/-- A connected two-point read of the recut field on the original
physical single-sheet marginal. The coordinates are not assigned a
new Gibbs density after recutting. -/
def refinedWilsonCovariance (β : ℝ) (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (nf : Side) (Nf : ℕ) (s u : Fin (N+1)) (f g : Leaf SUtwo a n → ℝ) : ℝ :=
  let μ := (wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf).map pairedHistoryFirst
  let F := f ∘ refinedWilsonSingleSlice sigma m t b (nf := nf) (Nf := Nf) s
  let G := g ∘ refinedWilsonSingleSlice sigma m t b (nf := nf) (Nf := Nf) u
  (∫ z,F z*G z ∂μ)-(∫ z,F z ∂μ)*(∫ z,G z ∂μ)

theorem refined_wilson_pair_readout_covariance {β : ℝ} (hβ : 0 ≤ β)
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (nf : Side) (Nf : ℕ) (s u : Fin (N+1)) (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g) :
    (∫ w,refinedWilsonPairReadout sigma m t b s u f g w
      ∂wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf) =
        2*refinedWilsonCovariance β sigma m t b nf Nf s u f g := by
  let F := f ∘ refinedWilsonSingleSlice sigma m t b (nf := nf) (Nf := Nf) s
  let G := g ∘ refinedWilsonSingleSlice sigma m t b (nf := nf) (Nf := Nf) u
  have Fb : BM F := Replica.bm_comp fb (refined_wilson_single_slice_continuous sigma m t b s).measurable
  have Gb : BM G := Replica.bm_comp gb (refined_wilson_single_slice_continuous sigma m t b u).measurable
  have h := wilson_stationary_pair_single_history_covariance hβ F G Fb Gb
  dsimp only [F,G,Function.comp_apply] at h
  simp_rw [refined_wilson_single_slice_first,refined_wilson_single_slice_second] at h
  exact h

/-- The actual recut physical covariance is bounded by the odds of the
native exchanges. Only the observed spatial cores are colored. The
fine action still includes every straddling physical interaction. -/
theorem refined_wilson_covariance_le_shell_survival {β Df Dg : ℝ} (hβ : 0 ≤ β)
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n)) (f g : Leaf SUtwo a n → ℝ)
    (fb : BM f) (gb : BM g) (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (M : ℕ) (R : ℕ → Finset (PinnedLink Nf a nf))
    (U : ∀ k, ShellInteriorField (R k) → Thread SUtwo a nf) (Um : ∀ k, Measurable (U k))
    (noParent : ∀ k < M, ∀ e : Tile a nf, (0,e) ∉ R k)
    (nested : ∀ i k, i < k → k < M → pinnedContourGrow (R i) ⊆ R k)
    (srcCore : ∀ k < M, ∀ e ∈ S, let core := refinedWilsonCoreRoute sigma m t b nf (s,e)
      WilsonFineRouteColor (R k) core.1 core.2 true)
    (endCore : ∀ k < M, ∀ e ∈ D, let core := refinedWilsonCoreRoute sigma m t b nf (u,e)
      WilsonFineRouteColor (R k) core.1 core.2 false) :
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(∫ w,∏ k ∈ Finset.range M,|contourOdds (selectedShellLogAction β (R k) (U k) w)|
        ∂wilsonStationaryPairPathLaw β Nf) := by
  classical
  let T k := exchangeSelectedShell (R k) (U k)
  let A k := selectedShellLogAction β (R k) (U k)
  let F := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g
  have B := wilson_stationary_ordered_odd_read_survival hβ M A T
    (fun k _ => (selected_shell_log_action_bm hβ (R k) (U k) (Um k)).1)
    (fun k _ => exchange_selected_shell_preserving hβ (R k) (U k) (Um k))
    (fun k _ => exchange_selected_shell_involutive (R k) (U k))
    (fun k h => selected_shell_log_density hβ (R k) (U k) (noParent k h))
    (by
      intro i k hi hk w
      have fixed := exchange_selected_shell_fixes_interior (R k) (U k) (noParent k hk) w
      apply selected_shell_log_action_congr
      · exact fun v hv => fixed v (nested i k hi hk (Finset.mem_union_left _ hv))
      · intro x hx v hv
        obtain ⟨_,⟨u,hu,inside⟩,_⟩ := Finset.mem_filter.mp hx
        exact fixed v (nested i k hi hk (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hv,u,hu,inside⟩))))
    F (refined_wilson_pair_readout_bm sigma m t b s u f g fb gb)
    (fun k hk w => refined_wilson_pair_readout_odd sigma m t b direction hn (R k) (U k)
      (noParent k hk) s u S D srcChart endChart (srcCore k hk) (endCore k hk)
      f g fLocal gLocal fInv gInv w)
    (L := Df*Dg)
    (fun w => by
      dsimp only [F,refinedWilsonPairReadout]
      rw [abs_mul]
      exact mul_le_mul (fosc _ _) (gosc _ _) (abs_nonneg _) Df0)
  have eq := refined_wilson_pair_readout_covariance hβ sigma m t b nf Nf s u f g fb gb
  change (∫ w,F w ∂wilsonStationaryPairPathLaw β Nf) = _ at eq
  dsimp only at B
  rw [eq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at B
  change 2*|refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤ _ at B
  linarith only [B]

/-- The actual fine spatial addresses used by the cores of a slice
observable, including all of its supported coarse links. -/
def refinedWilsonSliceCoreSupport (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (nf : Side) (Nf : ℕ) (s : Fin (N+1)) (S : Finset (Tile a n)) :
    Finset (PinnedLink Nf a nf) :=
  S.biUnion fun e =>
    let core := refinedWilsonCoreRoute sigma m t b nf (s,e)
    wilsonFineRouteSupport Nf a core.1 core.2

private theorem refined_wilson_core_support_mem (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (nf : Side) (Nf : ℕ)
    (s : Fin (N+1)) (S : Finset (Tile a n)) (e : Tile a n) (he : e ∈ S)
    (l : Edge (Site nf)) (hl : l ∈ returnReadLinks
      (refinedWilsonCoreRoute sigma m t b nf (s,e)).1 (refinedWilsonCoreRoute sigma m t b nf (s,e)).2)
    (space : l.2 ≠ a) (time : (l.1 a).val < Nf+1) :
    wilsonFineHistoryAddress l space time ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf s S := by
  refine Finset.mem_biUnion.mpr ⟨e,he,?_⟩
  unfold wilsonFineRouteSupport
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl,space,time,rfl⟩

/-- Grow a native Wilson cut by its actual straddling interaction
support, starting from an arbitrary set of recorded addresses. -/
def pinnedContourLayers (R : Finset (PinnedLink N a n)) : ℕ → Finset (PinnedLink N a n)
  | 0 => R
  | j+1 => pinnedContourGrow (pinnedContourLayers R j)

theorem pinned_contour_layers_mono (R : Finset (PinnedLink N a n)) :
    Monotone (pinnedContourLayers R) := by
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_union_left

theorem pinned_contour_layers_time_witness (R : Finset (PinnedLink N a n))
    (r : ℕ) (v : PinnedLink N a n) (hv : v ∈ pinnedContourLayers R r) :
    ∃ u ∈ R, v.1.val ≤ u.1.val+r ∧ u.1.val ≤ v.1.val+r := by
  classical
  induction r generalizing v with
  | zero => exact ⟨v,hv,by simp,by simp⟩
  | succ r ih =>
    rcases Finset.mem_union.mp hv with old|fresh
    · obtain ⟨u,hu,h₁,h₂⟩ := ih v old
      exact ⟨u,hu,by omega,by omega⟩
    · obtain ⟨k,hv',q,hq,inside⟩ := (Finset.mem_filter.mp fresh).2
      obtain ⟨u,hu,h₁,h₂⟩ := ih q inside
      have left := pinned_interaction_time_le_succ hv' hq
      have right := pinned_interaction_time_le_succ hq hv'
      exact ⟨u,hu,by omega,by omega⟩

/-- A chronologically separated pair of core stencils produces a
family of actual Wilson shells. The shells include every physical
plaquette touched by the growing support, including off-chart faces. -/
theorem refined_wilson_core_gap_shells (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (nf : Side) (Nf : ℕ) (s u : Fin (N+1)) (S D : Finset (Tile a n)) (M : ℕ)
    (recordSrc : ∀ e ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let p := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (buffer : ∀ v ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf s S, M < v.1.val)
    (gap : ∀ v ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf s S,
      ∀ w ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf u D, v.1.val+M < w.1.val) :
    let R := pinnedContourLayers (refinedWilsonSliceCoreSupport sigma m t b nf Nf s S)
    (∀ k < M, ∀ e : Tile a nf, (0,e) ∉ R k) ∧
      (∀ i k, i < k → k < M → pinnedContourGrow (R i) ⊆ R k) ∧
      (∀ k < M, ∀ e ∈ S, let core := refinedWilsonCoreRoute sigma m t b nf (s,e)
        WilsonFineRouteColor (R k) core.1 core.2 true) ∧
      (∀ k < M, ∀ e ∈ D, let core := refinedWilsonCoreRoute sigma m t b nf (u,e)
        WilsonFineRouteColor (R k) core.1 core.2 false) := by
  intro R
  let base := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk e he
    obtain ⟨v,hv,_,h⟩ := pinned_contour_layers_time_witness base k (0,e) he
    have hb := buffer v hv
    dsimp only [Fin.val_zero] at h
    omega
  · intro i k hi hk
    exact pinned_contour_layers_mono base hi
  · intro k hk e he core l hl space
    let time := recordSrc e he l hl
    let v := wilsonFineHistoryAddress l space time
    have baseMem : v ∈ base := refined_wilson_core_support_mem sigma m t b nf Nf s S e he l hl space time
    have here : v ∈ R k := pinned_contour_layers_mono base (Nat.zero_le k) baseMem
    exact ⟨time,⟨fun _ => rfl,fun _ => here⟩⟩
  · intro k hk e he core l hl space
    let time := recordEnd e he l hl
    let v := wilsonFineHistoryAddress l space time
    have endMem := refined_wilson_core_support_mem sigma m t b nf Nf u D e he l hl space time
    have out : v ∉ R k := by
      intro inside
      obtain ⟨q,hq,reach,_⟩ := pinned_contour_layers_time_witness base k v inside
      have h := gap q hq v endMem
      omega
    exact ⟨time,⟨fun h => (out h).elim,fun h => Bool.noConfusion h⟩⟩

/-- The integer start of the spatial core after the recorded rise. -/
def refinedWilsonCoreCoverStart (sigma : PisotSpec.Subst 4) (m : ℕ)
    (b : Row a n) (v : PinnedLink N a n) : Cover :=
  (sigma.mat^m).mulVec (wilsonChartIntegerRow b v.2.1+(v.1.val:ℤ) • (step a : Cover))

private theorem cover_stop_recorded_rise (x : Cover) (a : Axis) (s : ℕ) :
    stop x (List.replicate s (posDir a)) = x+(s:ℤ) • (step a : Cover) := by
  induction s generalizing x with
  | zero => simp [stop]
  | succ s ih =>
    rw [List.replicate_succ,stop,Step.vec_pos,ih,Nat.cast_succ,add_zsmul,one_zsmul]
    abel

/-- A physical core read has an exact integer address in the
substituted chart, including its original coarse time. -/
theorem refined_wilson_core_read_cover (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (nf : Side) (S : Finset (PinnedLink N a n))
    (v : PinnedLink N a n) (hv : v ∈ S) (e : Edge (Site nf))
    (he : e ∈ returnReadLinks (refinedWilsonCoreRoute sigma m t b nf v).1
      (refinedWilsonCoreRoute sigma m t b nf v).2) :
    ∃ l ∈ coverReturnReadLinks (refinedWilsonCoreCoverStart sigma m b v)
        (substitutionReturnPath sigma m v.2.2.val),
      l ∈ pisotRefinedCoverEdges sigma m (wilsonRefinedChartEdges b S) ∧
        e = (exchangeTorusSite nf (t+l.1),l.2) := by
  let x := wilsonChartIntegerRow b v.2.1
  let base := (sigma.mat^m).mulVec x
  let rise := List.replicate v.1.val (posDir a)
  let endpt := refinedWilsonCoreCoverStart sigma m b v
  have endpoint : stop base (refineReturnWalk (substitutionReturnPath sigma m) rise) = endpt := by
    unfold endpt refinedWilsonCoreCoverStart base rise
    rw [refine_return_stop _ _ (substitution_cover_endpoint sigma m),cover_stop_recorded_rise]
  have project := wilson_cover_project_stop nf t base (refineReturnWalk (substitutionReturnPath sigma m) rise)
  change e ∈ returnReadLinks (stop (exchangeTorusSite nf (t+base))
    (refineReturnWalk (substitutionReturnPath sigma m) rise)) (substitutionReturnPath sigma m v.2.2.val) at he
  rw [← project,endpoint,wilson_cover_read_links_project] at he
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp he
  refine ⟨l,hl,?_,eq.symm⟩
  apply Finset.mem_biUnion.mpr
  let k : Edge Cover := (stop x rise,v.2.2.val)
  have h : k ∈ wilsonRefinedChartEdges b S := by
    refine Finset.mem_biUnion.mpr ⟨v,hv,List.mem_toFinset.mpr ?_⟩
    change k ∈ coverReturnReadLinks x ((rise++[posDir v.2.2.val])++reverse rise)
    rw [cover_return_read_links_append,cover_return_read_links_append]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
  refine ⟨k,h,List.mem_toFinset.mpr ?_⟩
  change l ∈ coverReturnReadLinks ((sigma.mat^m).mulVec (stop x rise)) _
  rw [show (sigma.mat^m).mulVec (stop x rise) = endpt by
    unfold endpt refinedWilsonCoreCoverStart rise
    rw [cover_stop_recorded_rise]]
  exact hl

/-- The physical clock of a positive refined core is bounded by the
time counts of its actual letters and its original chart position. -/
theorem refined_wilson_core_raw_time_window
    (sigma : PisotSpec.Subst 4) (m : ℕ) (b : Row a n) (v : PinnedLink N a n)
    (lo hi : ℝ) (hi0 : 0 ≤ hi)
    (timeLower : lo ≤ ((sigma.iter m a).count a:ℝ))
    (timeUpper : ∀ d : Axis, ((sigma.iter m d).count a:ℝ) ≤ hi)
    (l : Edge Cover)
    (hl : l ∈ coverReturnReadLinks (refinedWilsonCoreCoverStart sigma m b v)
      (substitutionReturnPath sigma m v.2.2.val)) :
    (v.1.val:ℝ)*lo ≤ (l.1 a:ℝ) ∧ (l.1 a:ℝ) ≤ (4*(n.val:ℝ)+1+(v.1.val:ℝ))*hi := by
  let x := wilsonChartIntegerRow b v.2.1
  let T := sigma.mat^m
  let s := v.1.val
  have x0 (i : Axis) : 0 ≤ x i := by
    change 0 ≤ (if h : i = a then 0 else ((v.2.1 ⟨i,h⟩-b ⟨i,h⟩).val : ℤ))
    split_ifs <;> omega
  have xb (i : Axis) : x i ≤ (n.val:ℤ) := by
    change (if h : i = a then 0 else ((v.2.1 ⟨i,h⟩-b ⟨i,h⟩).val : ℤ)) ≤ (n.val:ℤ)
    split_ifs with h
    · omega
    · have fit := ZMod.val_lt (v.2.1 ⟨i,h⟩-b ⟨i,h⟩)
      omega
  have m0 (i : Axis) : 0 ≤ T a i := by
    unfold T
    rw [sigma.mat_pow_apply]
    exact Nat.cast_nonneg _
  have mb (i : Axis) : (T a i:ℝ) ≤ hi := by
    unfold T
    rw [sigma.mat_pow_apply,Int.cast_natCast]
    exact timeUpper i
  have base0' : 0 ≤ T.mulVec x a := by
    unfold Matrix.mulVec dotProduct
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (m0 i) (x0 i))
  have base0 : 0 ≤ (T.mulVec x a:ℝ) := by exact_mod_cast base0'
  have baseUpper : (T.mulVec x a:ℝ) ≤ 4*(n.val:ℝ)*hi := by
    unfold Matrix.mulVec dotProduct
    push_cast
    calc
      (∑ i : Axis, (T a i:ℝ)*(x i:ℝ)) ≤ ∑ _ : Axis, hi*(n.val:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul (mb i) (by exact_mod_cast xb i) (by exact_mod_cast x0 i) hi0
      _ = _ := by simp [nsmul_eq_mul,Fintype.card_fin]; ring
  have start : (refinedWilsonCoreCoverStart sigma m b v a:ℝ) =
      (T.mulVec x a:ℝ)+(s:ℝ)*((sigma.iter m a).count a:ℝ) := by
    unfold refinedWilsonCoreCoverStart
    change (T.mulVec (x+(s:ℤ) • (step a : Cover)) a:ℝ) = _
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul]
    rw [show (step a : Cover) = Pi.single a 1 by funext j; simp [step_apply,Pi.single_apply],
      Matrix.mulVec_single_one,Matrix.col_apply]
    unfold T
    rw [sigma.mat_pow_apply]
    push_cast
    rfl
  have interval := cover_positive_occurrence_coord_interval (refinedWilsonCoreCoverStart sigma m b v)
    (sigma.iter m v.2.2.val) l hl a
  have low : (refinedWilsonCoreCoverStart sigma m b v a:ℝ) ≤ (l.1 a:ℝ) :=
    by exact_mod_cast interval.1
  have high : (l.1 a:ℝ) ≤ (refinedWilsonCoreCoverStart sigma m b v a:ℝ)+
      ((sigma.iter m v.2.2.val).count a:ℝ) := by exact_mod_cast interval.2
  have s0 : 0 ≤ (s:ℝ) := Nat.cast_nonneg _
  rw [start] at low high
  have sLo := mul_le_mul_of_nonneg_left timeLower s0
  have sHi := mul_le_mul_of_nonneg_left (timeUpper a) s0
  exact ⟨by linarith only [sLo,base0,low],by nlinarith only [baseUpper,sHi,high,timeUpper v.2.2.val]⟩

/-- The physical time gap at the clock scale `lambda^m` is at least
the linear coarse-time displacement minus the source stencil width.
The number of fine layers can therefore grow with the refinement. -/
theorem pisot_refined_wilson_core_time_gap_at_scale
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (b : Row a n) (S D : Finset (Tile a n)) :
    ∃ speed offset : ℝ, 0 < speed ∧ 0 ≤ offset ∧ ∀ u : Fin (N+1),
      let V : Finset (PinnedLink N a n) := S.image (fun e => (0,e)) ∪ D.image (fun e => (u,e))
      ∃ K, ∀ m ≥ K, ∀ M : ℕ, (M:ℝ) < ((u.val:ℝ)*speed-offset)*lambda^m →
        ∃ (t : Cover) (limit : ℕ),
      let C := pisotRefinedCoverEdges sigma m (wilsonRefinedChartEdges b V)
      ∀ (nf : Side) (Nf : ℕ), limit < nf.val → limit ≤ Nf →
      (∀ d ∈ C, M < (exchangeTorusSite nf (t+d.1) a).val ∧
        (exchangeTorusSite nf (t+d.1) a).val < Nf) ∧
      (∀ x ∈ C, ∀ y ∈ C, ((exchangeTorusSite nf (t+y.1) a).val:ℤ)-
          ((exchangeTorusSite nf (t+x.1) a).val:ℤ) = y.1 a-x.1 a) ∧
      (∀ e ∈ S, let c := refinedWilsonCoreRoute (N := N) sigma m t b nf (0,e)
        ∀ l ∈ returnReadLinks c.1 c.2, M < (l.1 a).val ∧ (l.1 a).val < Nf) ∧
      (∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
        ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf) ∧
      (∀ e ∈ S, ∀ f ∈ D, ∀ k ∈ returnReadLinks (refinedWilsonCoreRoute (N := N) sigma m t b nf (0,e)).1
          (refinedWilsonCoreRoute (N := N) sigma m t b nf (0,e)).2,
        ∀ l ∈ returnReadLinks (refinedWilsonCoreRoute sigma m t b nf (u,f)).1
          (refinedWilsonCoreRoute sigma m t b nf (u,f)).2, (k.1 a).val+M < (l.1 a).val) := by
  classical
  have lam : 1 < lambda := pisot.2.1
  have lam0 : 0 < lambda := zero_lt_one.trans lam
  obtain ⟨ε,ε0,K₁,lower⟩ := pisot_refined_direction_count_lower sigma pisot irreducible lengths a
  obtain ⟨d,_,minimal⟩ := Finset.exists_min_image (Finset.univ : Finset Axis) ell Finset.univ_nonempty
  have min0 : 0 < ell d := lengths.1 d
  let roof := ∑ d : Axis,ell d
  have roofBound (i : Axis) : ell i ≤ roof :=
    Finset.single_le_sum (fun j _ => (lengths.1 j).le) (Finset.mem_univ i)
  let B := roof/ell d
  have B0 : 0 ≤ B := div_nonneg (le_trans min0.le (roofBound d)) min0.le
  have upper (m : ℕ) (i : Axis) : ((sigma.iter m i).count a:ℝ) ≤ B*lambda^m := by
    let w := sigma.iter m i
    have h : ((w.count a):ℝ) ≤ (w.length:ℝ) := by exact_mod_cast List.count_le_length
    have priced : (w.length:ℝ)*ell d ≤ PisotSpec.Subst.len ell w := by
      unfold PisotSpec.Subst.len
      have hb := List.sum_le_sum (l := w) (f := fun _ => ell d) (g := ell)
        (fun i _ => minimal i (Finset.mem_univ _))
      simpa [nsmul_eq_mul] using hb
    have exactLen : PisotSpec.Subst.len ell w = lambda^m*ell i := sigma.len_iter lengths m i
    refine h.trans ?_
    apply (mul_le_mul_iff_of_pos_right min0).mp
    have eq : B*lambda^m*ell d = lambda^m*roof := by
      unfold B
      rw [mul_right_comm,div_mul_cancel₀ _ min0.ne',mul_comm]
    rw [eq]
    exact priced.trans (by rw [exactLen]; exact mul_le_mul_of_nonneg_left (roofBound i) (pow_nonneg lam0.le _))
  let L := (4*(n.val:ℝ)+1)*B
  refine ⟨ε,L,ε0,by dsimp [L]; positivity,fun u => ?_⟩
  intro V
  obtain ⟨K₂,chart⟩ := pisot_refined_wilson_chart_thermal sigma pisot irreducible lengths b V 1 (by norm_num)
  refine ⟨max K₁ K₂,fun m hm M width => ?_⟩
  have hm₁ := (le_max_left K₁ K₂).trans hm
  have hm₂ := (le_max_right K₁ K₂).trans hm
  obtain ⟨_,t,J,placed⟩ := chart m hm₂
  let C := pisotRefinedCoverEdges sigma m (wilsonRefinedChartEdges b V)
  let t' := t+(M:ℤ) • (step a : Cover)
  refine ⟨t',J+M,?_⟩
  intro _ nf Nf hn hN
  obtain ⟨_,timeDiff,recorded,_,_⟩ := placed nf J (by omega) le_rfl
  have clock (d : Edge Cover) (hd : d ∈ C) :
      (exchangeTorusSite nf (t'+d.1) a).val = (exchangeTorusSite nf (t+d.1) a).val+M := by
    let z := exchangeTorusSite nf (t+d.1) a
    have eq : exchangeTorusSite nf (t'+d.1) a = z+(M:Per nf) := by
      simp [exchangeTorusSite,t',z,Pi.add_apply,zsmul_eq_mul,step_apply]
      ring
    rw [eq,← ZMod.natCast_zmod_val z,← Nat.cast_add,ZMod.val_natCast_of_lt]
    have h : z.val < J := (recorded d hd).2
    omega
  have finiteTime (d : Edge Cover) (hd : d ∈ C) :
      M < (exchangeTorusSite nf (t'+d.1) a).val ∧ (exchangeTorusSite nf (t'+d.1) a).val < Nf := by
    rw [clock d hd]
    have h := recorded d hd
    omega
  have src (e : Tile a n) (he : e ∈ S) : (0,e) ∈ V := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  have finish (e : Tile a n) (he : e ∈ D) : (u,e) ∈ V := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  have difference (x : Edge Cover) (hx : x ∈ C) (y : Edge Cover) (hy : y ∈ C) :
      ((exchangeTorusSite nf (t'+y.1) a).val:ℤ)-((exchangeTorusSite nf (t'+x.1) a).val:ℤ) = y.1 a-x.1 a := by
    have xv : x.1 ∈ coverChartVertices C :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    have yv : y.1 ∈ coverChartVertices C :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
    have eq := timeDiff x.1 xv y.1 yv
    rw [clock y hy,clock x hx]
    omega
  refine ⟨finiteTime,difference,?_,?_,?_⟩
  · intro e he core l hl
    obtain ⟨d,_,hd,rfl⟩ := refined_wilson_core_read_cover sigma m t' b nf V (0,e) (src e he) l hl
    exact finiteTime d hd
  · intro e he core l hl
    obtain ⟨d,_,hd,rfl⟩ := refined_wilson_core_read_cover sigma m t' b nf V (u,e) (finish e he) l hl
    exact (finiteTime d hd).2
  · intro e he f hf k hk l hl
    obtain ⟨x,hx,hC,rfl⟩ := refined_wilson_core_read_cover sigma m t' b nf V (0,e) (src e he) k hk
    obtain ⟨y,hy,hD,rfl⟩ := refined_wilson_core_read_cover sigma m t' b nf V (u,f) (finish f hf) l hl
    have srcBound := (refined_wilson_core_raw_time_window sigma m b (0,e) (ε*lambda^m) (B*lambda^m)
      (mul_nonneg B0 (pow_nonneg lam0.le _)) (lower m hm₁ a).le (upper m) x hx).2
    have endBound := (refined_wilson_core_raw_time_window sigma m b (u,f) (ε*lambda^m) (B*lambda^m)
      (mul_nonneg B0 (pow_nonneg lam0.le _)) (lower m hm₁ a).le (upper m) y hy).1
    have srcL : (x.1 a:ℝ) ≤ L*lambda^m := by
      simp only [Fin.val_zero,Nat.cast_zero,add_zero] at srcBound
      unfold L
      nlinarith only [srcBound]
    have diff : (M:ℝ) < (y.1 a:ℝ)-(x.1 a:ℝ) := by
      change (u.val:ℝ)*(ε*lambda^m) ≤ (y.1 a:ℝ) at endBound
      nlinarith only [width,srcL,endBound]
    have diffInt : (M:ℤ) < y.1 a-x.1 a := by exact_mod_cast diff
    have h := difference x hC y hD
    change (exchangeTorusSite nf (t'+x.1) a).val+M < (exchangeTorusSite nf (t'+y.1) a).val
    omega

/-- Late coarse slices have spatial cores strictly after the source
cores, with any fixed number of fine interaction layers between them.
The same physical chart records both, including the chronological
frames used to read their endpoint observables. -/
theorem pisot_refined_wilson_core_time_gap
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (b : Row a n) (S D : Finset (Tile a n)) (M : ℕ) :
    ∃ q : ℕ, ∀ u : Fin (N+1), q ≤ u.val →
      let V : Finset (PinnedLink N a n) := S.image (fun e => (0,e)) ∪ D.image (fun e => (u,e))
      ∃ K, ∀ m ≥ K, ∃ (t : Cover) (limit : ℕ),
      let C := pisotRefinedCoverEdges sigma m (wilsonRefinedChartEdges b V)
      ∀ (nf : Side) (Nf : ℕ), limit < nf.val → limit ≤ Nf →
      (∀ d ∈ C, M < (exchangeTorusSite nf (t+d.1) a).val ∧
        (exchangeTorusSite nf (t+d.1) a).val < Nf) ∧
      (∀ x ∈ C, ∀ y ∈ C, ((exchangeTorusSite nf (t+y.1) a).val:ℤ)-
          ((exchangeTorusSite nf (t+x.1) a).val:ℤ) = y.1 a-x.1 a) ∧
      (∀ e ∈ S, let c := refinedWilsonCoreRoute (N := N) sigma m t b nf (0,e)
        ∀ l ∈ returnReadLinks c.1 c.2, M < (l.1 a).val ∧ (l.1 a).val < Nf) ∧
      (∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
        ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf) ∧
      (∀ e ∈ S, ∀ f ∈ D, ∀ k ∈ returnReadLinks (refinedWilsonCoreRoute (N := N) sigma m t b nf (0,e)).1
          (refinedWilsonCoreRoute (N := N) sigma m t b nf (0,e)).2,
        ∀ l ∈ returnReadLinks (refinedWilsonCoreRoute sigma m t b nf (u,f)).1
          (refinedWilsonCoreRoute sigma m t b nf (u,f)).2, (k.1 a).val+M < (l.1 a).val) := by
  obtain ⟨speed,offset,speed0,_,gap⟩ :=
    pisot_refined_wilson_core_time_gap_at_scale (N := N) sigma pisot irreducible lengths b S D
  obtain ⟨q,hq⟩ := exists_nat_gt ((offset+1)/speed)
  have qWide := (div_lt_iff₀ speed0).mp hq
  obtain ⟨K₃,large⟩ := pow_unbounded_of_one_lt (M:ℝ) pisot.2.1
  refine ⟨q,fun u hu => ?_⟩
  obtain ⟨K,placed⟩ := gap u
  refine ⟨max K K₃,fun m hm => placed m ((le_max_left K K₃).trans hm) M ?_⟩
  have late : 1 < (u.val:ℝ)*speed-offset := by
    have wide : offset+1 < (u.val:ℝ)*speed :=
      qWide.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) speed0.le)
    linarith only [wide]
  calc
    (M:ℝ) < lambda^K₃ := large
    _ ≤ lambda^m := pow_le_pow_right₀ pisot.2.1.le ((le_max_right K K₃).trans hm)
    _ ≤ ((u.val:ℝ)*speed-offset)*lambda^m := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right late.le
        (pow_nonneg (zero_lt_one.trans pisot.2.1).le m)

/-- A spatial occurrence on the terminal core pays against every
surviving source shell. Its native staple window is available on the
same original history, while changing its link leaves all earlier
source-shell odds fixed. -/
theorem pisot_refined_wilson_covariance_of_native_odds_defect
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (b : Row a n) (hn : 2 ≤ n.val) (direction : Flat a)
    (S D : Finset (Tile a n)) (nonempty : D.Nonempty)
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) (M : ℕ) :
    ∃ q : ℕ, ∀ u : Fin (N+1), q ≤ u.val → ∃ K, ∀ m ≥ K,
      ∃ (t : Cover) (limit : ℕ), ∀ (nf : Side) (Nf : ℕ), limit < nf.val → limit ≤ Nf →
        ∃ (j : Fin Nf) (room : j.val+1 < Nf) (e : Tile a nf),
          let R := pinnedContourLayers (refinedWilsonSliceCoreSupport (N := N) sigma m t b nf Nf 0 S)
          ∀ (U : ∀ k, ShellInteriorField (R k) → Thread SUtwo a nf), (∀ k, Measurable (U k)) →
            ∀ {β : ℝ}, 1 ≤ β →
            let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
            let A k w := |contourOdds (selectedShellLogAction β (R k) (U k) w)|
            let B w := |contourOdds (centeredPivotAction β j room e w)|
            let W k w := ∏ i ∈ Finset.range k,A i w
            let δ := Real.exp (-(2*max (2*Radial.K) 2))
            let mismatch k := ∫ w,W k w*(A k w-B w) ∂μ
            let bills := insert 0 ((Finset.range M).image mismatch)
            |refinedWilsonCovariance β sigma m t b nf Nf 0 u f g| ≤
              (Df*Dg)/2*(Real.exp (-(δ*(M:ℝ)))+480*wilsonVacuumLocalThermalConstant a/β+
                bills.max' (Finset.insert_nonempty _ _)/δ) := by
  classical
  obtain ⟨q,gap⟩ := pisot_refined_wilson_core_time_gap (N := N) sigma pisot irreducible lengths b S D M
  obtain ⟨ε,ε0,K₁,growth⟩ := pisot_refined_direction_count_lower sigma pisot irreducible lengths direction.val
  obtain ⟨edge,he⟩ := nonempty
  refine ⟨q,fun u hu => ?_⟩
  obtain ⟨K₂,separate⟩ := gap u hu
  refine ⟨max K₁ K₂,fun m hm => ?_⟩
  obtain ⟨t,B,placed⟩ := separate m ((le_max_right K₁ K₂).trans hm)
  refine ⟨t,max B 2,fun nf Nf hn' hN => ?_⟩
  obtain ⟨recorded,_,recordSrc,recordEnd,gapTime⟩ :=
    placed nf Nf ((le_max_left B 2).trans_lt hn') ((le_max_left B 2).trans hN)
  let core := refinedWilsonCoreRoute sigma m t b nf (u,edge)
  have count : 0 < ((sigma.iter m edge.2.val).count direction.val:ℝ) :=
    (mul_pos ε0 (pow_pos (zero_lt_one.trans pisot.2.1) m)).trans
      (growth m ((le_max_left K₁ K₂).trans hm) edge.2.val)
  have countNat : 0 < (sigma.iter m edge.2.val).count direction.val := by exact_mod_cast count
  obtain ⟨p,hp,directionEq⟩ := positive_wilson_route_reads_direction core.1
    (sigma.iter m edge.2.val) direction.val (List.count_pos_iff.mp countNat)
  have hp' : p ∈ returnReadLinks core.1 core.2 := hp
  have space : p.2 ≠ a := directionEq.symm ▸ direction.property
  have time := recordEnd edge he p hp'
  let v := wilsonFineHistoryAddress (N := Nf) p space (Nat.lt_succ_of_lt time)
  have late : v ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf u D :=
    refined_wilson_core_support_mem sigma m t b nf Nf u D edge he p hp' space (Nat.lt_succ_of_lt time)
  let j : Fin Nf := ⟨(p.1 a).val-1,by omega⟩
  have positiveTime : 0 < (p.1 a).val := by
    obtain ⟨x,_,hx,eq⟩ := refined_wilson_core_read_cover sigma m t b nf
      (S.image (fun e => (0,e)) ∪ D.image (fun e => (u,e))) (u,edge)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨edge,he,rfl⟩)) p hp'
    rw [eq]
    exact (Nat.zero_le M).trans_lt (recorded x hx).1
  have room : j.val+1 < Nf := by dsimp [j]; omega
  have addr : (j.succ,v.2) = v := by
    apply Prod.ext
    · apply Fin.ext
      change (p.1 a).val-1+1 = (p.1 a).val
      omega
    · rfl
  refine ⟨j,room,v.2,?_⟩
  intro R U Um β hβ
  have hnf : 3 ≤ nf.val := by have := (le_max_right B 2).trans_lt hn'; omega
  let base := refinedWilsonSliceCoreSupport (N := N) sigma m t b nf Nf 0 S
  have srcB (k : PinnedLink Nf a nf) (h : k ∈ base) : M < k.1.val := by
    obtain ⟨e,he,hr⟩ := Finset.mem_biUnion.mp h
    obtain ⟨l,hl,sl,time,rfl⟩ := (Finset.mem_filter.mp hr).2
    exact (recordSrc e he l hl).1
  have past (k : PinnedLink Nf a nf) (hk : k ∈ base)
      (l : PinnedLink Nf a nf) (hl : l ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf u D) :
      k.1.val+M < l.1.val := by
    obtain ⟨e,he,hr⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨f,hf,hr'⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨x,hx,sx,tx,rfl⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨y,hy,sy,ty,rfl⟩ := (Finset.mem_filter.mp hr').2
    exact gapTime e he f hf x hx y hy
  obtain ⟨noParent,nested,src,endp⟩ := refined_wilson_core_gap_shells sigma m t b nf Nf 0 u S D M
    (fun e he l hl => Nat.lt_succ_of_lt (recordSrc e he l hl).2)
    (fun e he l hl => Nat.lt_succ_of_lt (recordEnd e he l hl)) srcB past
  have fresh (k : ℕ) (hk : k < M) (i : ℕ) (hi : i < k) :
      (j.succ,v.2) ∉ pinnedContourGrow (R i) := by
    rw [addr]
    intro hv
    obtain ⟨l,hl,le,_⟩ := pinned_contour_layers_time_witness base (i+1) v hv
    have sep := past l hl v late
    omega
  have hcov := refined_wilson_covariance_le_shell_survival (zero_le_one.trans hβ)
    sigma m t b direction nf Nf hn 0 u S D f g fb gb Df0 fosc gosc fLocal gLocal fInv gInv
    srcChart endChart M R U Um noParent nested src endp
  have paid := selected_shell_survival_le_centered_pivot_leakage hnf hβ M
    (fun _ => j) (fun _ => room) (fun _ => v.2) R U Um fresh
  exact hcov.trans (mul_le_mul_of_nonneg_left paid (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))

/-- Evaluate the active connectivity of the actual paired histories
in the frame selected by their fixed parent. -/
def wilsonParentFramedConnection (β : ℝ) (L D : Finset (PinnedLink N a n))
    (U : WilsonSlicePair a n → Thread SUtwo a n) (w : PairedHistory N a n) : ℝ :=
  wilsonPinnedConnectionBetween β L D
    (pinnedStripRepaintPair (U w.1)⁻¹ w.1) (pinnedStripRepaint (U w.1)⁻¹ w.2)

private theorem measurable_parent_repaint
    (U : WilsonSlicePair a n → Thread SUtwo a n) (Um : Measurable U) :
    Measurable (fun w : PairedHistory N a n =>
      (pinnedStripRepaintPair (U w.1)⁻¹ w.1,pinnedStripRepaint (U w.1)⁻¹ w.2)) := by
  have frameM := (Um.comp (measurable_fst : Measurable (Prod.fst : PairedHistory N a n → _))).inv
  have pm : Measurable (fun w : PairedHistory N a n => pinnedStripRepaintPair (U w.1)⁻¹ w.1) :=
    pinned_strip_repaint_pair_continuous.measurable.comp (frameM.prodMk measurable_fst)
  have qm : Measurable (fun w : PairedHistory N a n => pinnedStripRepaint (U w.1)⁻¹ w.2) := by
    apply measurable_pi_lambda
    intro j
    exact pinned_strip_repaint_pair_continuous.measurable.comp
      (frameM.prodMk ((measurable_pi_apply j).comp measurable_snd))
  exact pm.prodMk qm

set_option maxHeartbeats 1000000 in
private theorem parent_framed_connection_bm {β : ℝ} (hβ : 0 ≤ β)
    (L D : Finset (PinnedLink N a n))
    (U : WilsonSlicePair a n → Thread SUtwo a n) (Um : Measurable U) :
    BM (wilsonParentFramedConnection β L D U) := by
  let C : PairedHistory N a n → ℝ := fun z => wilsonPinnedConnectionBetween β L D z.1 z.2
  have cap (z : PairedHistory N a n) : |C z| ≤ (1:ℝ) := by
    obtain ⟨lo,hi⟩ := wilson_pinned_connection_between_bounds hβ L D z.1 z.2
    change |wilsonPinnedConnectionBetween β L D z.1 z.2| ≤ _
    exact (abs_of_nonneg lo).trans_le hi
  have cm : Measurable C := (continuous_wilson_pinned_connection_between hβ L D).measurable
  have cb : BM C := And.intro cm (Exists.intro (1:ℝ) cap)
  have M := measurable_parent_repaint (N := N) U Um
  have composed := Replica.bm_comp cb M
  unfold wilsonParentFramedConnection
  exact composed

set_option maxHeartbeats 1000000 in
/-- Off-connection terms cancel on the original stationary measure.
The chosen parent frame changes the comparison of link values but
leaves all native interaction factors and the original law in use. -/
theorem wilson_stationary_parent_framed_connection_identity {β : ℝ} (hβ : 0 ≤ β)
    (L D : Finset (PinnedLink N a n)) (parent : ∀ e : Tile a n, (0,e) ∈ L)
    (U : WilsonSlicePair a n → Thread SUtwo a n) (Um : Measurable U)
    (F : PairedHistory N a n → ℝ) (Fb : BM F)
    (odd : ∀ (p : WilsonSlicePair a n) R, Disjoint R L → D ⊆ R →
      ∀ q, F (p,exchangeParentFramedHistory (U p) R q) = -F (p,q)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let C := wilsonParentFramedConnection β L D U
    (∫ w,F w ∂μ) = ∫ w,C w*F w ∂μ := by
  intro μ C
  rw [wilson_stationary_pair_path_integral hβ Fb,
    wilson_stationary_pair_path_integral hβ ((parent_framed_connection_bm hβ L D U Um).mul Fb)]
  let ν := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
  have atParent (p : WilsonSlicePair a n) :
      (∫ q,wilsonHistoryDensity (wilsonDirectPairRow β) p q*F (p,q) ∂ν) =
        ∫ q,wilsonHistoryDensity (wilsonDirectPairRow β) p q*(C (p,q)*F (p,q)) ∂ν := by
    let u := U p
    let r := pinnedStripRepaintPair u⁻¹ p
    let G (q : Fin N → WilsonSlicePair a n) := F (p,pinnedStripRepaint u q)
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p (N := N)
    let d' := wilsonHistoryDensity (wilsonDirectPairRow β) r (N := N)
    have pres := pinned_strip_repaint_preserving (N := N) u⁻¹
    have pres' := pinned_strip_repaint_preserving (N := N) u
    have Gb : BM G := Replica.bm_comp Fb (measurable_const.prodMk pres'.measurable)
    have inverse (q : Fin N → WilsonSlicePair a n) :
        pinnedStripRepaint u (pinnedStripRepaint u⁻¹ q) = q := by
      funext j
      simp [pinnedStripRepaint,pinnedStripRepaintPair,repaint_split,mul_inv_cancel,repaint_one]
    have inverse' (q : Fin N → WilsonSlicePair a n) :
        pinnedStripRepaint u⁻¹ (pinnedStripRepaint u q) = q := by
      funext j
      simp [pinnedStripRepaint,pinnedStripRepaintPair,repaint_split,inv_mul_cancel,repaint_one]
    have dis : pinnedDisagreement N r ⊆ L := by
      intro v hv
      have h := (Finset.mem_filter.mp hv).2.1
      rcases v with ⟨s,e⟩
      change s = 0 at h
      subst s
      exact parent e
    have turn : ∀ R, Disjoint R L → D ⊆ R → ∀ q, G (exchangePinnedHistory R q) = -G q := by
      intro R hR hD q
      have h := odd p R hR hD (pinnedStripRepaint u q)
      change F (p,pinnedStripRepaint u (exchangePinnedHistory R (pinnedStripRepaint u⁻¹
        (pinnedStripRepaint u q)))) = -F (p,pinnedStripRepaint u q) at h
      rw [inverse'] at h
      exact h
    have eq := wilson_pinned_connection_between_identity hβ r L D dis G Gb turn
    have db : BM (fun w : PairedHistory N a n => wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2) :=
      history_density_joint_bm _ (direct_pair_row_bm hβ) N
    have fibre : Measurable (fun q : Fin N → WilsonSlicePair a n => ((r,q) : PairedHistory N a n)) :=
      measurable_const.prodMk measurable_id
    have dmRaw := db.1.comp fibre
    unfold Function.comp at dmRaw
    have dm : Measurable d' := dmRaw
    have cRaw : Measurable (fun w : PairedHistory N a n => wilsonPinnedConnectionBetween β L D w.1 w.2) :=
      (continuous_wilson_pinned_connection_between hβ L D).measurable
    have composed := cRaw.comp fibre
    unfold Function.comp at composed
    have cm : Measurable (wilsonPinnedConnectionBetween β L D r) := composed
    have shifted (H : (Fin N → WilsonSlicePair a n) → ℝ) (Hm : Measurable H) :
        (∫ q,H (pinnedStripRepaint u⁻¹ q) ∂ν) = ∫ q,H q ∂ν := by
      have hm : AEStronglyMeasurable H (ν.map (pinnedStripRepaint u⁻¹)) := Hm.aestronglyMeasurable
      rw [← integral_map pres.measurable.aemeasurable hm,pres.map_eq]
    have lhs := shifted (fun q => d' q*G q) (dm.mul Gb.1)
    have rhs := shifted (fun q => d' q*wilsonPinnedConnectionBetween β L D r q*G q)
      ((dm.mul cm).mul Gb.1)
    have dens (q : Fin N → WilsonSlicePair a n) : d' (pinnedStripRepaint u⁻¹ q) = d q :=
      pinned_strip_repaint_density hβ u⁻¹ p q
    have read (q : Fin N → WilsonSlicePair a n) : G (pinnedStripRepaint u⁻¹ q) = F (p,q) := by
      unfold G
      rw [inverse]
    change (∫ q,d q*F (p,q) ∂ν) = ∫ q,d q*(C (p,q)*F (p,q)) ∂ν
    calc
      (∫ q,d q*F (p,q) ∂ν) =
          ∫ q,d' (pinnedStripRepaint u⁻¹ q)*G (pinnedStripRepaint u⁻¹ q) ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun q => by
          dsimp only
          rw [dens q,read q]
      _ = ∫ q,d' q*G q ∂ν := lhs
      _ = ∫ q,d' q*wilsonPinnedConnectionBetween β L D r q*G q ∂ν := eq
      _ = ∫ q,d' (pinnedStripRepaint u⁻¹ q)*
          wilsonPinnedConnectionBetween β L D r (pinnedStripRepaint u⁻¹ q)*
          G (pinnedStripRepaint u⁻¹ q) ∂ν := rhs.symm
      _ = ∫ q,d q*(C (p,q)*F (p,q)) ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun q => by
          dsimp only
          rw [dens q,read q,mul_assoc]
          rfl

  exact integral_congr_ae (Eventually.of_forall atParent)

/-- A supported physical read has the orientation of its
unmatched core. Its temporal legs contribute endpoint gauges. -/
theorem refined_core_slice_read_under_parent_frame (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a) {nf : Side} {Nf : ℕ}
    (hn : 2 ≤ n.val) (p : WilsonSlicePair a nf) (q : Fin Nf → WilsonSlicePair a nf)
    (E : Finset (PinnedLink Nf a nf)) (parent : ∀ e : Tile a nf, (0,e) ∉ E)
    (frame : Thread SUtwo a nf) (s : Fin (N+1)) (S : Finset (Tile a n)) (held : Bool)
    (chart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (cores : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      WilsonFineRouteColor (Finset.univ \ E) c.1 c.2 held)
    (f : Leaf SUtwo a n → ℝ) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gaugeInv : ∀ c X, f (repaint a X c) = f X) :
    let π := refinedWilsonHistory (N := N) sigma m t b
    let old := recordedHistorySlice (π (p,q)) s
    let new := recordedHistorySlice (π (p,exchangeParentFramedHistory frame E q)) s
    (f new.1,f new.2) = if held then (f old.1,f old.2) else (f old.2,f old.1) :=
  refined_core_slice_read_of_core_exchange sigma m t b direction (p,q)
    (p,exchangeParentFramedHistory frame E q) frame hn s S held chart
    (fun e he => fine_route_parent_framed_exchange_read frame E parent p q
      (refinedWilsonCoreRoute sigma m t b nf (s,e)).1 (refinedWilsonCoreRoute sigma m t b nf (s,e)).2
      held (cores e he)) f localRead gaugeInv

/-- For the actual recut read, disconnected activity cancels even
when the shared temporal legs cross the exchange mask. -/
theorem refined_wilson_pair_readout_odd_under_parent_frame (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a) {nf : Side} {Nf : ℕ}
    (hn : 2 ≤ n.val) (p : WilsonSlicePair a nf) (q : Fin Nf → WilsonSlicePair a nf)
    (E : Finset (PinnedLink Nf a nf)) (parent : ∀ e : Tile a nf, (0,e) ∉ E)
    (frame : Thread SUtwo a nf)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (srcCores : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      WilsonFineRouteColor (Finset.univ \ E) c.1 c.2 true)
    (endCores : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      WilsonFineRouteColor (Finset.univ \ E) c.1 c.2 false)
    (f g : Leaf SUtwo a n → ℝ)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) :
    refinedWilsonPairReadout sigma m t b s u f g (p,exchangeParentFramedHistory frame E q) =
      -refinedWilsonPairReadout sigma m t b s u f g (p,q) := by
  let z : PairedHistory Nf a nf := (p,q)
  let z' : PairedHistory Nf a nf := (p,exchangeParentFramedHistory frame E q)
  have first := refined_core_slice_read_under_parent_frame sigma m t b direction hn p q E parent
    frame s S true srcChart srcCores f fLocal fInv
  have second := refined_core_slice_read_under_parent_frame sigma m t b direction hn p q E parent
    frame u D false endChart endCores g gLocal gInv
  simp only [if_true] at first
  simp only [Bool.false_eq_true,if_false] at second
  have f₁ := congrArg (fun p : ℝ × ℝ => p.1) first
  have f₂ := congrArg (fun p : ℝ × ℝ => p.2) first
  have g₁ := congrArg (fun p : ℝ × ℝ => p.1) second
  have g₂ := congrArg (fun p : ℝ × ℝ => p.2) second
  dsimp only at f₁ f₂ g₁ g₂
  change refinedWilsonPairReadout sigma m t b s u f g z' =
    -refinedWilsonPairReadout sigma m t b s u f g z
  dsimp only [refinedWilsonPairReadout]
  rw [f₁,f₂,g₁,g₂]
  ring

/-- The actual recut covariance uses only the connected part of the
native activity expansion between the source and terminal cores. -/
theorem refined_wilson_covariance_le_connected_activity {β Df Dg : ℝ} (hβ : 0 ≤ β)
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a)
    (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (s u : Fin (N+1))
    (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (frame : WilsonSlicePair a nf → Thread SUtwo a nf) (frameM : Measurable frame)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g) (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) :
    let L := pinnedSliceContour (0 : Fin (Nf+1)) Finset.univ ∪
      refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let E := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(∫ w,wilsonParentFramedConnection β L E frame w
        ∂wilsonStationaryPairPathLaw β Nf) := by
  classical
  intro L E
  let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ Nf
  let C := wilsonParentFramedConnection β L E frame
  let F := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g
  have cb : BM C := parent_framed_connection_bm hβ L E frame frameM
  have Fbm : BM F := refined_wilson_pair_readout_bm sigma m t b s u f g fb gb
  have common : ∀ e : Tile a nf, (0,e) ∈ L := fun e => Finset.mem_union_left _
    ((mem_pinned_slice_contour _ _ _ _).mpr ⟨rfl,Finset.mem_univ e⟩)
  have odd (p : WilsonSlicePair a nf) (R : Finset (PinnedLink Nf a nf))
      (left : Disjoint R L) (right : E ⊆ R) (q : Fin Nf → WilsonSlicePair a nf) :
      F (p,exchangeParentFramedHistory (frame p) R q) = -F (p,q) := by
    have parent : ∀ e : Tile a nf, (0,e) ∉ R := fun e h => Finset.disjoint_left.mp left h (common e)
    apply refined_wilson_pair_readout_odd_under_parent_frame sigma m t b direction hn p q R parent
      (frame p) s u S D srcChart endChart _ _ f g fLocal gLocal fInv gInv
    · intro e he core l hl space
      let time := recordSrc e he l hl
      let v := wilsonFineHistoryAddress l space time
      have source : v ∈ L := Finset.mem_union_right _
        (refined_wilson_core_support_mem sigma m t b nf Nf s S e he l hl space time)
      have kept : v ∈ Finset.univ \ R :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => Finset.disjoint_left.mp left h source⟩
      exact ⟨time,⟨fun _ => rfl,fun _ => kept⟩⟩
    · intro e he core l hl space
      let time := recordEnd e he l hl
      let v := wilsonFineHistoryAddress l space time
      have gone : v ∈ R := right
        (refined_wilson_core_support_mem sigma m t b nf Nf u D e he l hl space time)
      exact ⟨time,⟨fun h => ((Finset.mem_sdiff.mp h).2 gone).elim,fun h => Bool.noConfusion h⟩⟩
  have eq := wilson_stationary_parent_framed_connection_identity hβ L E common frame frameM F Fbm odd
  have cov := refined_wilson_pair_readout_covariance hβ sigma m t b nf Nf s u f g fb gb
  change (∫ w,F w ∂μ) = _ at cov
  change (∫ w,F w ∂μ) = ∫ w,C w*F w ∂μ at eq
  have estimate : |∫ w,C w*F w ∂μ| ≤ (Df*Dg)*(∫ w,C w ∂μ) := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono ((cb.mul Fbm).int.abs)
      (cb.int.const_mul (Df*Dg)) (fun w => ?_))
    have h0 : 0 ≤ C w := (wilson_pinned_connection_between_bounds hβ L E _ _).1
    have cap : |F w| ≤ Df*Dg := by
      dsimp only [F,refinedWilsonPairReadout]
      rw [abs_mul]
      exact mul_le_mul (fosc _ _) (gosc _ _) (abs_nonneg _) Df0
    rw [abs_mul,abs_of_nonneg h0,mul_comm (Df*Dg)]
    exact mul_le_mul_of_nonneg_left cap h0
  rw [← eq,cov,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at estimate
  linarith only [estimate]


private theorem pinned_contour_complement_cut
    (R : Finset (PinnedLink N a n)) :
    pinnedCutInteractions (Finset.univ \ R) = pinnedCutInteractions R := by
  classical
  ext k
  have complement (v : PinnedLink N a n) :
      v ∈ (Finset.univ \ R) ↔ v ∉ R := by simp
  unfold pinnedCutInteractions
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,complement,not_not]
  exact and_comm

theorem pinned_contour_layers_disjoint_cuts
    (B : Finset (PinnedLink N a n)) {i j : ℕ} (ne : i ≠ j) :
    Disjoint (pinnedCutInteractions (pinnedContourLayers B i))
      (pinnedCutInteractions (pinnedContourLayers B j)) := by
  classical
  have ordered (i j : ℕ) (h : i < j) :=
    show Disjoint (pinnedCutInteractions (pinnedContourLayers B i))
        (pinnedCutInteractions (pinnedContourLayers B j)) from by
      refine Finset.disjoint_left.mpr ?_
      intro k hk hj
      obtain ⟨x,hx,inside⟩ := (Finset.mem_filter.mp hk).2.1
      obtain ⟨y,hy,outside⟩ := (Finset.mem_filter.mp hj).2.2
      apply outside
      apply pinned_contour_layers_mono B h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hy,x,hx,inside⟩)
  rcases lt_or_gt_of_ne ne with h|h
  · exact ordered i j h
  · exact (ordered j i h).symm

/-- Common native plaquette weight at the boundaries of the growing
terminal core, read in a frame selected at the fixed parent. -/
def wilsonParentFramedContourScore (β : ℝ) (M : ℕ)
    (base : Finset (PinnedLink N a n)) (U : WilsonSlicePair a n → Thread SUtwo a n)
    (w : PairedHistory N a n) : ℝ :=
  wilsonPinnedContourScore β (pinnedStripRepaintPair (U w.1)⁻¹ w.1) (Finset.range M)
    (pinnedContourLayers base) (pinnedStripRepaint (U w.1)⁻¹ w.2)

set_option maxHeartbeats 1000000 in
private theorem exp_parent_framed_contour_score_bm {β : ℝ} (hβ : 0 ≤ β)
    (M : ℕ) (base : Finset (PinnedLink N a n))
    (U : WilsonSlicePair a n → Thread SUtwo a n) (Um : Measurable U) :
    BM (fun w => Real.exp (-wilsonParentFramedContourScore β M base U w)) := by
  have score : Continuous (fun w : PairedHistory N a n =>
      wilsonPinnedContourScore β w.1 (Finset.range M) (pinnedContourLayers base) w.2) :=
    continuous_wilson_pinned_contour_score hβ _ _
  have scoreM : Measurable (wilsonParentFramedContourScore β M base U) := by
    have comp := score.measurable.comp (measurable_parent_repaint (N := N) U Um)
    unfold wilsonParentFramedContourScore
    unfold Function.comp at comp
    exact comp
  refine ⟨scoreM.neg.exp,1,?_⟩
  intro w
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (wilson_pinned_contour_score_nonneg hβ _ _ _ _))

set_option maxHeartbeats 1200000 in
/-- Grow successive native collars from the terminal core. Each
connecting history contribution crosses all their disjoint boundaries.
The fine torus can grow with the same placed chart and no remote
spatial or terminal-vacuum interaction enters the score. -/
theorem pisot_refined_wilson_covariance_le_terminal_contour_activity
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
    (gInv : ∀ c X, g (repaint a X c) = g X) (M : ℕ) :
    ∃ q : ℕ, ∀ u : Fin (N+1), q ≤ u.val → ∃ K, ∀ m ≥ K,
      ∃ (t : Cover) (limit : ℕ), ∀ (nf : Side) (Nf : ℕ), limit < nf.val → limit ≤ Nf →
        let E := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
        (∀ k < M, (Sum.inl () : PinnedInteraction Nf a nf) ∉
          pinnedCutInteractions (pinnedContourLayers E k)) ∧
        ∀ (U : WilsonSlicePair a nf → Thread SUtwo a nf), Measurable U →
          ∀ {β : ℝ}, 0 ≤ β →
          |refinedWilsonCovariance β sigma m t b nf Nf 0 u f g| ≤
            (Df*Dg)/2*(∫ w,Real.exp (-wilsonParentFramedContourScore β M E U w)
              ∂wilsonStationaryPairPathLaw β Nf) := by
  classical
  obtain ⟨q,gap⟩ := pisot_refined_wilson_core_time_gap (N := N) sigma pisot irreducible lengths b S D M
  refine ⟨q,fun u hu => ?_⟩
  obtain ⟨K,separate⟩ := gap u hu
  refine ⟨K,fun m hm => ?_⟩
  obtain ⟨t,B,placed⟩ := separate m hm
  refine ⟨t,B+M,fun nf Nf hn' hN => ?_⟩
  intro E
  obtain ⟨recorded,_,recordSrc,recordEnd,gapTime⟩ := placed nf B (by omega) le_rfl
  let L := pinnedSliceContour (0 : Fin (Nf+1)) (Finset.univ : Finset (Tile a nf)) ∪
    refinedWilsonSliceCoreSupport (N := N) sigma m t b nf Nf 0 S
  have window (v : PinnedLink Nf a nf) (hv : v ∈ E) : M < v.1.val ∧ v.1.val < B := by
    obtain ⟨e,he,hcore⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨l,hl,sl,time,rfl⟩ := (Finset.mem_filter.mp hcore).2
    obtain ⟨x,_,hx,eq⟩ := refined_wilson_core_read_cover sigma m t b nf
      (S.image (fun e => (0,e)) ∪ D.image (fun e => (u,e))) (u,e)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)) l hl
    change M < (l.1 a).val ∧ (l.1 a).val < B
    rw [eq]
    exact recorded x hx
  have separation (l : PinnedLink Nf a nf) (hl : l ∈ L)
      (r : PinnedLink Nf a nf) (hr : r ∈ E) : l.1.val+M < r.1.val := by
    rcases Finset.mem_union.mp hl with h|h
    · have h₀ := ((mem_pinned_slice_contour _ _ _ _).mp h).1
      simpa only [h₀,Fin.val_zero,zero_add] using (window r hr).1
    · obtain ⟨e,he,hle⟩ := Finset.mem_biUnion.mp h
      obtain ⟨f,hf,hrf⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨x,hx,sx,tx,rfl⟩ := (Finset.mem_filter.mp hle).2
      obtain ⟨y,hy,sy,ty,rfl⟩ := (Finset.mem_filter.mp hrf).2
      exact gapTime e he f hf x hx y hy
  have noVac (k : ℕ) (hk : k < M) :
      (Sum.inl () : PinnedInteraction Nf a nf) ∉ pinnedCutInteractions (pinnedContourLayers E k) := by
    apply pinned_vacuum_off_contour _ (Or.inr (fun e he => ?_))
    obtain ⟨v,hv,h, _⟩ := pinned_contour_layers_time_witness E k (Fin.last Nf,e) he
    simp only [Fin.val_last] at h
    have bound := (window v hv).2
    omega
  refine ⟨noVac,fun U Um β hβ => ?_⟩
  let R (k : ℕ) := Finset.univ \ pinnedContourLayers E k
  have left (k : ℕ) (hk : k ∈ Finset.range M) : L ⊆ R k := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun inside => ?_⟩
    obtain ⟨x,hx,_,h⟩ := pinned_contour_layers_time_witness E k v inside
    have diff := separation v hv x hx
    have hk' := Finset.mem_range.mp hk
    omega
  have right (k : ℕ) (_ : k ∈ Finset.range M) : Disjoint E (R k) := by
    exact Finset.disjoint_left.mpr fun h he hk =>
      (Finset.mem_sdiff.mp hk).2 (pinned_contour_layers_mono E (Nat.zero_le k) he)
  have cutEq (k : ℕ) : pinnedCutInteractions (R k) =
      pinnedCutInteractions (pinnedContourLayers E k) := pinned_contour_complement_cut _
  have apart (j : ℕ) (_ : j ∈ Finset.range M) (k : ℕ) (_ : k ∈ Finset.range M) (ne : j ≠ k) :
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k)) := by
    rw [cutEq,cutEq]
    exact pinned_contour_layers_disjoint_cuts E ne
  have cov := refined_wilson_covariance_le_connected_activity hβ sigma m t b direction nf Nf hn
    (0 : Fin (N+1)) u S D srcChart endChart
    (fun e he l hl => ((recordSrc e he l hl).2.trans_le (by omega : B ≤ Nf)).trans (Nat.lt_succ_self _))
    (fun e he l hl => ((recordEnd e he l hl).trans_le (by omega : B ≤ Nf)).trans (Nat.lt_succ_self _))
    U Um f g fb gb Df0 fosc gosc fLocal gLocal fInv gInv
  let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ Nf
  have point (w : PairedHistory Nf a nf) :
      wilsonParentFramedConnection β L E U w ≤ Real.exp (-wilsonParentFramedContourScore β M E U w) := by
    have h := wilson_pinned_connection_between_exp_contour_score hβ
      (pinnedStripRepaintPair (U w.1)⁻¹ w.1) (pinnedStripRepaint (U w.1)⁻¹ w.2)
      L E (Finset.range M) R left right apart
    simpa only [wilsonParentFramedConnection,wilsonParentFramedContourScore,wilsonPinnedContourScore,cutEq] using h
  have weighted := integral_mono (μ := μ) (parent_framed_connection_bm hβ L E U Um).int
    (exp_parent_framed_contour_score_bm hβ M E U Um).int point
  exact cov.trans (mul_le_mul_of_nonneg_left weighted (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators Quaternion

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- A physical slice read is unchanged when its recorded spatial
cores agree. Arbitrary changes to the fine temporal prefixes are
absorbed by the two endpoint frames of the coarse gauge field. -/
theorem refined_core_slice_read_eq_of_agree (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a) {nf : Side} {Nf : ℕ}
    (z w : PairedHistory Nf a nf) (hn : 2 ≤ n.val) (s : Fin (N+1)) (S : Finset (Tile a n))
    (nowrap : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (record : ∀ e ∈ S, let core := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks core.1 core.2, (l.1 a).val < Nf+1)
    (agree : ∀ l ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf s S,
      pinnedHistoryLink z.1 z.2 l = pinnedHistoryLink w.1 w.2 l)
    (f : Leaf SUtwo a n → ℝ)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (frameInv : ∀ u X, f (repaint a X u) = f X) :
    let x := recordedHistorySlice (refinedWilsonHistory (N := N) sigma m t b z) s
    let y := recordedHistorySlice (refinedWilsonHistory (N := N) sigma m t b w) s
    (f y.1,f y.2) = (f x.1,f x.2) := by
  intro x y
  exact refined_core_slice_read_of_core_exchange sigma m t b direction z w 1 hn s S true
    nowrap (fun e he => by
      dsimp only
      simp only [if_true]
      apply return_travel_eq_of_agree_links
      intro l hl
      by_cases axial : l.2 = a
      · have eq : l = (l.1,a) := Prod.ext rfl axial
        rw [eq,fine_history_time_read,fine_history_time_read]
      · have time := record e he l hl
        rw [fine_history_spatial_read w l axial time,fine_history_spatial_read z l axial time]
        exact (agree _ (refined_wilson_core_support_mem sigma m t b nf Nf s S e he l hl axial time)).symm)
    f localRead frameInv

/-- Preserve the exact two-ended observable by leaving its
recorded core data fixed. Other native links, including the
rotation collar, are free to change. -/
theorem refined_wilson_pair_readout_eq_of_core_agree (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a) {nf : Side} {Nf : ℕ}
    (z w : PairedHistory Nf a nf) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let core := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks core.1 core.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let core := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks core.1 core.2, (l.1 a).val < Nf+1)
    (agree : ∀ l ∈ (refinedWilsonSliceCoreSupport sigma m t b nf Nf s S ∪
        refinedWilsonSliceCoreSupport sigma m t b nf Nf u D),
      pinnedHistoryLink z.1 z.2 l = pinnedHistoryLink w.1 w.2 l)
    (f g : Leaf SUtwo a n → ℝ)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) :
    refinedWilsonPairReadout sigma m t b s u f g w = refinedWilsonPairReadout sigma m t b s u f g z := by
  have first := refined_core_slice_read_eq_of_agree sigma m t b direction z w hn s S
    srcChart recordSrc (fun l hl => agree l (Finset.mem_union_left _ hl)) f fLocal fInv
  have last := refined_core_slice_read_eq_of_agree sigma m t b direction z w hn u D
    endChart recordEnd (fun l hl => agree l (Finset.mem_union_right _ hl)) g gLocal gInv
  unfold refinedWilsonPairReadout
  exact congrArg₂ (fun p q : ℝ × ℝ => (p.1-p.2)*(q.1-q.2)) first last

end
end Foundations.Substitutions.WilsonTick
