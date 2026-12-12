import Foundations.Substitutions.WilsonTick.FieldContinuumPivotExchange

/-! Temporal changes of the frame carried by a refined Wilson read. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators Quaternion

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ} {R : Finset (PinnedLink N a n)}

private theorem returnChord_product_bound (p q r s : SUtwo.El) :
    returnChord (p*q) (r*s) ≤ returnChord p r+returnChord q s := by
  have D := returnChord_triangle (p*q) (r*q) (r*s)
  rwa [returnChord_right,returnChord_left] at D

private theorem returnChord_travel_first (V K : Links (Per n) WilsonPairedLink) (b : Site n) (w : Walk) :
    returnChord (travel V b w).1 (travel K b w).1 ≤
      ((returnReadLinks b w).map fun e => returnChord (V e).1 (K e).1).sum := by
  induction w generalizing b with
  | nil => simp [travel,returnChord,returnReadLinks]
  | cons d w ih =>
    have head : returnChord (d.read V b).1 (d.read K b).1 = returnChord (V (d.used b)).1 (K (d.used b)).1 := by
      unfold Step.read
      split
      · exact returnChord_inv _ _
      · rfl
    change returnChord ((d.read V b).1 * (travel V (b+d.vec) w).1)
      ((d.read K b).1 * (travel K (b+d.vec) w).1) ≤ _
    simp only [returnReadLinks,List.map_cons,List.sum_cons]
    exact (returnChord_product_bound _ _ _ _).trans (add_le_add head.le (ih _))

private def heldAddressChord (F : HeldShellForest R) (z : PairedHistory N a n) (v : PinnedLink N a n) : ℝ := by
  classical
  exact Fin.cases (motive := fun _ => Tile a n → ℝ) (fun _ => 0)
    (fun j e => if h : wilsonShellInterior R (j,e) then
      let read := F.basedLink ((joinStationaryShell R).symm z).1 ⟨(j,e),h⟩
      returnChord read.1 read.2
    else 0) v.1 v.2

/-- Charge the actual recorded held occurrence. Time links and all
forest parents carry zero discrepancy in the common frame. -/
def fineHeldFrameChord (F : HeldShellForest R) (z : PairedHistory N a n) (l : Edge (Site n)) : ℝ :=
  if space : l.2 ≠ a then
    if time : (l.1 a).val < N+1 then heldAddressChord F z (wilsonFineHistoryAddress l space time)
    else 0
  else 0

private theorem held_address_frame_chord (F : HeldShellForest R) (z : PairedHistory N a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R) (v : PinnedLink N a n) (mem : v ∈ R) :
    let u := F.frame ((joinStationaryShell R).symm z).1
    let p := pinnedHistoryLink z.1 z.2 v
    returnChord p.1 ((u v.2.1)⁻¹*p.2*u (forward a v.2.1 v.2.2)) = heldAddressChord F z v := by
  classical
  obtain ⟨s,e⟩ := v
  induction s using Fin.cases with
  | zero => exact (noParent e mem).elim
  | succ j =>
    let x := ((joinStationaryShell R).symm z).1
    have held : wilsonShellInterior R (j,e) := mem
    have read := F.framed_held_link_eq_based x ⟨(j,e),held⟩
    change returnChord (x ⟨(j,e),held⟩).1
        ((F.frame x)⁻¹ e.1 * (x ⟨(j,e),held⟩).2 * (((F.frame x)⁻¹) (forward a e.1 e.2))⁻¹) =
      returnChord (F.basedLink x ⟨(j,e),held⟩).1 (F.basedLink x ⟨(j,e),held⟩).2 at read
    simp only [Pi.inv_apply,inv_inv] at read
    simp only [heldAddressChord,Fin.cases_succ,dif_pos held]
    exact read

private theorem fine_held_edge_frame_chord (F : HeldShellForest R) (z : PairedHistory N a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R) (l : Edge (Site n))
    (cert : ∀ space : l.2 ≠ a,
      ∃ time : (l.1 a).val < N+1, wilsonFineHistoryAddress l space time ∈ R) :
    let V := HeldShellForest.nativeHistoryLinks z.1 z.2
    let frame := fineExchangeRouteFrame (F.frame ((joinStationaryShell R).symm z).1)
    let K := Lattice.gauge frame (fun e => (V e).swap)
    returnChord (V l).1 (K l).1 = fineHeldFrameChord F z l := by
  intro V frame K
  obtain ⟨y,d⟩ := l
  by_cases space : d ≠ a
  · obtain ⟨s,inside⟩ := cert space
    have last : drop a (y+Lattice.step d) = forward a (drop a y) ⟨d,space⟩ := by
      calc
        _ = drop a (plane a (y a) (drop a y)+Lattice.step d) := by rw [plane_from]
        _ = _ := by rw [Slice.shift (p := ⟨d,space⟩),dropped]
    let u := F.frame ((joinStationaryShell R).symm z).1
    change returnChord (V (y,d)).1 (((u (drop a y))⁻¹*(V (y,d)).2)*
      ((u (drop a (y+Lattice.step d)))⁻¹)⁻¹) = _
    rw [inv_inv,last]
    dsimp only [V]
    rw [fine_history_spatial_read z (y,d) space s]
    unfold fineHeldFrameChord
    rw [dif_pos space,dif_pos s]
    exact held_address_frame_chord F z noParent _ inside
  · have axial : d = a := by simpa using space
    subst d
    have same : drop a (y+Lattice.step a) = drop a y := by
      calc
        _ = drop a (plane a (y a) (drop a y)+Lattice.step a) := by rw [plane_from]
        _ = _ := by rw [lift_time,dropped]
    let u := F.frame ((joinStationaryShell R).symm z).1
    change returnChord (V (y,a)).1 (((u (drop a y))⁻¹*(V (y,a)).2)*
      ((u (drop a (y+Lattice.step a)))⁻¹)⁻¹) = _
    rw [inv_inv,same]
    dsimp only [V]
    rw [fine_history_time_read z y]
    simp [fineHeldFrameChord,returnChord]

/-- The end-to-end mismatch on a held path is paid by the ordered
occurrences of its based held returns. -/
theorem fine_held_route_frame_chord (F : HeldShellForest R) (z : PairedHistory N a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R) (x : Site n) (route : Walk)
    (held : WilsonFineRouteColor R x route true) :
    let V := HeldShellForest.nativeHistoryLinks z.1 z.2
    let frame := fineExchangeRouteFrame (F.frame ((joinStationaryShell R).symm z).1)
    let p := travel V x route
    returnChord p.1 (frame x*p.swap*(frame (stop x route))⁻¹).1 ≤
      ((returnReadLinks x route).map (fineHeldFrameChord F z)).sum := by
  intro V frame p
  have sw : travel (fun l => (V l).swap) x route = p.swap := by
    clear held
    unfold p
    induction route generalizing x with
    | nil => rfl
    | cons d route ih =>
      simp only [travel,ih,Step.read]
      split <;> rfl
  rw [← sw,← travel_gauge]
  refine (returnChord_travel_first V _ x route).trans (List.sum_le_sum fun l mem => ?_)
  have atLink := fine_held_edge_frame_chord F z noParent l (fun space => by
    obtain ⟨s,both⟩ := held l mem space
    exact ⟨s,both.mpr rfl⟩)
  exact atLink.le

/-- The fine word carrying a coarse temporal prefix. -/
def refinedTimePrefix (sigma : PisotSpec.Subst 4) (m : ℕ) (a : Axis) (s : ℕ) : Walk :=
  refineReturnWalk (substitutionReturnPath sigma m) (List.replicate s (posDir a))

theorem refined_time_prefix_succ (sigma : PisotSpec.Subst 4) (m : ℕ) (a : Axis) (s : ℕ) :
    refinedTimePrefix sigma m a (s+1) = refinedTimePrefix sigma m a s ++ substitutionReturnPath sigma m a := by
  unfold refinedTimePrefix
  rw [List.replicate_succ',refine_return_append]
  change _ ++ (substitutionReturnPath sigma m a ++ []) = _
  rw [List.append_nil]

/-- The effective exchange frame at the recut vertex, transported
along the physical fine time prefix. -/
def refinedTemporalFrame (sigma : PisotSpec.Subst 4) (m : ℕ)
    (x : Site n) (u : Thread SUtwo a n) (z : PairedHistory N a n) (s : ℕ) : WilsonPairedLink :=
  let ride := refinedTimePrefix sigma m a s
  let T := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) x ride
  T * fineExchangeRouteFrame u (stop x ride) * T.swap⁻¹

/-- Consecutive coarse frames differ by exactly the mismatch on the
one refined temporal step between their physical endpoints. -/
theorem refined_temporal_frame_increment (sigma : PisotSpec.Subst 4) (m : ℕ)
    (x : Site n) (u : Thread SUtwo a n) (z : PairedHistory N a n) (s : ℕ) :
    let V := HeldShellForest.nativeHistoryLinks z.1 z.2
    let t := stop x (refinedTimePrefix sigma m a s)
    let route := substitutionReturnPath sigma m a
    let p := travel V t route
    let g := fineExchangeRouteFrame u
    returnChord (refinedTemporalFrame sigma m x u z (s+1)).1
        (refinedTemporalFrame sigma m x u z s).1 =
      returnChord p.1 (g t*p.swap*(g (stop t route))⁻¹).1 := by
  intro V t route p g
  let P := travel V x (refinedTimePrefix sigma m a s)
  let first := (g t).1
  let last := (g (stop t route)).1
  have next :
      (refinedTemporalFrame sigma m x u z (s+1)).1 =
        P.1*(p.1*last*(p.2)⁻¹)*(P.2)⁻¹ := by
    unfold refinedTemporalFrame
    rw [refined_time_prefix_succ]
    dsimp only
    rw [travel_append,stop_append]
    change (P.1*p.1)*last*(P.2*p.2)⁻¹ = _
    group
  have prev : (refinedTemporalFrame sigma m x u z s).1 = P.1*first*(P.2)⁻¹ := rfl
  rw [next,prev,returnChord_right,returnChord_left]
  change returnChord (p.1*last*(p.2)⁻¹) first = returnChord p.1 (first*p.2*last⁻¹)
  have d := returnChord_right (p.2*last⁻¹) (p.1*last*(p.2)⁻¹) first
  rw [show (p.1*last*(p.2)⁻¹)*(p.2*last⁻¹) = p.1 by group] at d
  simpa only [mul_assoc] using d.symm

/-- The frame increment is paid by the nontrivial based returns on
the actual fine temporal-step route. This retains occurrence
multiplicity and removes the parent links from the cost. -/
theorem refined_temporal_frame_increment_le (sigma : PisotSpec.Subst 4) (m : ℕ)
    (F : HeldShellForest R) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (x : Site n) (z : PairedHistory N a n) (s : ℕ) :
    let t := stop x (refinedTimePrefix sigma m a s)
    let route := substitutionReturnPath sigma m a
    let u := F.frame ((joinStationaryShell R).symm z).1
    WilsonFineRouteColor R t route true →
      returnChord (refinedTemporalFrame sigma m x u z (s+1)).1
          (refinedTemporalFrame sigma m x u z s).1 ≤
        ((returnReadLinks t route).map (fineHeldFrameChord F z)).sum := by
  intro t route u held
  rw [refined_temporal_frame_increment]
  exact fine_held_route_frame_chord F z noParent t route held

/-- Repaint the second sheet in the frame of its own recorded
slice, including the vacuum parent. -/
def temporalFrameRepaint (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    PairedHistory N a n :=
  (pinnedStripRepaintPair (u 0) z.1,fun j => pinnedStripRepaintPair (u j.succ) (z.2 j))

theorem temporal_frame_repaint_at_slice (u : Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory N a n) (s : Fin (N+1)) :
    let w := temporalFrameRepaint u z
    Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 s =
      pinnedStripRepaintPair (u s) (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 s) := by
  intro w
  induction s using Fin.cases <;> rfl

/-- The signed correction contributed by a slice-dependent frame.
Every term is a temporal plaquette price difference. -/
def temporalFrameAction (β : ℝ) (u : Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory N a n) : ℝ :=
  ∑ j : Fin N,
    let X := (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j.castSucc).2
    let Y := (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j.succ).2
    β*(transition a (repaint a X (u j.castSucc)) (repaint a Y (u j.succ)) 1 -
      transition a X Y 1)

private theorem temporal_row_two_frames_density {β : ℝ} (hβ : 0 ≤ β)
    (X Y : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    temporalRow β (repaint a X u) (repaint a Y v) =
      Real.exp (-β*(transition a (repaint a X u) (repaint a Y v) 1-transition a X Y 1)) *
        temporalRow β X Y := by
  let μ := trans n SUtwo a
  let K (X Y : Leaf SUtwo a n) := Slice.weight a β X Y 1
  let h := top μ (heatR a β)
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  have eigen (Z : Leaf SUtwo a n) : op μ K h Z = lam μ (heatR a β)*h Z := G.eigen Z
  have norm (Z : Leaf SUtwo a n) (q : Thread SUtwo a n) : h (repaint a Z q) = h Z :=
    top_repaint hβ Z q
  have part (Z : Leaf SUtwo a n) (q : Thread SUtwo a n) :
      evenPart a β (repaint a Z q) = evenPart a β Z := by
    unfold evenPart
    rw [Slice.cost_same]
  have weight_diff : K (repaint a X u) (repaint a Y v) =
      Real.exp (-β*(transition a (repaint a X u) (repaint a Y v) 1-transition a X Y 1))*K X Y := by
    unfold K Slice.weight
    rw [part,part]
    calc
      _ = evenPart a β X *
        (Real.exp (-β*(transition a (repaint a X u) (repaint a Y v) 1-transition a X Y 1)) *
          Real.exp (-β*transition a X Y 1)) * evenPart a β Y := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = _ := by ring
  simp only [temporal_row_ground_density,rowDensity]
  change K (repaint a X u) (repaint a Y v) * h (repaint a Y v) / op μ K h (repaint a X u) =
    _ * (K X Y*h Y/op μ K h X)
  rw [eigen,eigen,norm,norm,weight_diff]
  ring

/-- Exact density ratio for time-dependent repainting in the native
stationary history. The spatial weights and vacuum normalization
cancel slice by slice. -/
theorem temporal_frame_repaint_density {β : ℝ} (hβ : 0 ≤ β)
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    let w := temporalFrameRepaint u z
    wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2 =
      Real.exp (-temporalFrameAction β u z)*wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2 := by
  intro w
  let row (s : Fin (N+1)) := (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 s)
  let delta (j : Fin N) :=
    β*(transition a (repaint a (row j.castSucc).2 (u j.castSucc))
        (repaint a (row j.succ).2 (u j.succ)) 1 -
      transition a (row j.castSucc).2 (row j.succ).2 1)
  unfold wilsonHistoryDensity
  calc
    _ = ∏ j : Fin N,Real.exp (-(delta j))*wilsonDirectPairRow β (row j.castSucc) (row j.succ) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [temporal_frame_repaint_at_slice,temporal_frame_repaint_at_slice]
      unfold wilsonDirectPairRow pinnedStripRepaintPair
      rw [temporal_row_two_frames_density hβ]
      dsimp only [delta,row]
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib]
      rfl

private theorem chord_sq_temporal_price (X Y : SUtwo.El) :
    returnChord X Y ^ 2 = 2*SUtwo.price (X*Y⁻¹) := by
  have h := returnChord_right Y⁻¹ X Y
  rw [mul_inv_cancel] at h
  rw [← h,return_chord_identity_sq]

private theorem repaint_edge_frame_change (Y : Leaf SUtwo a n) (u v : Thread SUtwo a n)
    (e : Tile a n) :
    returnChord (repaint a Y u e) (repaint a Y v e) ≤
      returnChord (u e.1) (v e.1)+returnChord (u (forward a e.1 e.2)) (v (forward a e.1 e.2)) := by
  unfold repaint
  refine (returnChord_product_bound _ _ _ _).trans_eq ?_
  rw [returnChord_right,returnChord_inv]

/-- The cost of a temporal plaquette changes only through the jumps
of its two endpoint frames. Its linear term is paid against the
original temporal chord. -/
theorem temporal_plaquette_frame_jump (X Y : Leaf SUtwo a n) (u v : Thread SUtwo a n) (e : Tile a n) :
    let D := returnChord (X e) (Y e)
    let jump := returnChord (u e.1) (v e.1)+returnChord (u (forward a e.1 e.2)) (v (forward a e.1 e.2))
    |SUtwo.price (connect a (repaint a X u) (repaint a Y v) 1 e) -
        SUtwo.price (connect a X Y 1 e)| ≤ jump*D+jump^2/2 := by
  intro D jump
  let x := repaint a X u e
  let y := repaint a Y u e
  let y' := repaint a Y v e
  let D' := returnChord x y'
  have same : returnChord x y = D := by
    unfold x y D repaint
    rw [returnChord_right,returnChord_left]
  have y0 : returnChord y y' ≤ jump := repaint_edge_frame_change Y u v e
  have ahead : D' ≤ D+jump := by
    have d := returnChord_triangle x y y'
    rw [same] at d
    exact d.trans (add_le_add le_rfl y0)
  have backward : D ≤ D'+jump := by
    have d := returnChord_triangle x y' y
    rw [same,returnChord_symm y' y] at d
    exact d.trans (add_le_add le_rfl y0)
  have δ : |D'-D| ≤ jump := abs_le.mpr ⟨by linarith only [backward],by linarith only [ahead]⟩
  have hh : |D'^2-D^2| ≤ jump*(2*D+jump) := by
    have sp : 0 ≤ D'+D := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [show D'^2-D^2 = (D'-D)*(D'+D) by ring,abs_mul,abs_of_nonneg sp]
    exact mul_le_mul δ (by linarith only [ahead]) sp ((abs_nonneg _).trans δ)
  simp only [connect,Pi.one_apply,mul_one,inv_one]
  have cp := chord_sq_temporal_price x y'
  have cq := chord_sq_temporal_price (X e) (Y e)
  change |SUtwo.price (x*y'⁻¹)-SUtwo.price (X e*(Y e)⁻¹)| ≤ _
  rw [show SUtwo.price (x*y'⁻¹)-SUtwo.price (X e*(Y e)⁻¹) = (D'^2-D^2)/2 by
    change D'^2 = _ at cp
    change D^2 = _ at cq
    linarith only [cp,cq],abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith only [hh]


/-- The changes of frame at the two endpoints of each temporal
plaquette, each at its true recorded pair of slices. -/
def temporalFrameJump (u : Fin (N+1) → Thread SUtwo a n) (j : Fin N) (e : Tile a n) : ℝ :=
  returnChord (u j.castSucc e.1) (u j.succ e.1) +
    returnChord (u j.castSucc (forward a e.1 e.2)) (u j.succ (forward a e.1 e.2))

/-- Squared frame changes in the same measure of energy as the
original temporal plaquette prices. -/
def temporalFrameJumpEnergy (β : ℝ) (u : Fin (N+1) → Thread SUtwo a n) : ℝ :=
  β*∑ j : Fin N,∑ e : Tile a n,(temporalFrameJump u j e)^2

/-- The original temporal energy of the sheet that is repainted. -/
def temporalFrameNativeEnergy (β : ℝ) (z : PairedHistory N a n) : ℝ :=
  2*β*∑ j : Fin N, transition a
    (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j.castSucc).2
    (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j.succ).2 1

set_option maxHeartbeats 900000 in
/-- The linear frame error is paid against the actual temporal
energy, followed by a quadratic frame error. -/
theorem temporal_frame_action_le {β : ℝ} (hβ : 0 ≤ β)
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    |temporalFrameAction β u z| ≤
      Real.sqrt (temporalFrameJumpEnergy β u * temporalFrameNativeEnergy β z) +
        temporalFrameJumpEnergy β u / 2 := by
  let I := Fin N × Tile a n
  let X (j : Fin N) := (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j.castSucc).2
  let Y (j : Fin N) := (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j.succ).2
  let d (i : I) := returnChord (X i.1 i.2) (Y i.1 i.2)
  let J (i : I) := temporalFrameJump u i.1 i.2
  let cost (i : I) :=
    SUtwo.price (connect a (repaint a (X i.1) (u i.1.castSucc)) (repaint a (Y i.1) (u i.1.succ)) 1 i.2) -
      SUtwo.price (connect a (X i.1) (Y i.1) 1 i.2)
  have split : temporalFrameAction β u z = β*(∑ i : I,cost i) := by
    unfold temporalFrameAction
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [transition,cost,Finset.sum_sub_distrib,X,Y]
  have native : temporalFrameNativeEnergy β z = β*(∑ i : I,(d i)^2) := by
    unfold temporalFrameNativeEnergy
    rw [Fintype.sum_prod_type]
    simp_rw [d,chord_sq_temporal_price,← Finset.mul_sum]
    change _ = β*(2*∑ j : Fin N,∑ e : Tile a n,SUtwo.price (X j e*(Y j e)⁻¹))
    unfold transition
    simp only [connect,Pi.one_apply,mul_one,inv_one,X,Y]
    ring
  have jump_eq : temporalFrameJumpEnergy β u = β*(∑ i : I,(J i)^2) := by
    unfold temporalFrameJumpEnergy
    rw [Fintype.sum_prod_type]
  have geom : β*(∑ i : I,J i*d i) ≤
      Real.sqrt (temporalFrameJumpEnergy β u*temporalFrameNativeEnergy β z) := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) J d
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,jump_eq,native]
    exact (mul_le_mul_of_nonneg_left cs (sq_nonneg β)).trans_eq (by ring)
  have point (i : I) : |cost i| ≤ J i*d i+(J i)^2/2 :=
    temporal_plaquette_frame_jump (X i.1) (Y i.1) (u i.1.castSucc) (u i.1.succ) i.2
  rw [split,abs_mul,abs_of_nonneg hβ]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => point i) hβ).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_div,mul_add,← mul_div_assoc,← jump_eq]
  exact add_le_add geom le_rfl

/-- Exchange a shell in a prescribed slice-dependent frame and
restore that frame. -/
def exchangeTemporalFrameShell (R : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) : PairedHistory N a n :=
  temporalFrameRepaint u (exchangeSelectedShell R (fun _ => 1) (temporalFrameRepaint (fun s => (u s)⁻¹) z))

/-- The signed native action of the framed exchange consists of the
unframed cut action and the two temporal corrections. -/
def temporalFrameShellAction (β : ℝ) (R : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) : ℝ :=
  let z₀ := temporalFrameRepaint (fun s => (u s)⁻¹) z
  let z₁ := exchangeSelectedShell R (fun _ => 1) z₀
  temporalFrameAction β (fun s => (u s)⁻¹) z +
    selectedShellLogAction β R (fun _ => 1) z₀ + temporalFrameAction β u z₁

/-- Exact likelihood formula for the native, slice-dependent shell
exchange. The time-frame cost enters the density through actual
temporal transitions. -/
theorem temporal_frame_shell_density {β : ℝ} (hβ : 0 ≤ β) (R : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (z : PairedHistory N a n) :
    let w := exchangeTemporalFrameShell R u z
    wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2 =
      Real.exp (-temporalFrameShellAction β R u z) * wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2 := by
  intro w
  let z₀ := temporalFrameRepaint (fun s => (u s)⁻¹) z
  let z₁ := exchangeSelectedShell R (fun _ => 1) z₀
  change wilsonHistoryDensity (wilsonDirectPairRow β) (temporalFrameRepaint u z₁).1
      (temporalFrameRepaint u z₁).2 = _
  rw [temporal_frame_repaint_density hβ]
  rw [show wilsonHistoryDensity (wilsonDirectPairRow β) z₁.1 z₁.2 =
    Real.exp (-selectedShellLogAction β R (fun _ => 1) z₀) *
      wilsonHistoryDensity (wilsonDirectPairRow β) z₀.1 z₀.2 from
    selected_shell_log_density hβ R (fun _ => 1) noParent z₀]
  rw [show wilsonHistoryDensity (wilsonDirectPairRow β) z₀.1 z₀.2 =
    Real.exp (-temporalFrameAction β (fun s => (u s)⁻¹) z)*wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
    from temporal_frame_repaint_density hβ _ z]
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  unfold temporalFrameShellAction
  congr 2
  ring


/-- The frame correction to a shell action is paid by two temporal
jump bills, on the original and exchanged histories. -/
theorem temporal_frame_shell_correction_le {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    let v := fun s => (u s)⁻¹
    let z₀ := temporalFrameRepaint v z
    let z₁ := exchangeSelectedShell R (fun _ => 1) z₀
    |temporalFrameShellAction β R u z-selectedShellLogAction β R (fun _ => 1) z₀| ≤
      (Real.sqrt (temporalFrameJumpEnergy β v*temporalFrameNativeEnergy β z)+
        temporalFrameJumpEnergy β v/2) +
      (Real.sqrt (temporalFrameJumpEnergy β u*temporalFrameNativeEnergy β z₁)+
        temporalFrameJumpEnergy β u/2) := by
  intro v z₀ z₁
  have split : temporalFrameShellAction β R u z-selectedShellLogAction β R (fun _ => 1) z₀ =
      temporalFrameAction β v z+temporalFrameAction β u z₁ := by
    unfold temporalFrameShellAction
    change temporalFrameAction β v z+selectedShellLogAction β R (fun _ => 1) z₀+
        temporalFrameAction β u z₁-selectedShellLogAction β R (fun _ => 1) z₀ = _
    abel
  rw [split]
  exact (abs_add_le _ _).trans
    (add_le_add (temporal_frame_action_le hβ v z) (temporal_frame_action_le hβ u z₁))

/-- A parent occurrence of the held forest pays zero in the
temporal frame charge. -/
theorem fine_held_frame_chord_eq_zero_of_parent (F : HeldShellForest R) (z : PairedHistory N a n)
    (l : Edge (Site n)) (space : l.2 ≠ a) (time : (l.1 a).val < N+1)
    (v : {v // wilsonShellInterior R v}) (addr : wilsonFineHistoryAddress l space time = (v.1.1.succ,v.1.2))
    (parent : v.1 ∈ F.parentOccurrences) : fineHeldFrameChord F z l = 0 := by
  classical
  unfold fineHeldFrameChord
  rw [dif_pos space,dif_pos time,addr]
  obtain ⟨x,hx,edge⟩ := Finset.mem_image.mp parent
  have dep := (Finset.mem_filter.mp hx).2
  have same : (⟨F.link x,F.held x dep⟩ : {v // wilsonShellInterior R v}) = v :=
    Subtype.ext edge
  rw [← same]
  have h : wilsonShellInterior R ((F.link x).1,(F.link x).2) := F.held x dep
  simp only [heldAddressChord,Fin.cases_succ,dif_pos h]
  have vEq : (⟨((F.link x).1,(F.link x).2),h⟩ : {v // wilsonShellInterior R v}) =
      ⟨F.link x,F.held x dep⟩ := Subtype.ext (Prod.eta _)
  rw [vEq,F.based_link_parent _ x dep]
  simp [returnChord]


private theorem temporal_frame_repaint_link (u : Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory N a n) (v : PinnedLink N a n) :
    let w := temporalFrameRepaint u z
    let p := pinnedHistoryLink z.1 z.2 v
    pinnedHistoryLink w.1 w.2 v = (p.1,u v.1 v.2.1*p.2*(u v.1 (forward a v.2.1 v.2.2))⁻¹) := by
  intro w p
  obtain ⟨s,e⟩ := v
  unfold pinnedHistoryLink
  rw [temporal_frame_repaint_at_slice]
  rfl

/-- The time-framed contour retains a held link and applies the
two endpoint frames of its own recorded slice to a free link. -/
theorem exchange_temporal_frame_shell_link (R : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (z : PairedHistory N a n) (v : PinnedLink N a n) :
    let q := exchangeTemporalFrameShell R u z
    let p := pinnedHistoryLink z.1 z.2 v
    pinnedHistoryLink q.1 q.2 v = if v ∈ R then p else
      ((u v.1 v.2.1)⁻¹*p.2*u v.1 (forward a v.2.1 v.2.2),
        u v.1 v.2.1*p.1*(u v.1 (forward a v.2.1 v.2.2))⁻¹) := by
  classical
  intro q p
  let z₀ := temporalFrameRepaint (fun s => (u s)⁻¹) z
  let z₁ := exchangeSelectedShell R (fun _ => 1) z₀
  change pinnedHistoryLink (temporalFrameRepaint u z₁).1 (temporalFrameRepaint u z₁).2 v = _
  have e₁ := exchange_selected_shell_link_read R (fun _ => 1) noParent z₀ v
  dsimp only at e₁
  change pinnedHistoryLink z₁.1 z₁.2 v = _ at e₁
  rw [temporal_frame_repaint_link,e₁]
  dsimp only [z₀]
  rw [temporal_frame_repaint_link]
  by_cases held : v ∈ R
  · rw [if_pos held,if_pos held]
    apply Prod.ext
    · rfl
    · simp only [Pi.inv_apply,inv_inv]
      change u v.1 v.2.1*((u v.1 v.2.1)⁻¹*p.2*u v.1 (forward a v.2.1 v.2.2))*
        (u v.1 (forward a v.2.1 v.2.2))⁻¹ = p.2
      group
  · rw [if_neg held,if_neg held]
    simp only [Pi.one_apply,inv_one,one_mul,mul_one,Pi.inv_apply,inv_inv]
    rfl

private theorem refined_temporal_frame_first_inv (sigma : PisotSpec.Subst 4) (m : ℕ)
    (x : Site n) (u : Thread SUtwo a n) (z : PairedHistory N a n) (s : ℕ) :
    (refinedTemporalFrame sigma m x u z s).1 = ((refinedTemporalFrame sigma m x u z s).2)⁻¹ := by
  unfold refinedTemporalFrame fineExchangeRouteFrame
  simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,Prod.fst_swap,Prod.snd_swap]
  group

/-- The effective slice frame is attached to the coarse row and
time. Reading the root uses an arbitrary spatial direction. -/
def refinedRecordedSliceFrame (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (d₀ : Flat a) {nf : Side} {Nf : ℕ} (u : Thread SUtwo a nf) (z : PairedHistory Nf a nf)
    (s : Fin (N+1)) : Thread SUtwo a n :=
  fun x => (refinedTemporalFrame sigma m (refinedWilsonReadRoute sigma m t b nf (s,(x,d₀))).1 u z s.val).2

/-- With shared temporal legs retained, the physical fine exchange
induces the same slice frame on every coarse link endpoint of the
integer chart. -/
theorem refined_wilson_link_exchange_in_slice_frame (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n)
    {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf)
    (Rf : Finset (PinnedLink Nf a nf)) (U : ShellInteriorField Rf → Thread SUtwo a nf)
    (freef : ∀ e : Tile a nf, (0,e) ∉ Rf) (v : PinnedLink N a n) (hn : 2 ≤ n.val)
    (nowrap : (v.2.1 v.2.2-b v.2.2).val+1 < n.val)
    (Rc : Finset (PinnedLink N a n)) (freec : ∀ e : Tile a n, (0,e) ∉ Rc) :
    let route := refinedWilsonReadRoute sigma m t b nf v
    let rise := refinedTimePrefix sigma m a v.1.val
    let core := substitutionReturnPath sigma m v.2.2.val
    WilsonFineRouteColor Rf route.1 rise true →
    WilsonFineRouteColor Rf (stop route.1 rise) core (decide (v ∈ Rc)) →
    WilsonFineRouteColor Rf (stop (stop route.1 rise) core) (reverse rise) true →
      let π := refinedWilsonHistory (N := N) sigma m t b
      let u := U ((joinStationaryShell Rf).symm z).1
      let frames := refinedRecordedSliceFrame sigma m t b v.2.2 u z
      let q := exchangeTemporalFrameShell Rc frames (π z)
      let q' := π (exchangeSelectedShell Rf U z)
      pinnedHistoryLink q'.1 q'.2 v = pinnedHistoryLink q.1 q.2 v := by
  classical
  intro route rise core left middle right π u frames q q'
  let target := refinedWilsonReadRoute sigma m t b nf (v.1,(forward a v.2.1 v.2.2,v.2.2))
  have ends : stop (stop (stop route.1 rise) core) (reverse rise) = target.1 :=
    (refined_wilson_read_temporal_endpoints sigma m t b nf v hn nowrap).2
  have arrive : stop (stop route.1 rise) core = stop target.1 rise :=
    (refined_wilson_read_temporal_endpoints sigma m t b nf v hn nowrap).1
  have fine := refined_wilson_link_exchange_with_held_temporal_legs sigma m t b z Rf U freef v
    (decide (v ∈ Rc)) left middle right
  have coarse := exchange_temporal_frame_shell_link Rc frames freec (π z) v
  dsimp only at fine coarse
  change pinnedHistoryLink q'.1 q'.2 v = _
  rw [fine,coarse]
  by_cases inR : v ∈ Rc
  · simp only [inR,decide_true,if_true]
    rfl
  · simp only [inR,decide_false,Bool.false_eq_true,if_false]
    have same :
        (travel (HeldShellForest.nativeHistoryLinks z.1 z.2)
          (stop (stop (stop route.1 rise) core) (reverse rise)) rise *
          fineExchangeRouteFrame u (stop (stop route.1 rise) core) *
          (travel (HeldShellForest.nativeHistoryLinks z.1 z.2)
            (stop (stop (stop route.1 rise) core) (reverse rise)) rise).swap⁻¹) =
          refinedTemporalFrame sigma m target.1 u z v.1.val := by
      rw [ends,arrive]
      rfl
    change (refinedTemporalFrame sigma m route.1 u z v.1.val) *
        (pinnedHistoryLink (π z).1 (π z).2 v).swap *
        (travel (HeldShellForest.nativeHistoryLinks z.1 z.2)
          (stop (stop (stop route.1 rise) core) (reverse rise)) rise *
          fineExchangeRouteFrame u (stop (stop route.1 rise) core) *
          (travel (HeldShellForest.nativeHistoryLinks z.1 z.2)
            (stop (stop (stop route.1 rise) core) (reverse rise)) rise).swap⁻¹)⁻¹ = _
    rw [same]
    apply Prod.ext <;> simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,
      Prod.fst_swap,Prod.snd_swap,refined_temporal_frame_first_inv,inv_inv] <;> rfl


/-- The fine exterior exchange leaves the chosen interior frame
unchanged. A retained temporal prefix therefore leaves its induced
coarse slice frame unchanged too. -/
theorem refined_temporal_frame_fixed_on_held_prefix (sigma : PisotSpec.Subst 4)
    (m : ℕ) (x : Site n) (s : ℕ) (z : PairedHistory N a n)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (held : WilsonFineRouteColor R x (refinedTimePrefix sigma m a s) true) :
    let z' := exchangeSelectedShell R U z
    let u' := U ((joinStationaryShell R).symm z').1
    let u := U ((joinStationaryShell R).symm z).1
    refinedTemporalFrame sigma m x u' z' s = refinedTemporalFrame sigma m x u z s := by
  intro z' u' u
  have same : ((joinStationaryShell R).symm z').1 = ((joinStationaryShell R).symm z).1 := by
    change ((joinStationaryShell R).symm (exchangeSelectedShell R U z)).1 = _
    unfold exchangeSelectedShell
    rw [(joinStationaryShell R).symm_apply_apply]
  have prefix_read : travel (HeldShellForest.nativeHistoryLinks z'.1 z'.2) x (refinedTimePrefix sigma m a s) =
      travel (HeldShellForest.nativeHistoryLinks z.1 z.2) x (refinedTimePrefix sigma m a s) :=
    fine_route_exchange_read R U noParent z x (refinedTimePrefix sigma m a s) true held
  have frame : u' = u := congrArg U same
  unfold refinedTemporalFrame
  dsimp only
  rw [prefix_read,frame]

/-- The actual jump of the coarse slice frame is paid by the held
fine returns of the two next temporal blocks at its endpoints. -/
theorem refined_recorded_slice_frame_jump_le (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (d₀ : Flat a)
    {nf : Side} {Nf : ℕ} {Rf : Finset (PinnedLink Nf a nf)}
    (F : HeldShellForest Rf) (noParent : ∀ e : Tile a nf, (0,e) ∉ Rf)
    (z : PairedHistory Nf a nf) (j : Fin N) (e : Tile a n) :
    let base (x : Row a n) := (refinedWilsonReadRoute sigma m t b nf (j.castSucc,(x,d₀))).1
    let root (x : Row a n) := stop (base x) (refinedTimePrefix sigma m a j.val)
    let route := substitutionReturnPath sigma m a
    let charge (x : Row a n) := ((returnReadLinks (root x) route).map (fineHeldFrameChord F z)).sum
    WilsonFineRouteColor Rf (root e.1) route true →
    WilsonFineRouteColor Rf (root (forward a e.1 e.2)) route true →
      let u := F.frame ((joinStationaryShell Rf).symm z).1
      temporalFrameJump (refinedRecordedSliceFrame sigma m t b d₀ u z) j e ≤
        charge e.1+charge (forward a e.1 e.2) := by
  intro base root route charge left right u
  have step (x : Row a n) (prefixHeld : WilsonFineRouteColor Rf (root x) route true) :
      returnChord (refinedRecordedSliceFrame sigma m t b d₀ u z j.castSucc x)
          (refinedRecordedSliceFrame sigma m t b d₀ u z j.succ x) ≤ charge x := by
    let first := refinedTemporalFrame sigma m (base x) u z j.val
    let last := refinedTemporalFrame sigma m (base x) u z (j.val+1)
    change returnChord first.2 last.2 ≤ _
    calc
      _ = returnChord last.1 first.1 := by
        rw [refined_temporal_frame_first_inv,refined_temporal_frame_first_inv,returnChord_inv,returnChord_symm]
      _ ≤ charge x := refined_temporal_frame_increment_le sigma m F noParent (base x) z j.val prefixHeld
  exact add_le_add (step _ left) (step _ right)


/-- The held collar and the retained temporal routes determine one
finite set of actual recorded addresses for the framing forest. -/
def heldTemporalForestSupport {I : Type} [Fintype I] (R : Finset (PinnedLink N a n))
    (starts : I → Site n) (routes : I → Walk) : Finset (PinnedLink N a n) :=
  pinnedHeldCollar R ∪ Finset.univ.biUnion (fun i => wilsonFineRouteSupport N a (starts i) (routes i))

/-- A single fine forest frames both the ordinary crossing collar and
the retained time routes. Every non-parent fundamental return used
in the temporal bill closes on the same nonwrapping integer chart. -/
theorem held_temporal_routes_closed_forest {I : Type} [Fintype I]
    (R : Finset (PinnedLink N a n)) (starts : I → Site n) (routes : I → Walk)
    (held : ∀ i, WilsonFineRouteColor R (starts i) (routes i) true)
    (hN : 0 < N) (hn : 2 ≤ n.val) (b : Row a n)
    (nowrap : ∀ l : WilsonFreeHistoryLink N a n,
      (l.1.succ,l.2) ∈ heldTemporalForestSupport R starts routes →
        (l.2.1 l.2.2-b l.2.2).val+1 < n.val) :
    let C := heldTemporalForestSupport R starts routes
    ∃ F : HeldShellForest R,
      (∀ x, F.depth x ≠ 0 → ((F.link x).1.succ,(F.link x).2) ∈ C) ∧
      (∀ l : WilsonFreeHistoryLink N a n, (l.1.succ,l.2) ∈ C →
        F.rootVertex l.2.1 = F.rootVertex (forward a l.2.1 l.2.2) ∧
        ∀ p : Cover, stop p (F.nativeCycle l) = p) ∧
      ∀ x, F.depth x ≤ C.card := by
  classical
  intro C
  have memR : C ⊆ R := by
    intro v hv
    rcases Finset.mem_union.mp hv with collar|rail
    · exact (Finset.mem_inter.mp collar).2
    · obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp rail
      unfold wilsonFineRouteSupport at h
      obtain ⟨_,l,ml,space,time,eq⟩ := Finset.mem_filter.mp h
      obtain ⟨s,color⟩ := held i l ml space
      have inside := color.mpr rfl
      rwa [← eq]
  obtain ⟨F,parent,root,depth⟩ := held_shell_forest_on_with_depth_bound R C memR hN
  refine ⟨F,parent,?_,depth⟩
  intro l ml
  have same := root l ml
  have winding := F.spatial_cycle_zero_displacement_of_chart b hn
    (fun x hx => nowrap (F.link x) (parent x hx)) l same (nowrap l ml)
  refine ⟨same,fun p => ?_⟩
  rw [F.native_cycle_cover_stop]
  funext d
  rw [cover_signed_stop,winding d,add_zero]


private theorem list_charge_sum_sq_le (S : List ℝ) :
    S.sum^2 ≤ (S.length:ℝ)*(S.map fun x => x^2).sum := by
  have indexed (f : ℝ → ℝ) : (∑ j : Fin S.length,f S[j]) = (S.map f).sum := by
    rw [← List.sum_ofFn]
    congr
    exact List.ofFn_getElem_eq_map S f
  have bound := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j : Fin S.length => S[j])
  change (∑ j : Fin S.length, (id : ℝ → ℝ) S[j])^2 ≤ _ at bound
  rw [indexed id,indexed (fun x => x^2),Finset.card_univ,Fintype.card_fin,List.map_id] at bound
  exact bound

private theorem fine_held_frame_chord_nonneg (F : HeldShellForest R) (z : PairedHistory N a n)
    (l : Edge (Site n)) : 0 ≤ fineHeldFrameChord F z l := by
  unfold fineHeldFrameChord
  split
  · split
    · unfold heldAddressChord
      generalize (wilsonFineHistoryAddress l _ _) = v
      obtain ⟨s,e⟩ := v
      induction s using Fin.cases
      · rfl
      · simp only [Fin.cases_succ]
        split
        · exact norm_nonneg _
        · rfl
    · rfl
  · rfl

/-- The time-frame energy of the recut exchange is paid by squared
based returns at the actual fine occurrences of each endpoint's
temporal block. The Cauchy factor is the length of that block. -/
theorem refined_recorded_slice_frame_energy_le (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (d₀ : Flat a) {β : ℝ} (hβ : 0 ≤ β)
    {nf : Side} {Nf : ℕ} {Rf : Finset (PinnedLink Nf a nf)}
    (F : HeldShellForest Rf) (noParent : ∀ e : Tile a nf, (0,e) ∉ Rf)
    (z : PairedHistory Nf a nf) :
    let base (j : Fin N) (x : Row a n) := (refinedWilsonReadRoute sigma m t b nf (j.castSucc,(x,d₀))).1
    let root (j : Fin N) (x : Row a n) := stop (base j x) (refinedTimePrefix sigma m a j.val)
    let route := substitutionReturnPath sigma m a
    (∀ j x, WilsonFineRouteColor Rf (root j x) route true) →
      let u := F.frame ((joinStationaryShell Rf).symm z).1
      let charge (j : Fin N) (x : Row a n) :=
        ((returnReadLinks (root j x) route).map fun l => (fineHeldFrameChord F z l)^2).sum
      temporalFrameJumpEnergy β (refinedRecordedSliceFrame (N := N) sigma m t b d₀ u z) ≤
        2*β*(route.length:ℝ)*∑ j : Fin N,∑ e : Tile a n,
          (charge j e.1+charge j (forward a e.1 e.2)) := by
  intro base root route held u charge
  let sumCharge (j : Fin N) (x : Row a n) :=
    ((returnReadLinks (root j x) route).map (fineHeldFrameChord F z)).sum
  have size (x : Site nf) (w : Walk) : (returnReadLinks x w).length = w.length := by
    induction w generalizing x with
    | nil => rfl
    | cons d w ih => simp [returnReadLinks,ih]
  have sq (j : Fin N) (x : Row a n) : sumCharge j x ^ 2 ≤ (route.length:ℝ)*charge j x := by
    have h := list_charge_sum_sq_le ((returnReadLinks (root j x) route).map (fineHeldFrameChord F z))
    simpa only [List.length_map,size,List.map_map,Function.comp_def] using h
  have jump (j : Fin N) (e : Tile a n) :
      temporalFrameJump (refinedRecordedSliceFrame sigma m t b d₀ u z) j e ^ 2 ≤
        2*(route.length:ℝ)*(charge j e.1+charge j (forward a e.1 e.2)) := by
    let x := e.1
    let y := forward a e.1 e.2
    have h := refined_recorded_slice_frame_jump_le sigma m t b d₀ F noParent z j e (held j x) (held j y)
    have h0 : 0 ≤ temporalFrameJump (refinedRecordedSliceFrame sigma m t b d₀ u z) j e :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    have q := pow_le_pow_left₀ h0 h 2
    change _ ≤ (sumCharge j x+sumCharge j y)^2 at q
    nlinarith only [q,sq j x,sq j y,sq_nonneg (sumCharge j x-sumCharge j y)]
  unfold temporalFrameJumpEnergy
  calc
    _ = ∑ j : Fin N,∑ e : Tile a n,β*temporalFrameJump
        (refinedRecordedSliceFrame sigma m t b d₀ u z) j e ^ 2 := by simp only [Finset.mul_sum]
    _ ≤ ∑ j : Fin N,∑ e : Tile a n,
        (2*β*(route.length:ℝ))*(charge j e.1+charge j (forward a e.1 e.2)) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro e _
      exact (mul_le_mul_of_nonneg_left (jump j e) hβ).trans_eq (by ring)
    _ = _ := by simp only [Finset.mul_sum]


set_option maxHeartbeats 1000000 in
/-- Prescribed slice frames preserve the reference measure of the
actual stationary path, including the vacuum parent. -/
theorem temporal_frame_repaint_reference_preserving {β : ℝ} (hβ : 0 ≤ β)
    (u : Fin (N+1) → Thread SUtwo a n) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (temporalFrameRepaint u) base base := by
  intro ν ρ base
  let X := Leaf SUtwo a n
  let h := top ν (heatR a β)
  let d (x : X) := ENNReal.ofReal (h x ^ 2 / ∫ y,h y ^ 2 ∂ν)
  have haar (s : Fin (N+1)) : MeasurePreserving (fun x : X => repaint a x (u s)) ν ν :=
    measurePreserving_pi _ _ fun e : Tile a n => Orient.conj_mp (u s e.1) (u s (forward a e.1 e.2))
  have dm : Measurable d :=
    ((heat_top_continuous hβ).measurable.pow_const 2 |>.div_const _).ennreal_ofReal
  have vacuum : MeasurePreserving (fun x : X => repaint a x (u 0)) ρ ρ := by
    refine ⟨(haar 0).measurable,?_⟩
    change (ν.withDensity d).map (fun x => repaint a x (u 0)) = ν.withDensity d
    have eq : (fun x => d (repaint a x (u 0))) = d := by
      funext x
      unfold d h
      rw [top_repaint hβ]
    have numerator := map_density_composition (haar 0) d dm
    rw [eq] at numerator
    exact numerator
  let _ : IsProbabilityMeasure ρ := (temporal_kernel_ground (a := a) (n := n) hβ).wilson_vacuum_probability
  have pk : MeasurePreserving (pinnedStripRepaintPair (u 0)) (ρ.prod ρ) (ρ.prod ρ) :=
    (MeasurePreserving.id ρ).prod vacuum
  have qk (j : Fin N) : MeasurePreserving (pinnedStripRepaintPair (u j.succ)) (ν.prod ν) (ν.prod ν) :=
    (MeasurePreserving.id ν).prod (haar j.succ)
  exact pk.prod (measurePreserving_pi _ _ qk)

theorem temporal_frame_repaint_cancel (u : Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory N a n) :
    temporalFrameRepaint (fun s => (u s)⁻¹) (temporalFrameRepaint u z) = z := by
  rcases z with ⟨p,q⟩
  have undo (s : Fin (N+1)) (p : WilsonSlicePair a n) :
      pinnedStripRepaintPair (u s)⁻¹ (pinnedStripRepaintPair (u s) p) = p := by
    rcases p with ⟨p₁,p₂⟩
    simp [pinnedStripRepaintPair,repaint_split,inv_mul_cancel,repaint_one]
  exact Prod.ext (undo 0 p) (funext fun j => undo j.succ (q j))

/-- With a prescribed frame the time-dependent shell exchange is an
involution on the original recorded history. -/
theorem exchange_temporal_frame_shell_involutive (R : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) :
    Function.Involutive (exchangeTemporalFrameShell R u) := by
  intro z
  unfold exchangeTemporalFrameShell
  rw [temporal_frame_repaint_cancel,exchange_selected_shell_involutive]
  simpa only [inv_inv] using temporal_frame_repaint_cancel (fun s => (u s)⁻¹) z

/-- The true stationary exchange law for a prescribed sequence of
temporal frames. The density uses the two temporal corrections. -/
theorem temporal_frame_shell_exchange_map {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (u : Fin (N+1) → Thread SUtwo a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    μ.map (exchangeTemporalFrameShell R u) =
      μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-temporalFrameShellAction β R u z))) := by
  suffices preserve : let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (exchangeTemporalFrameShell R u) base base from
      stationary_involution_exchange_map hβ _ _ preserve (exchange_temporal_frame_shell_involutive R u)
        (temporal_frame_shell_density hβ R u noParent)
  dsimp only
  exact (temporal_frame_repaint_reference_preserving hβ u).comp
    ((exchange_selected_shell_preserving hβ R (fun _ => 1) measurable_const).comp
      (temporal_frame_repaint_reference_preserving hβ (fun s => (u s)⁻¹)))


end
end Foundations.Substitutions.WilsonTick
