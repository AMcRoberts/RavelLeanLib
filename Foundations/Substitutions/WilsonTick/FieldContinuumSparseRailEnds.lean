import Foundations.Substitutions.WilsonTick.FieldContinuumEndReturnThermal
import Foundations.Substitutions.WilsonTick.FieldContinuumStaticRailFrame

/-! Sparse cut accounting on the native fine path law. A fixed bound
on the local return fillings gives the charge per exceptional address.
The number of such addresses enters the physical time estimate.

## Constructing the charted frame

Use the positive reference word and a comparison word with the same
endpoints and uniform equal-index prefix width `r`. The held mask is the
reference rail together with the radius `r+1` cubes about each unmatched
reference occurrence. The comparison rail is included by
`rail_comparison_edge_in_tube`.

For a row on the spatial projection of the reference rail, use the
prefix to its first visit. Between visits to that row the positive
reference word moves only axially. All those link values are identity
in the stationary frame. Thus reference spatial links cancel in
`held_rail_reference_chord_zero`.

For any other row of the mask, take a cube containing that row and use
the reference prefix to its center, followed by a spatial coordinate
walk in that cube at its center's original slice. Both endpoints of
each coordinate step stay inside the cube. The choice of cube uses
addresses alone. The resulting row path reads only the held links.

Let `s = 3*(r+1)`. A nonreference held link lies in some cube. Both of
its rows are at spatial distance at most `s` from this cube's center.
The two row anchors on the reference rail are at spatial distance
at most `s` from their respective rows. Thus each anchor is within
spatial distance `2*s` of the cube center and the two anchors are
within distance `4*s` of each other. By `pisot_rail_projected_span`,
an anchor is within `L*(2*s+1)` reference steps of the center and the
two anchors are within `L*(4*s+1)` steps of each other.

Cancel the common reference prefix. The remaining closed walk uses
the short reference segment, the two spatial connectors, the actual
link, and two axial connectors to its slice. Each axial connector
has length at most `s+L*(2*s+1)`. Thus the total length is at most
`4*s+1+L*(8*s+3)`. It closes in the integer cover. Choose the
recorded chart to contain all its canonical filling cells, which
form a finite set at each depth. Its receipt count is bounded by
the square of the length bound, independently of depth, the chart
cutoffs, and the Wilson coupling.

The finite estimate below applies to that construction.

## Uniform block decay

At each index take the coordinatewise minimum of the two rail
vertices. These minima form a monotone sequence. For either rail
there are two positive paths from the current minimum to the next
vertex of that rail. One takes the coordinate connector to the
current vertex and then the actual step. The other advances along
the minima and then takes the next connector. Their difference is
a balanced chain, with both words of length at most `4*r+2`.
Take the upper difference minus the lower difference. Exact
matches contribute zero. Summing telescopes the connector chains
and cancels the minima paths. The connectors at both ends are empty.

All contributing balanced pairs belong to one finite roster up to
translation. Use `pisot_closed_rail_roster_contraction` with
`ε = 1/4`. There are at most two contributions per exceptional
index, and the exceptional count is bounded by the signed-chain
norm (`exchange_unmatched_count_le_signed_tiles`). Consequently
the normalized signed-chain norm halves after one fixed block of
refinement. `rail_block_decay` gives the bound at every depth, and
the exceptional fraction has the same geometric bound.

The assembly of the anchor paths, padding, and balanced local
chains is given here on paper. The finite Wilson estimate concerns
the signed action divided by the Perron clock. The common mass
under the native exchange uses the undivided action. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open PisotSpec.Subst PisotSpec.OrderedResidueSupport
open scoped BigOperators ENNReal Quaternion Topology

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

def pairedRailLoopPrice (b : Site n) (w : Walk) (z : PairedHistory N a n) : ℝ :=
  let p := pairedHistoryFirst z
  let q := pairedHistorySecond z
  SUtwo.price (travel (stationaryHistoryTorusField p.1 p.2) b w) +
    SUtwo.price (travel (stationaryHistoryTorusField q.1 q.2) b w)

/-- A selected link whose two framed values are represented by the
same short closed return on both sheets has a thermal charge bounded
solely by the size of its local filling. -/
theorem framed_mask_chord_thermal_of_return
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (T R : Finset (PinnedLink N a n)) (U : ShellInteriorField T → Thread SUtwo a n)
    (Um : Measurable U) (e : PinnedLink N a n) (b : Site n) (w : Walk)
    (cells : List (Site n × Axis × Axis))
    (recorded : ∀ c ∈ cells, (c.1 a).val < N ∧ (c.1 a).val+1 < n.val)
    (pay : ∀ G : Config SUtwo n, SUtwo.price (travel G b w) ≤
      (cells.length : ℝ)*(cells.map fun c => SUtwo.price (travel G c.1 (square c.2.1 c.2.2))).sum)
    (loop : ∀ z, (framedMaskChord T R U e z)^2 ≤ 4*pairedRailLoopPrice b w z) :
    β*(∫ z,(framedMaskChord T R U e z)^2 ∂wilsonStationaryPairPathLaw β N) ≤
      32*(cells.length:ℝ)^2*wilsonVacuumLocalThermalConstant a := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let f (z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) :=
    SUtwo.price (travel (stationaryHistoryTorusField z.1 z.2) b w)
  have fc : Continuous f := SUtwo.continuous_price.comp
    ((continuous_travel w b).comp continuous_stationary_history_torus_field)
  let P := pairedRailLoopPrice (N := N) (a := a) b w
  have pb : BM P := by
    refine ⟨(fc.measurable.comp measurable_paired_history_first).add
      (fc.measurable.comp measurable_paired_history_second),4,fun z => ?_⟩
    have p := SUtwo.price_range
      (travel (stationaryHistoryTorusField (pairedHistoryFirst z).1 (pairedHistoryFirst z).2) b w)
    have q := SUtwo.price_range
      (travel (stationaryHistoryTorusField (pairedHistorySecond z).1 (pairedHistorySecond z).2) b w)
    change |f (pairedHistoryFirst z)+f (pairedHistorySecond z)| ≤ 4
    rw [abs_of_nonneg (add_nonneg p.1 q.1)]
    exact (add_le_add p.2 q.2).trans_eq (by norm_num)
  have one : BM (fun _ : PairedHistory N a n => (1:ℝ)) :=
    ⟨measurable_const,1,fun _ => by norm_num⟩
  have price : β*(∫ z,P z ∂μ) ≤ 8*(cells.length:ℝ)^2*wilsonVacuumLocalThermalConstant a := by
    simpa only [one_mul,P,pairedRailLoopPrice,μ] using wilson_stationary_return_thermal_of_receipts hn hβ b w _ one
      (fun _ => le_rfl) cells recorded pay
  have cmp := integral_mono (framed_mask_chord_sq_bm T R U Um e).int
    (pb.int (μ := μ) |>.const_mul 4) loop
  change _ ≤ (∫ z,4*P z ∂μ) at cmp
  rw [integral_const_mul] at cmp
  have paid := mul_le_mul_of_nonneg_left cmp β0
  linarith only [paid,price]

theorem selected_held_chord_thermal_of_return
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (e : PinnedLink N a n) (b : Site n) (w : Walk)
    (cells : List (Site n × Axis × Axis))
    (recorded : ∀ c ∈ cells, (c.1 a).val < N ∧ (c.1 a).val+1 < n.val)
    (pay : ∀ G : Config SUtwo n, SUtwo.price (travel G b w) ≤
      (cells.length : ℝ)*(cells.map fun c => SUtwo.price (travel G c.1 (square c.2.1 c.2.2))).sum)
    (loop : ∀ z, (selectedHeldChord R U e z)^2 ≤ 4*pairedRailLoopPrice b w z) :
    β*(∫ z,(selectedHeldChord R U e z)^2 ∂wilsonStationaryPairPathLaw β N) ≤
      32*(cells.length:ℝ)^2*wilsonVacuumLocalThermalConstant a :=
  framed_mask_chord_thermal_of_return hn hβ R R U Um e b w cells recorded pay loop

/-- Two transported short loop values pay the squared discrepancy
whenever the transports preserve each loop's distance to identity.
The conjugating prefixes on the two sheets may have arbitrary length. -/
theorem rail_loop_pair_chord_sq (x y u v : SUtwo.El)
    (hu : SUtwo.price x = SUtwo.price u) (hv : SUtwo.price y = SUtwo.price v) :
    returnChord x y ^ 2 ≤ 4*(SUtwo.price u+SUtwo.price v) := by
  have tri := returnChord_triangle x 1 y
  rw [returnChord_symm 1 y] at tri
  have b := pow_le_pow_left₀ (norm_nonneg _) tri 2
  change returnChord x y ^ 2 ≤ _ at b
  have left := return_chord_identity_sq x
  have right := return_chord_identity_sq y
  rw [hu] at left
  rw [hv] at right
  nlinarith only [b,left,right,sq_nonneg (returnChord x 1-returnChord y 1)]

/-- All extra held links come from the fixed-radius box of some
exceptional occurrence. Counting the union honors overlap of boxes. -/
theorem sparse_rail_cut_card {ι : Type*}
    (D : Finset ι) (H R : Finset (PinnedLink N a n))
    (box : ι → Finset (PinnedLink N a n)) (K : ℕ)
    (covered : R ⊆ H ∪ D.biUnion box) (cap : ∀ i ∈ D, (box i).card ≤ K) :
    (R \ H).card ≤ D.card*K := by
  classical
  refine (Finset.card_le_card (s := R \ H) (t := D.biUnion box) ?_).trans
    (Finset.card_biUnion_le_card_mul D box K cap)
  intro e h
  obtain ⟨hr,nh⟩ := Finset.mem_sdiff.mp h
  exact (Finset.mem_union.mp (covered hr)).resolve_left nh

/-- Transfer a per-address thermal price to physical time. This
controls the whole native signed cut action in absolute mean. -/
theorem selected_held_cut_action_physical_le {ι : Type*}
    (hn : 2 ≤ n.val) {β lambda : ℝ} (hβ : 1 ≤ β) (lambda0 : 0 < lambda) (m : ℕ)
    (R H : Finset (PinnedLink N a n)) (buffer : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (matched : ∀ v ∈ H, ∀ z, selectedHeldChord R U v z = 0)
    (C : ℝ) (C0 : 0 ≤ C)
    (thermal : ∀ v ∈ R \ H, β*(∫ z, (selectedHeldChord R U v z)^2
      ∂wilsonStationaryPairPathLaw β N) ≤ C)
    (D : Finset ι) (box : ι → Finset (PinnedLink N a n)) (K : ℕ)
    (covered : R ⊆ H ∪ D.biUnion box) (cap : ∀ i ∈ D, (box i).card ≤ K) :
    (∫ z, |selectedShellLogAction β R U z| ∂wilsonStationaryPairPathLaw β N)/lambda^m ≤
      (D.card:ℝ)/lambda^m*((K:ℝ)*(pinnedIncidentCapacity a:ℝ)*
        (32*C+8*wilsonVacuumLocalThermalConstant a)) := by
  have bill := selected_held_cut_action_le_sparse_thermal hn hβ R H buffer U Um matched C C0 thermal
  have count : ((R \ H).card:ℝ) ≤ (D.card:ℝ)*(K:ℝ) := by
    exact_mod_cast sparse_rail_cut_card D H R box K covered cap
  have Cfast : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right count (by positivity :
    (0:ℝ) ≤ pinnedIncidentCapacity a)) (by positivity : 0 ≤ 32*C+8*wilsonVacuumLocalThermalConstant a)
  refine (div_le_div_of_nonneg_right (bill.trans b) (pow_pos lambda0 m).le).trans_eq ?_
  ring


variable {R : Finset (PinnedLink N a n)}

/-- The two anchor products read the same ordered paths on their
respective sheets. The exterior used to evaluate them is fixed. -/
def heldRailAnchor (b : Site n) (path : Row a n → Walk) (x : ShellInteriorField R)
    (r : Row a n) : WilsonPairedLink :=
  let w := joinStationaryShell R (x,((1,1),fun _ => 1))
  travel (HeldShellForest.nativeHistoryLinks w.1 w.2) b (path r)

/-- A single spatial frame is selected from the held history. Its
value at a row stays fixed through the entire native path. -/
def heldRailFrame (b : Site n) (path : Row a n → Walk) (x : ShellInteriorField R) :
    Thread SUtwo a n :=
  fun r => (heldRailAnchor b path x r).2⁻¹*(heldRailAnchor b path x r).1

theorem held_rail_frame_measurable (b : Site n) (path : Row a n → Walk) :
    Measurable (heldRailFrame (R := R) b path) := by
  apply measurable_pi_lambda
  intro r
  let fill (x : ShellInteriorField R) := joinStationaryShell R (x,((1,1),fun _ => 1))
  have fm : Measurable fill := (joinStationaryShell R).measurable.comp
    (measurable_id.prodMk measurable_const)
  let link (z : PairedHistory N a n) := HeldShellForest.nativeHistoryLinks z.1 z.2
  have cfg : Continuous link := by
    apply continuous_pi
    intro e
    exact ((continuous_apply e).comp (continuous_stationary_history_torus_field.comp
      (continuous_fst.fst.prodMk (continuous_pi fun j => ((continuous_apply j).comp continuous_snd).fst)))).prodMk
      ((continuous_apply e).comp (continuous_stationary_history_torus_field.comp
      (continuous_fst.snd.prodMk (continuous_pi fun j => ((continuous_apply j).comp continuous_snd).snd))))
  have c₁ : Continuous (fun z : PairedHistory N a n => travel (fun e => (link z e).1) b (path r)) :=
    (continuous_travel (G := SUtwo) (path r) b).comp
      (continuous_pi fun e => ((continuous_apply e).comp cfg).fst)
  have c₂ : Continuous (fun z : PairedHistory N a n => travel (fun e => (link z e).2) b (path r)) :=
    (continuous_travel (G := SUtwo) (path r) b).comp
      (continuous_pi fun e => ((continuous_apply e).comp cfg).snd)
  have h : Measurable (fun x => heldRailAnchor (R := R) b path x r) := by
    simpa only [heldRailAnchor,HeldShellForest.travel_pair_components,Function.comp_def,link,fill] using
      (c₁.prodMk c₂).measurable.comp fm
  exact h.snd.inv.mul h.fst

private theorem static_rail_repaint_link (u : Thread SUtwo a n) (z : PairedHistory N a n)
    (v : PinnedLink N a n) :
    pinnedHistoryLink (repaintPairedHistory u z).1 (repaintPairedHistory u z).2 v =
      ((pinnedHistoryLink z.1 z.2 v).1,
        u v.2.1*(pinnedHistoryLink z.1 z.2 v).2*(u (forward a v.2.1 v.2.2))⁻¹) := by
  rcases v with ⟨t,e⟩
  induction t using Fin.cases <;> rfl

/-- The relative repaint chord is exactly the discrepancy of the
two separately anchored link values. -/
theorem held_rail_frame_mask_chord (E : Finset (PinnedLink N a n)) (b : Site n) (path : Row a n → Walk)
    (e : PinnedLink N a n) (he : e ∈ E) (z : PairedHistory N a n) :
    let A := heldRailAnchor b path ((joinStationaryShell R).symm z).1 e.2.1
    let B := heldRailAnchor b path ((joinStationaryShell R).symm z).1 (forward a e.2.1 e.2.2)
    let X := pinnedHistoryLink z.1 z.2 e
    framedMaskChord R E (heldRailFrame b path) e z =
      returnChord (A.1*X.1*B.1⁻¹) (A.2*X.2*B.2⁻¹) := by
  intro A B X
  unfold framedMaskChord pinnedExchangeChord
  rw [if_pos he,static_rail_repaint_link]
  change returnChord ((A.2⁻¹*A.1)⁻¹*X.2*((B.2⁻¹*B.1)⁻¹)⁻¹) X.1 = _
  rw [returnChord_symm]
  let V := (A.2⁻¹*A.1)⁻¹*X.2*((B.2⁻¹*B.1)⁻¹)⁻¹
  calc
    returnChord X.1 V = returnChord (A.1*X.1) (A.1*V) := (returnChord_left _ _ _).symm
    _ = returnChord (A.1*X.1*B.1⁻¹) (A.1*V*B.1⁻¹) := (returnChord_right _ _ _).symm
    _ = _ := congrArg (returnChord (A.1*X.1*B.1⁻¹)) (by dsimp [V]; group)

theorem held_rail_frame_chord (b : Site n) (path : Row a n → Walk)
    (e : PinnedLink N a n) (he : e ∈ R) (z : PairedHistory N a n) :
    let A := heldRailAnchor b path ((joinStationaryShell R).symm z).1 e.2.1
    let B := heldRailAnchor b path ((joinStationaryShell R).symm z).1 (forward a e.2.1 e.2.2)
    let X := pinnedHistoryLink z.1 z.2 e
    selectedHeldChord R (heldRailFrame b path) e z =
      returnChord (A.1*X.1*B.1⁻¹) (A.2*X.2*B.2⁻¹) :=
  held_rail_frame_mask_chord R b path e he z

/-- The common prefix of the two anchor routes cancels by conjugation.
Only the local bridge is charged. -/
theorem rail_local_bridge_price {H : Type*} [AddCommGroup H] [One H]
    (G : Links H SUtwo.El) (b : Four H) (P X E Y : Walk)
    (meet : stop (stop (stop b P) X) E = stop (stop b P) Y) :
    SUtwo.price (travel G b (P++X)*travel G (stop (stop b P) X) E*
      (travel G b (P++Y))⁻¹) =
    SUtwo.price (travel G (stop b P) (X++E++reverse Y)) := by
  rw [travel_append,travel_append,travel_append,travel_append,stop_append,meet,travel_reverse,mul_inv_rev]
  have eq : travel G b P * travel G (stop b P) X * travel G (stop (stop b P) X) E *
      ((travel G (stop b P) Y)⁻¹ * (travel G b P)⁻¹) =
      travel G b P * (travel G (stop b P) X * travel G (stop (stop b P) X) E *
        (travel G (stop b P) Y)⁻¹) * (travel G b P)⁻¹ := by group
  rw [eq,SUtwo.price_conj]


/-- Anchor products computed from the held coordinates are literally
the products on the fine history when the anchor path stays inside
the cut. Traversing any number of time edges needs no additional
coordinates in the stationary temporal frame. -/
theorem held_rail_anchor_reads_native (b : Site n) (path : Row a n → Walk)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R) (r : Row a n)
    (color : WilsonFineRouteColor R b (path r) true) (z : PairedHistory N a n) :
    heldRailAnchor b path ((joinStationaryShell R).symm z).1 r =
      travel (HeldShellForest.nativeHistoryLinks z.1 z.2) b (path r) := by
  let x := ((joinStationaryShell R).symm z).1
  let w := joinStationaryShell R (x,((1,1),fun _ => 1))
  unfold heldRailAnchor
  change travel (HeldShellForest.nativeHistoryLinks w.1 w.2) b (path r) = _
  apply return_travel_eq_of_agree_links
  rintro ⟨l,d⟩ on
  by_cases hd : d = a
  · subst d
    rw [fine_history_time_read,fine_history_time_read]
  · obtain ⟨rec,hm⟩ := color (l,d) on hd
    rw [fine_history_spatial_read w (l,d) hd rec,fine_history_spatial_read z (l,d) hd rec]
    have hr := hm.mpr rfl
    revert hr
    rcases eq : wilsonFineHistoryAddress (N := N) (l,d) hd rec with ⟨t,e⟩
    intro hr
    induction t using Fin.cases with
    | zero => exact (noParent e hr).elim
    | succ j =>
      let v : {v // wilsonShellInterior R v} := ⟨(j,e),hr⟩
      rw [← shell_coordinate_read R w v,← shell_coordinate_read R z v]
      change ((joinStationaryShell R).symm w).1 v = x v
      rw [show w = joinStationaryShell R (x,((1,1),fun _ => 1)) from rfl,
        MeasurableEquiv.symm_apply_apply]

private theorem native_travel_axial (z : PairedHistory N a n) (b : Site n) (w : Walk)
    (axial : ∀ e ∈ w, e.dir = a) :
    travel (HeldShellForest.nativeHistoryLinks z.1 z.2) b w = 1 := by
  induction w generalizing b with
  | nil => rfl
  | cons e w ih =>
    have er := axial e (List.mem_cons_self ..)
    have tail := ih (b+e.vec) (fun d hd => axial d (List.mem_cons_of_mem _ hd))
    simp only [travel,tail,mul_one,Step.read]
    have h : HeldShellForest.nativeHistoryLinks z.1 z.2 (e.used b) = 1 := by
      rcases e with ⟨d,neg⟩
      change d = a at er
      subst d
      cases neg <;> exact fine_history_time_read z _
    rw [h]
    split <;> simp


set_option maxHeartbeats 900000 in
/-- Two held anchors that share an ordered prefix pay their crossing
by the local loop between their tails. Axial connectors change slices
without contributing to either anchor product. -/
theorem held_rail_mask_chord_le_local_bridge
    (E : Finset (PinnedLink N a n)) (b y : Site n) (path : Row a n → Walk)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (d : Flat a) (recorded : (y a).val < N+1)
    (hr : wilsonFineHistoryAddress (N := N) (y,d.val) d.property recorded ∈ E)
    (P X Y T₁ T₂ : Walk)
    (source : path (drop a y) = P++X)
    (target : path (forward a (drop a y) d) = P++Y)
    (color₁ : WilsonFineRouteColor R b (path (drop a y)) true)
    (color₂ : WilsonFineRouteColor R b (path (forward a (drop a y) d)) true)
    (axial₁ : ∀ s ∈ T₁, s.dir = a) (axial₂ : ∀ s ∈ T₂, s.dir = a)
    (start : stop (stop (stop b P) X) T₁ = y)
    (stopAt : stop (stop (stop b P) Y) T₂ = y+step d.val)
    (z : PairedHistory N a n) :
    (framedMaskChord R E (heldRailFrame b path)
      (wilsonFineHistoryAddress (y,d.val) d.property recorded) z)^2 ≤
      4*pairedRailLoopPrice (stop b P) ((X++T₁)++[posDir d.val]++reverse (Y++T₂)) z := by
  have h := held_rail_frame_mask_chord (R := R) E b path _ hr z
  dsimp only [wilsonFineHistoryAddress] at h
  rw [held_rail_anchor_reads_native b path noParent _ color₁ z,
    held_rail_anchor_reads_native b path noParent _ color₂ z,source,target] at h
  have read := fine_history_spatial_read z (y,d.val) d.property recorded
  dsimp only [wilsonFineHistoryAddress] at read
  rw [← read] at h
  change (framedMaskChord R E (heldRailFrame b path) (⟨(y a).val,recorded⟩,drop a y,d) z)^2 ≤ _
  rw [h]
  let G := HeldShellForest.nativeHistoryLinks z.1 z.2
  let w := (X++T₁)++[posDir d.val]++reverse (Y++T₂)
  have a₁ : travel G b (P++X) = travel G b (P++(X++T₁)) := by
    rw [← List.append_assoc, travel_append (b := T₁),native_travel_axial z _ _ axial₁,mul_one]
  have a₂ : travel G b (P++Y) = travel G b (P++(Y++T₂)) := by
    rw [← List.append_assoc, travel_append (b := T₂),native_travel_axial z _ _ axial₂,mul_one]
  have hstart : stop (stop b P) (X++T₁) = y := by rwa [stop_append]
  have hend : stop (stop b P) (Y++T₂) = y+step d.val := by rwa [stop_append]
  have meet : stop (stop (stop b P) (X++T₁)) [posDir d.val] = stop (stop b P) (Y++T₂) := by
    rw [hstart,hend]
    simp [stop,Step.vec_pos]
  have link : travel G (stop (stop b P) (X++T₁)) [posDir d.val] = G (y,d.val) := by
    rw [hstart]
    simp [travel,Step.pos_read]
  change returnChord ((travel G b (P++X)).1*(G (y,d.val)).1*(travel G b (P++Y)).1⁻¹)
    ((travel G b (P++X)).2*(G (y,d.val)).2*(travel G b (P++Y)).2⁻¹)^2 ≤ _
  rw [a₁,a₂,← link]
  simp only [HeldShellForest.travel_pair_components]
  have p₁ := rail_local_bridge_price (fun e => (G e).1) b P (X++T₁) [posDir d.val] (Y++T₂) meet
  have p₂ := rail_local_bridge_price (fun e => (G e).2) b P (X++T₁) [posDir d.val] (Y++T₂) meet
  exact rail_loop_pair_chord_sq _ _ _ _ p₁ p₂

theorem held_rail_chord_le_local_bridge
    (b y : Site n) (path : Row a n → Walk)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (d : Flat a) (recorded : (y a).val < N+1)
    (hr : wilsonFineHistoryAddress (N := N) (y,d.val) d.property recorded ∈ R)
    (P X Y T₁ T₂ : Walk)
    (source : path (drop a y) = P++X)
    (target : path (forward a (drop a y) d) = P++Y)
    (color₁ : WilsonFineRouteColor R b (path (drop a y)) true)
    (color₂ : WilsonFineRouteColor R b (path (forward a (drop a y) d)) true)
    (axial₁ : ∀ s ∈ T₁, s.dir = a) (axial₂ : ∀ s ∈ T₂, s.dir = a)
    (start : stop (stop (stop b P) X) T₁ = y)
    (stopAt : stop (stop (stop b P) Y) T₂ = y+step d.val)
    (z : PairedHistory N a n) :
    (selectedHeldChord R (heldRailFrame b path)
      (wilsonFineHistoryAddress (y,d.val) d.property recorded) z)^2 ≤
      4*pairedRailLoopPrice (stop b P) ((X++T₁)++[posDir d.val]++reverse (Y++T₂)) z :=
  held_rail_mask_chord_le_local_bridge R b y path noParent d recorded hr P X Y T₁ T₂ source target
    color₁ color₂ axial₁ axial₂ start stopAt z

/-- The sorted filling of a zero-displacement word uses at most
the square of its length in plaquettes, with repetitions. -/
theorem rail_local_bridge_receipts (b : Site n) (w : Walk)
    (zero : ∀ d, signedAxisDisplacement w d = 0) :
    ∃ cells : List (Site n × Axis × Axis), cells.length ≤ w.length^2 ∧
      ∀ G : Config SUtwo n, SUtwo.price (travel G b w) ≤
        (cells.length:ℝ)*(cells.map fun c => SUtwo.price (travel G c.1 (square c.2.1 c.2.2))).sum := by
  obtain ⟨C,len,h⟩ := signed_return_filling_squared_budget (R := Per n) w
  let cells := C.map fun c =>
    (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2,c.2.1.dir,c.2.2.dir)
  refine ⟨cells,by simpa only [cells,List.length_map] using len,fun G => ?_⟩
  have pay := h G b
  rw [signed_return_normal_word_empty_of_zero_displacement w zero,travel,return_chord_identity_sq] at pay
  simp only [cells,List.length_map,List.map_map,Function.comp_def]
  linarith only [pay]

/-- The count used in the native cut bound is the literal ordered
occurrence mismatch count from the Pisot refinement. -/
theorem pisot_rail_exception_fraction_small (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Axis → ℝ} (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (u v : List Axis) (b : Cover) (balanced : ab u = ab v) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z := v.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ((Finset.univ.filter fun i : Fin w.length =>
        exchangeOccurrence c w i ≠ exchangeOccurrence c z i).card : ℝ)/lambda^m ≤ ε := by
  obtain ⟨_,bound⟩ := pisot_refined_exchange_local_gauge_receipts sigma pisot irr lengths u v b balanced
  intro ε εpos
  obtain ⟨K,small⟩ := bound ε εpos
  refine ⟨K,fun m hm => ?_⟩
  obtain ⟨_,count,_,_⟩ := small m hm
  exact (div_le_iff₀ (pow_pos (zero_lt_one.trans pisot.2.1) _)).mpr count


/-- Convert the cover links to recorded spatial history addresses.
Axial edges have no link variable in this gauge. -/
def nativeRailAddresses (a : Axis) (n : Side) (N : ℕ) (t : Cover)
    (E : Finset (Edge Cover)) : Finset (PinnedLink N a n) :=
  E.biUnion fun e =>
    let l : Edge (Site n) := (exchangeTorusSite n (t+e.1),e.2)
    if hs : l.2 ≠ a then
      if ht : (l.1 a).val < N+1 then {wilsonFineHistoryAddress l hs ht} else ∅
    else ∅

theorem native_rail_addresses_card_le (a : Axis) (n : Side) (N : ℕ) (t : Cover)
    (E : Finset (Edge Cover)) : (nativeRailAddresses a n N t E).card ≤ E.card := by
  unfold nativeRailAddresses
  simpa using Finset.card_biUnion_le_card_mul E _ 1 (by
    intro e _
    split_ifs <;> simp)

theorem native_rail_addresses_biUnion {ι : Type*} (a : Axis) (n : Side) (N : ℕ) (t : Cover)
    (U : Finset ι) (E : ι → Finset (Edge Cover)) :
    nativeRailAddresses a n N t (U.biUnion E) = U.biUnion (fun i => nativeRailAddresses a n N t (E i)) := by
  classical
  unfold nativeRailAddresses
  ext e
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_biUnion.mpr ⟨p,hp,he⟩⟩
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_biUnion.mpr ⟨i,hi,hp⟩,he⟩

/-- The projected fine mask adds at most one fixed-size box per
ordered mismatch. The bound survives projection and shared addresses. -/
theorem native_rail_tube_exception_card (a : Axis) (n : Side) (N : ℕ) (t : Cover)
    (r : ℕ) (b : Cover) (w v : List Axis) :
    ((nativeRailAddresses a n N t (railTubeLinks a r b w v)) \
      (nativeRailAddresses a n N t (railReferenceLinks a b w))).card ≤
      (railExceptionalIndices b w v).card*((2*(r+1)+1)^4*4) := by
  classical
  let H := nativeRailAddresses a n N t (railReferenceLinks a b w)
  let D := railExceptionalIndices b w v
  let box (i : Fin w.length) := railBoxLinks a (r+1) (railOccurrenceEdge b w i).1
  apply sparse_rail_cut_card D H _ (fun i => nativeRailAddresses a n N t (box i))
  · change nativeRailAddresses a n N t (railReferenceLinks a b w ∪ D.biUnion box) ⊆
      H ∪ D.biUnion (fun i => nativeRailAddresses a n N t (box i))
    rw [← native_rail_addresses_biUnion]
    simp only [nativeRailAddresses,Finset.union_biUnion,H]
    exact Finset.Subset.rfl
  · intro i _
    exact (native_rail_addresses_card_le a n N t _).trans (rail_box_links_card a (r+1) _)


/-- A reference link is matched exactly in the static frame. The
reference can spend several axial ticks in its source row before
taking the spatial step. -/
theorem held_rail_reference_chord_zero
    (b y : Site n) (path : Row a n → Walk)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (d : Flat a) (recorded : (y a).val < N+1)
    (hr : wilsonFineHistoryAddress (N := N) (y,d.val) d.property recorded ∈ R)
    (T : Walk) (axial : ∀ s ∈ T, s.dir = a)
    (atSource : stop b (path (drop a y)++T) = y)
    (atTarget : path (forward a (drop a y) d) = (path (drop a y)++T)++[posDir d.val])
    (c₁ : WilsonFineRouteColor R b (path (drop a y)) true)
    (c₂ : WilsonFineRouteColor R b (path (forward a (drop a y) d)) true)
    (z : PairedHistory N a n) :
    selectedHeldChord R (heldRailFrame b path)
      (wilsonFineHistoryAddress (y,d.val) d.property recorded) z = 0 := by
  let G := HeldShellForest.nativeHistoryLinks z.1 z.2
  have anchor :
      travel G b (path (forward a (drop a y) d)) = travel G b (path (drop a y))*G (y,d.val) := by
    rw [atTarget,travel_append,atSource,travel_append,native_travel_axial z _ _ axial,mul_one]
    simp [travel,Step.pos_read]
  have eq := held_rail_frame_chord b path _ hr z
  dsimp only [wilsonFineHistoryAddress] at eq
  rw [held_rail_anchor_reads_native b path noParent _ c₁ z,
    held_rail_anchor_reads_native b path noParent _ c₂ z] at eq
  have read := fine_history_spatial_read z (y,d.val) d.property recorded
  dsimp only [wilsonFineHistoryAddress] at read
  rw [← read] at eq
  change selectedHeldChord R (heldRailFrame b path) (⟨(y a).val,recorded⟩,drop a y,d) z =
    returnChord ((travel G b (path (drop a y))).1*(G (y,d.val)).1*
      (travel G b (path (forward a (drop a y) d))).1⁻¹)
      ((travel G b (path (drop a y))).2*(G (y,d.val)).2*
      (travel G b (path (forward a (drop a y) d))).2⁻¹) at eq
  change selectedHeldChord R (heldRailFrame b path) (⟨(y a).val,recorded⟩,drop a y,d) z = 0
  rw [eq,anchor]
  simp [returnChord]


set_option maxHeartbeats 850000 in
/-- Full fine action of the actual marked boxes on a return chart.
The time normalization is applied after charging every interaction on
the native cut. A short filled return pays for each exceptional link. -/
theorem native_rail_tube_action_physical_le
    (hn : 2 ≤ n.val) {β lambda : ℝ} (hβ : 1 ≤ β) (lambda0 : 0 < lambda) (m : ℕ)
    (r J : ℕ) (t c : Cover) (w v : List Axis)
    (b : Site n) (path : Row a n → Walk) :
    let H := nativeRailAddresses a n N t (railReferenceLinks a c w)
    let R := nativeRailAddresses a n N t (railTubeLinks a r c w v)
    let U := heldRailFrame (R := R) b path
    (∀ e : Tile a n, (Fin.last N,e) ∉ R) →
    (∀ e ∈ H, ∀ z, selectedHeldChord R U e z = 0) →
    (∀ e ∈ R \ H, ∃ (base : Site n) (word : Walk) (cells : List (Site n × Axis × Axis)),
      cells.length ≤ J ∧
      (∀ x ∈ cells, (x.1 a).val < N ∧ (x.1 a).val+1 < n.val) ∧
      (∀ G : Config SUtwo n, SUtwo.price (travel G base word) ≤
        (cells.length:ℝ)*(cells.map fun x => SUtwo.price (travel G x.1 (square x.2.1 x.2.2))).sum) ∧
      (∀ z, (selectedHeldChord R U e z)^2 ≤ 4*pairedRailLoopPrice base word z)) →
    (∫ z, |selectedShellLogAction β R U z| ∂wilsonStationaryPairPathLaw β N)/lambda^m ≤
      ((railExceptionalIndices c w v).card:ℝ)/lambda^m *
        ((((2*(r+1)+1)^4*4 : ℕ):ℝ)*(pinnedIncidentCapacity a:ℝ)*
          ((1024*(J:ℝ)^2+8)*wilsonVacuumLocalThermalConstant a)) := by
  intro H R U buffer matched loop
  have K0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  let C := 32*(J:ℝ)^2*wilsonVacuumLocalThermalConstant a
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have Um : Measurable U := held_rail_frame_measurable b path
  have thermal (e) (he : e ∈ R \ H) :
      β*(∫ z,(selectedHeldChord R U e z)^2 ∂wilsonStationaryPairPathLaw β N) ≤ C := by
    obtain ⟨base,word,cells,len,recorded,pay,read⟩ := loop e he
    have bound := selected_held_chord_thermal_of_return hn hβ R U Um e base word cells recorded pay read
    have n : (cells.length:ℝ) ≤ J := by exact_mod_cast len
    apply bound.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n 2) (by norm_num)) K0
  have sum := selected_held_cut_action_le_sparse_thermal hn hβ R H buffer U Um matched C C0 thermal
  have card := native_rail_tube_exception_card a n N t r c w v
  let D := railExceptionalIndices c w v
  let K := ((2*(r+1)+1)^4*4 : ℕ)
  have realCard : ((R \ H).card:ℝ) ≤ (D.card:ℝ)*(K:ℝ) := by
    exact_mod_cast card
  have price := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right realCard (by positivity : (0:ℝ) ≤ pinnedIncidentCapacity a))
    (by positivity : 0 ≤ 32*C+8*wilsonVacuumLocalThermalConstant a)
  refine (div_le_div_of_nonneg_right (sum.trans price) (pow_nonneg lambda0.le m)).trans_eq ?_
  dsimp [C,D,K]
  ring


open PisotSpec.TileChains PisotSpec.NoRealTrap in
/-- One Pisot refinement depth contracts every translated member of
a finite roster of short closed pairs. The choice of origin costs
nothing in the signed-chain norm. -/
theorem pisot_closed_rail_roster_contraction (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Axis → ℝ} (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (S : Finset (List Axis × List Axis)) (balanced : ∀ p ∈ S, ab p.1 = ab p.2)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ p ∈ S, ∀ c : Cover,
      nrm (infl sigma k (chain p.1 c-chain p.2 c)) ≤ ε*lambda^k := by
  classical
  have localSlow (p : List Axis × List Axis) (hp : p ∈ S) :
      ∃ k, ∀ m ≥ k, nrm (infl sigma m (chain p.1 0-chain p.2 0)) ≤ ε*lambda^m := by
    have h : bd (chain p.1 0-chain p.2 0) = 0 := by
      rw [bd_sub,bd_chain,bd_chain,balanced p hp,sub_self]
    exact every_closed_slow (by decide : 2 ≤ 4) pisot irr lengths _ h ε pos
  let K (p : List Axis × List Axis) := if h : p ∈ S then (localSlow p h).choose else 0
  refine ⟨S.sup K+1, Nat.succ_pos _,fun p hp c => ?_⟩
  have kp : (localSlow p hp).choose ≤ S.sup K+1 := by
    have h : K p ≤ S.sup K := Finset.le_sup hp
    have eq : K p = (localSlow p hp).choose := dif_pos hp
    rw [eq] at h
    exact h.trans (Nat.le_succ _)
  have translated : chain p.1 c-chain p.2 c = mon c • (chain p.1 0-chain p.2 0) := by
    simp only [smul_sub,mon_chain,add_zero]
  rw [translated,infl_smul,mu_mon]
  have cap := nrm_smul_le (mon ((sigma.mat^(S.sup K+1)).mulVec c))
    (infl sigma (S.sup K+1) (chain p.1 0-chain p.2 0))
  simp only [mon,wt_single,Int.cast_one,abs_one,one_mul] at cap
  exact cap.trans ((localSlow p hp).choose_spec _ kp)

/-- A block contraction on the signed-chain mass gives a geometric
bound at every depth, including incomplete final blocks. -/
theorem rail_block_decay (x : ℕ → ℝ) (k : ℕ) (pos : 0 < k)
    (step : ∀ m, x (m+k) ≤ (1/2:ℝ)*x m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, x m ≤ C*(1/2:ℝ)^(m/k) := by
  let C := ∑ r ∈ Finset.range k, max (x r) 0
  have C0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have small (r : ℕ) (hr : r < k) : x r ≤ C :=
    (le_max_left _ _).trans (Finset.single_le_sum (fun r _ => le_max_right (x r) 0)
      (Finset.mem_range.mpr hr))
  refine ⟨C,C0,fun m => ?_⟩
  have iter (r : ℕ) (hr : r < k) (j : ℕ) : x (r+j*k) ≤ C*(1/2:ℝ)^j := by
    induction j with
    | zero => simpa using small r hr
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,pow_succ]
      exact ((step (r+j*k)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq (by ring)
  have h := iter (m%k) (Nat.mod_lt _ pos) (m/k)
  rwa [Nat.mul_comm (m/k) k,Nat.mod_add_div] at h

end

end Foundations.Substitutions.WilsonTick
