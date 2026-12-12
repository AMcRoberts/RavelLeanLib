import Foundations.Substitutions.WilsonTick.FieldContinuumShellConditional
import Foundations.Substitutions.WilsonTick.ReturnRefinement
import Foundations.Substitutions.WilsonTick.FieldContinuumCollarSweep
import Foundations.Substitutions.WilsonTick.ReturnTraceThermal

/-! The based returns of a held shell as signed Wilson walks on an anchored
slice. The temporal transfer from that slice retains the specific link
occurrences of the original forest. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped Quaternion BigOperators Topology

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ} {R : Finset (PinnedLink N a n)}

local instance (R : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

namespace HeldShellForest

/-- The spatial read of the forest on an anchored slice. Temporal
movement of the original occurrences is charged separately. -/
def spatialPath (F : HeldShellForest R) (v : Row a n) : Walk :=
  if _h : F.depth v = 0 then []
  else F.spatialPath (F.parent v) ++
    [if F.forwardRead v then posDir (F.link v).2.2.val else negDir (F.link v).2.2.val]
termination_by F.depth v
decreasing_by exact F.parent_lt v _h

/-- Read the held addresses on a single reference slice. -/
def atSlice (P : WilsonSlicePair a n) :
    {v // wilsonShellInterior R v} → WilsonPairedLink :=
  fun v => (P.1 v.1.2,P.2 v.1.2)

theorem spatial_path_length_le_depth (F : HeldShellForest R) (v : Row a n) :
    (F.spatialPath v).length ≤ F.depth v := by
  induction h : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
      by_cases hv : F.depth v = 0
      · simp [spatialPath,hv]
      · have tail := ih _ (h ▸ F.parent_lt v hv) _ rfl
        rw [spatialPath,dif_neg hv,List.length_append,List.length_singleton]
        have parent := F.parent_lt v hv
        omega

/-- The spatial link field on the reference slice, treated as a
constant temporal lift. The construction copies only spatial data. -/
def anchoredLinks (P : WilsonSlicePair a n) : Links (Per n) WilsonPairedLink :=
  fun e => (chain a (fun _ => (P.1,1)) e, chain a (fun _ => (P.2,1)) e)

private theorem anchored_links_space (P : WilsonSlicePair a n) (t : Per n)
    (v : Row a n) (d : Flat a) :
    anchoredLinks P (plane a t v,d.val) = (P.1 (v,d),P.2 (v,d)) := by
  simp [anchoredLinks,chain_space]

/-- On an anchored slice the forest transport is exactly Wilson
travel, with its original signed parent occurrences. -/
theorem spatial_path_transport (F : HeldShellForest R) (P : WilsonSlicePair a n)
    (t : Per n) (v : Row a n) :
    let start := plane a t (F.rootVertex v)
    stop start (F.spatialPath v) = plane a t v ∧
      travel (anchoredLinks P) start (F.spatialPath v) = F.transport (atSlice P) v := by
  intro start
  induction hd : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hv : F.depth v = 0
    · simp [start, spatialPath, rootVertex, transport, hv, stop, travel]
    · have prev := ih _ (hd ▸ F.parent_lt v hv) (F.parent v) rfl
      have he := F.endpoints v hv
      have root : F.rootVertex v = F.rootVertex (F.parent v) := by rw [rootVertex,dif_neg hv]
      let e := (F.link v).2
      change (if F.forwardRead v then F.parent v = e.1 ∧ v = forward a e.1 e.2
        else F.parent v = forward a e.1 e.2 ∧ v = e.1) at he
      unfold start at *
      rw [root,spatialPath,dif_neg hv,stop_append,travel_append,prev.1,prev.2,transport_parent F _ v hv]
      cases hd : F.forwardRead v
      · simp only [hd,Bool.false_eq_true,if_false] at he ⊢
        have tail : plane a t (F.parent v) - step e.2.val = plane a t e.1 := by
          rw [he.1,← shift]
          abel
        have toV : plane a t (F.parent v) + (negDir e.2.val).vec = plane a t v := by
          rw [Step.vec_neg,← sub_eq_add_neg,tail,← he.2]
        constructor
        · exact toV
        · simp only [travel,Step.neg_read,mul_one,atSlice]
          change F.transport (atSlice P) (F.parent v) *
            (anchoredLinks P (plane a t (F.parent v) - step e.2.val,e.2.val))⁻¹ =
            F.transport (atSlice P) (F.parent v) * (P.1 e,P.2 e)⁻¹
          rw [tail,anchored_links_space]
      · simp only [hd,if_true] at he ⊢
        have toV : plane a t (F.parent v) + (posDir e.2.val).vec = plane a t v := by
          rw [Step.vec_pos,he.1,shift,he.2]
        constructor
        · exact toV
        · simp only [travel,Step.pos_read,mul_one,atSlice]
          change F.transport (atSlice P) (F.parent v) *
            anchoredLinks P (plane a t (F.parent v),e.2.val) =
            F.transport (atSlice P) (F.parent v) * (P.1 e,P.2 e)
          rw [he.1,anchored_links_space]

/-- The fundamental return of a held link consists of its two forest
paths and the link itself. -/
def spatialCycle (F : HeldShellForest R) (l : WilsonFreeHistoryLink N a n) : Walk :=
  (F.spatialPath l.2.1 ++ [posDir l.2.2.val]) ++ reverse (F.spatialPath (forward a l.2.1 l.2.2))

/-- The two rooted paths close the anchored Wilson walk. Its reading
is exactly the based return used by the shell charge. -/
theorem spatial_cycle_reads_based_link (F : HeldShellForest R) (P : WilsonSlicePair a n)
    (t : Per n) (l : {v // wilsonShellInterior R v})
    (sameRoot : F.rootVertex l.1.2.1 = F.rootVertex (forward a l.1.2.1 l.1.2.2)) :
    let b := plane a t (F.rootVertex l.1.2.1)
    stop b (F.spatialCycle l) = b ∧
      travel (anchoredLinks P) b (F.spatialCycle l) = F.basedLink (atSlice P) l := by
  intro b
  let e := l.1.2
  have p := F.spatial_path_transport P t e.1
  have q := F.spatial_path_transport P t (forward a e.1 e.2)
  simp only at p q
  rw [← sameRoot] at q
  have reach : stop b (F.spatialPath e.1 ++ [posDir e.2.val]) =
      stop b (F.spatialPath (forward a e.1 e.2)) := by
    rw [stop_append,p.1,q.1]
    simp [stop,shift]
  constructor
  · unfold spatialCycle
    rw [stop_append,reach,reverse_stop]
  · unfold spatialCycle
    rw [travel_append,reach,travel_reverse,travel_append,p.1,p.2,q.2]
    simp [e,travel,basedLink,atSlice,anchored_links_space]

end HeldShellForest

/-- Integer coordinates of an anchored spatial row, with time fixed
to zero. The origin of the chart is chosen below the held shell. -/
private def heldIntegerRow (b v : Row a n) : Cover :=
  fun d => if hd : d = a then 0 else ((v ⟨d,hd⟩-b ⟨d,hd⟩).val : ℤ)

private theorem heldIntegerRow_forward (b v : Row a n) (i : Flat a)
    (hn : 2 ≤ n.val) (nowrap : (v i-b i).val+1 < n.val) :
    heldIntegerRow b (forward a v i) = heldIntegerRow b v+step i.val := by
  funext d
  by_cases time : d = a
  · subst d
    simp [heldIntegerRow,step_apply,Ne.symm i.property]
  · simp only [heldIntegerRow,dif_neg time,Pi.add_apply]
    let j : Flat a := ⟨d,time⟩
    change ((forward a v i j-b j).val : ℤ) = ((v j-b j).val : ℤ)+step i.val d
    by_cases eq : j = i
    · have valOne : (1 : Per n).val = 1 := by
        rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
      have eqd : d = i.val := congrArg Subtype.val eq
      have he : forward a v i i - b i = (v i-b i)+1 := by
        simp [forward]
        abel
      rw [eq,step_apply,if_pos eqd]
      rw [he,ZMod.val_add_of_lt (by simpa only [valOne] using nowrap),valOne,Nat.cast_add, Nat.cast_one]
    · have neq : d ≠ i.val := fun h => eq (Subtype.ext h)
      simp [forward,step_apply,Pi.single_eq_of_ne eq,neq]

namespace HeldShellForest

private theorem spatial_path_integer_stop (F : HeldShellForest R) (b : Row a n)
    (hn : 2 ≤ n.val)
    (parents : ∀ v, F.depth v ≠ 0 →
      (((F.link v).2.1) (F.link v).2.2-b (F.link v).2.2).val+1 < n.val)
    (v : Row a n) :
    stop (heldIntegerRow b (F.rootVertex v)) (F.spatialPath v) = heldIntegerRow b v := by
  induction depth : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hv : F.depth v = 0
    · simp [spatialPath,rootVertex,hv,stop]
    · have prev := ih _ (depth ▸ F.parent_lt v hv) (F.parent v) rfl
      have root : F.rootVertex v = F.rootVertex (F.parent v) := by rw [rootVertex,dif_neg hv]
      let e := (F.link v).2
      have address := F.endpoints v hv
      change (if F.forwardRead v then F.parent v = e.1 ∧ v = forward a e.1 e.2
        else F.parent v = forward a e.1 e.2 ∧ v = e.1) at address
      have next := heldIntegerRow_forward b e.1 e.2 hn (parents v hv)
      rw [root,spatialPath,dif_neg hv,stop_append,prev]
      cases hs : F.forwardRead v
      · simp only [hs,Bool.false_eq_true,if_false] at address ⊢
        change heldIntegerRow b (F.parent v) + (-step e.2.val) = heldIntegerRow b v
        rw [address.1,next,address.2]
        abel
      · simp only [hs,if_true] at address ⊢
        change heldIntegerRow b (F.parent v)+step e.2.val = heldIntegerRow b v
        rw [address.1,address.2,next]

/-- A held forest cycle in a nonwrapping chart closes on the integer
cover. The path may be longer than the period. -/
theorem spatial_cycle_zero_displacement_of_chart (F : HeldShellForest R) (b : Row a n)
    (hn : 2 ≤ n.val)
    (parents : ∀ v, F.depth v ≠ 0 →
      (((F.link v).2.1) (F.link v).2.2-b (F.link v).2.2).val+1 < n.val)
    (l : WilsonFreeHistoryLink N a n)
    (sameRoot : F.rootVertex l.2.1 = F.rootVertex (forward a l.2.1 l.2.2))
    (nowrap : (l.2.1 l.2.2-b l.2.2).val+1 < n.val) :
    ∀ d, signedAxisDisplacement (F.spatialCycle l) d = 0 := by
  let base := heldIntegerRow b (F.rootVertex l.2.1)
  have p : stop base (F.spatialPath l.2.1) = heldIntegerRow b l.2.1 :=
    F.spatial_path_integer_stop b hn parents _
  have q : stop base (F.spatialPath (forward a l.2.1 l.2.2)) =
      heldIntegerRow b (forward a l.2.1 l.2.2) := by
    dsimp only [base]
    rw [sameRoot]
    exact F.spatial_path_integer_stop b hn parents _
  have close : stop base (F.spatialCycle l) = base := by
    unfold spatialCycle
    rw [stop_append,stop_append,p]
    have next : stop (heldIntegerRow b l.2.1) [posDir l.2.2.val] =
        heldIntegerRow b (forward a l.2.1 l.2.2) := by
      rw [heldIntegerRow_forward b _ _ hn nowrap]
      rfl
    rw [next,← q,reverse_stop]
  intro d
  have e := congrFun close d
  rw [cover_signed_stop] at e
  omega

end HeldShellForest

private def pairedChord (x y : WilsonPairedLink) : ℝ :=
  returnChord x.1 y.1 + returnChord x.2 y.2

private theorem returnChord_nonneg (x y : SUtwo.El) : 0 ≤ returnChord x y :=
  norm_nonneg _

private theorem returnChord_mul (a b c d : SUtwo.El) :
    returnChord (a*b) (c*d) ≤ returnChord a c + returnChord b d := by
  have h := returnChord_triangle (a*b) (c*b) (c*d)
  rwa [returnChord_right,returnChord_left] at h

private theorem pairedChord_mul (a b c d : WilsonPairedLink) :
    pairedChord (a*b) (c*d) ≤ pairedChord a c + pairedChord b d := by
  have p := returnChord_mul a.1 b.1 c.1 d.1
  have q := returnChord_mul a.2 b.2 c.2 d.2
  unfold pairedChord
  change returnChord (a.1*b.1) (c.1*d.1) + returnChord (a.2*b.2) (c.2*d.2) ≤ _
  linarith only [p,q]

private theorem pairedChord_inv (a b : WilsonPairedLink) : pairedChord a⁻¹ b⁻¹ = pairedChord a b := by
  unfold pairedChord
  change returnChord a.1⁻¹ b.1⁻¹ + returnChord a.2⁻¹ b.2⁻¹ = _
  rw [returnChord_inv,returnChord_inv]

namespace HeldShellForest

/-- Charge each actual parent occurrence on the forest path once. -/
def pathCharge (F : HeldShellForest R) (c : WilsonFreeHistoryLink N a n → ℝ) (v : Row a n) : ℝ :=
  if _h : F.depth v = 0 then 0
  else F.pathCharge c (F.parent v) + c (F.link v)
termination_by F.depth v
decreasing_by exact F.parent_lt v _h

private theorem transport_chord_le_path_charge (F : HeldShellForest R)
    (c : WilsonFreeHistoryLink N a n → ℝ) (x y : {v // wilsonShellInterior R v} → WilsonPairedLink)
    (bound : ∀ v, pairedChord (x v) (y v) ≤ c v.1) (u : Row a n) :
    pairedChord (F.transport x u) (F.transport y u) ≤ F.pathCharge c u := by
  induction h : F.depth u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    by_cases hz : F.depth u = 0
    · rw [transport,dif_pos hz,transport,dif_pos hz,pathCharge,dif_pos hz]
      simp [pairedChord,returnChord]
    · have hold := ih _ (h ▸ F.parent_lt u hz) _ rfl
      rw [transport_parent F x u hz,transport_parent F y u hz,pathCharge,dif_neg hz]
      refine (pairedChord_mul _ _ _ _).trans (add_le_add hold ?_)
      split
      · exact bound _
      · rw [pairedChord_inv]
        exact bound _

/-- Moving the tree reads to an anchored slice costs their individual
temporal changes. The closing link retains its own time occurrence. -/
theorem based_return_chord_le_anchor_charge (F : HeldShellForest R)
    (c : WilsonFreeHistoryLink N a n → ℝ) (x y : {v // wilsonShellInterior R v} → WilsonPairedLink)
    (bound : ∀ v, pairedChord (x v) (y v) ≤ c v.1) (v : {v // wilsonShellInterior R v}) :
    returnChord (F.basedLink x v).1 (F.basedLink x v).2 ≤
      returnChord (F.basedLink y v).1 (F.basedLink y v).2 +
        (F.pathCharge c v.1.2.1 + c v.1 + F.pathCharge c (forward a v.1.2.1 v.1.2.2)) := by
  let l := v.1.2.1
  let r := forward a l v.1.2.2
  have a := F.transport_chord_le_path_charge c x y bound l
  have b := F.transport_chord_le_path_charge c x y bound r
  have h := pairedChord_mul (F.transport x l * x v) (F.transport x r)⁻¹
    (F.transport y l * y v) (F.transport y r)⁻¹
  rw [pairedChord_inv] at h
  have t := h.trans (add_le_add ((pairedChord_mul _ _ _ _).trans (add_le_add a (bound v))) b)
  change pairedChord (F.basedLink x v) (F.basedLink y v) ≤ _ at t
  have p := returnChord_triangle (F.basedLink x v).1 (F.basedLink y v).1 (F.basedLink x v).2
  have q := returnChord_triangle (F.basedLink y v).1 (F.basedLink y v).2 (F.basedLink x v).2
  rw [returnChord_symm (F.basedLink y v).2 (F.basedLink x v).2] at q
  unfold pairedChord at t
  linarith only [t,p,q]

private theorem travel_pair_projections (U : Links (Per n) WilsonPairedLink) (b : Site n) (w : Walk) :
    travel U b w = (travel (fun e => (U e).1) b w,travel (fun e => (U e).2) b w) := by
  induction w generalizing b with
  | nil => rfl
  | cons d w ih =>
    simp only [travel,ih]
    unfold Step.read
    split <;> rfl

def spatialFillingCells (F : HeldShellForest R) (v : WilsonFreeHistoryLink N a n) :
    List (Walk × Step × Step) :=
  (signed_return_filling_squared_budget (R := Per n) (F.spatialCycle v)).choose

/-- A fundamental cycle on the anchored slice is paid by ordinary
plaquette receipts on the two sheets and the mismatch of the
four oriented winding powers. -/
theorem spatial_cycle_filling_bound (F : HeldShellForest R) (P : WilsonSlicePair a n)
    (t : Per n) (v : {v // wilsonShellInterior R v})
    (sameRoot : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2)) :
    let b := plane a t (F.rootVertex v.1.2.1)
    let w := F.spatialCycle v
    let U := fun e => (anchoredLinks P e).1
    let V := fun e => (anchoredLinks P e).2
    let cells := F.spatialFillingCells v
    cells.length ≤ w.length^2 ∧
      returnChord (F.basedLink (atSlice P) v).1 (F.basedLink (atSlice P) v).2 ≤
        returnChord (travel U b (signedReturnNormalWord w)) (travel V b (signedReturnNormalWord w)) +
        Real.sqrt (2*(cells.length:ℝ)*(cells.map (fun c =>
          SUtwo.price (travel U (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
            (square c.2.1.dir c.2.2.dir)))).sum) +
        Real.sqrt (2*(cells.length:ℝ)*(cells.map (fun c =>
          SUtwo.price (travel V (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
            (square c.2.1.dir c.2.2.dir)))).sum) := by
  intro b w U V cells
  have spec := (signed_return_filling_squared_budget (R := Per n) w).choose_spec
  change cells.length ≤ w.length^2 ∧ _ at spec
  obtain ⟨len,fill⟩ := spec
  change ∀ (Z : Links (Per n) SUtwo.El) (x : Site n),
    returnChord (travel Z x w) (travel Z x (signedReturnNormalWord w))^2 ≤
      2*(cells.length:ℝ)*(cells.map (fun c =>
        SUtwo.price (travel Z (signedPlaquetteCorner (stop x c.1) c.2.1 c.2.2)
          (square c.2.1.dir c.2.2.dir)))).sum at fill
  refine ⟨len,?_⟩
  have eq := (F.spatial_cycle_reads_based_link P t v sameRoot).2
  change travel (anchoredLinks P) b w = _ at eq
  rw [travel_pair_projections] at eq
  have p := congrArg Prod.fst eq
  have q := congrArg Prod.snd eq
  change travel U b w = _ at p
  change travel V b w = _ at q
  rw [← p,← q]
  have nonneg (Z : Links (Per n) SUtwo.El) :
      0 ≤ (cells.map (fun c => SUtwo.price (travel Z
        (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2) (square c.2.1.dir c.2.2.dir)))).sum := by
    apply List.sum_nonneg
    intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact (SUtwo.price_range _).1
  have hU := (Real.le_sqrt (returnChord_nonneg _ _)
    (mul_nonneg (by positivity) (nonneg U))).mpr (fill U b)
  have hV := (Real.le_sqrt (returnChord_nonneg _ _)
    (mul_nonneg (by positivity) (nonneg V))).mpr (fill V b)
  have h := returnChord_triangle (travel U b w) (travel U b (signedReturnNormalWord w)) (travel V b w)
  have j := returnChord_triangle (travel U b (signedReturnNormalWord w))
    (travel V b (signedReturnNormalWord w)) (travel V b w)
  rw [returnChord_symm (travel V b (signedReturnNormalWord w)) (travel V b w)] at j
  linarith only [h,j,hU,hV]

end HeldShellForest

private theorem return_chord_eq_sqrt_price (U V : SUtwo.El) :
    returnChord U V = Real.sqrt (2*SUtwo.price (U*V⁻¹)) := by
  have h := return_chord_identity_sq (U*V⁻¹)
  rw [show returnChord (U*V⁻¹) 1 = returnChord U V by
    simpa only [mul_inv_cancel] using returnChord_right V⁻¹ U V] at h
  rw [← h,Real.sqrt_sq (returnChord_nonneg _ _)]

private theorem return_chord_le_step_sum (X : ℕ → SUtwo.El) (m : ℕ) :
    returnChord (X m) (X 0) ≤ ∑ j ∈ Finset.range m, returnChord (X (j+1)) (X j) := by
  induction m with
  | zero => simp [returnChord]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (returnChord_triangle (X (m+1)) (X m) (X 0)).trans
      (by rw [add_comm]; exact add_le_add ih le_rfl)

/-- Each temporal displacement of a held link is paid by the
square-root prices of the actual connecting plaquettes of both
histories. This sum uses the shortest interval, with no whole-slab
cardinality factor. -/
def heldTemporalPlaquetteCharge (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (v : PinnedLink N a n) : ℝ :=
  let m := s.val - v.1.val + (v.1.val - s.val)
  let X := fun k => pinnedHistoryLink p q (pinnedTemporalPath s v.1 k,v.2)
  ∑ j ∈ Finset.range m,
    (Real.sqrt (2*SUtwo.price ((X (j+1)).1*(X j).1⁻¹)) +
    Real.sqrt (2*SUtwo.price ((X (j+1)).2*(X j).2⁻¹)))

theorem held_link_from_anchor_le_temporal_plaquettes
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (v : PinnedLink N a n) :
    pairedChord (pinnedHistoryLink p q v) (pinnedHistoryLink p q (s,v.2)) ≤
      heldTemporalPlaquetteCharge p q s v := by
  let m := s.val - v.1.val + (v.1.val - s.val)
  let X := fun k => pinnedHistoryLink p q (pinnedTemporalPath s v.1 k,v.2)
  have h₀ : X 0 = pinnedHistoryLink p q (s,v.2) := by
    unfold X
    rw [pinned_temporal_path_zero]
  have hm : X m = pinnedHistoryLink p q v := by
    unfold X m
    rw [pinned_temporal_path_length]
  unfold heldTemporalPlaquetteCharge
  change _ ≤ ∑ j ∈ Finset.range m,
    (Real.sqrt (2*SUtwo.price ((X (j+1)).1*(X j).1⁻¹)) +
      Real.sqrt (2*SUtwo.price ((X (j+1)).2*(X j).2⁻¹)))
  rw [← hm,← h₀]
  unfold pairedChord
  rw [Finset.sum_add_distrib]
  simp_rw [← return_chord_eq_sqrt_price]
  exact add_le_add (return_chord_le_step_sum (fun k => (X k).1) m)
    (return_chord_le_step_sum (fun k => (X k).2) m)


namespace HeldShellForest

/-- The cycle of an actual held member is paid by temporal plaquettes
on its two forest paths, ordinary spatial plaquettes at the chosen
slice, and the genuine torus winding that remains. The same receipt
list is used on both sheets. -/
theorem based_link_filling_on_history (F : HeldShellForest R)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (v : {v // wilsonShellInterior R v})
    (sameRoot : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2)) :
    let x := fun z : {v // wilsonShellInterior R v} =>
      pinnedHistoryLink p q (z.1.1.succ,z.1.2)
    let P := Fin.cons (α := fun _ => WilsonSlicePair a n) p q s
    let b := plane a 0 (F.rootVertex v.1.2.1)
    let w := F.spatialCycle v
    let U := fun e => (anchoredLinks P e).1
    let V := fun e => (anchoredLinks P e).2
    let rail := fun l : WilsonFreeHistoryLink N a n => heldTemporalPlaquetteCharge p q s (l.1.succ,l.2)
    let cells := F.spatialFillingCells v
    cells.length ≤ w.length^2 ∧
      (∀ d, (n.val : ℤ) ∣ signedAxisDisplacement w d) ∧
      returnChord (F.basedLink x v).1 (F.basedLink x v).2 ≤
        returnChord (travel U b (signedReturnNormalWord w)) (travel V b (signedReturnNormalWord w)) +
        Real.sqrt (2*(cells.length:ℝ)*(cells.map (fun c =>
          SUtwo.price (travel U (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
            (square c.2.1.dir c.2.2.dir)))).sum) +
        Real.sqrt (2*(cells.length:ℝ)*(cells.map (fun c =>
          SUtwo.price (travel V (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
            (square c.2.1.dir c.2.2.dir)))).sum) +
        (F.pathCharge rail v.1.2.1 + rail v.1 +
          F.pathCharge rail (forward a v.1.2.1 v.1.2.2)) := by
  intro x P b w U V rail cells
  obtain ⟨len,fill⟩ := F.spatial_cycle_filling_bound P 0 v sameRoot
  refine ⟨len, signed_return_closed_winding b w
    (F.spatial_cycle_reads_based_link P 0 v sameRoot).1,?_⟩
  have bound (z : {v // wilsonShellInterior R v}) : pairedChord (x z) (atSlice P z) ≤ rail z.1 :=
    held_link_from_anchor_le_temporal_plaquettes p q s (z.1.1.succ,z.1.2)
  have move := F.based_return_chord_le_anchor_charge rail x (atSlice P) bound v
  exact move.trans (add_le_add fill le_rfl)

end HeldShellForest


/-- The anchored plaquette and winding contribution for a specific
fundamental cycle. All addresses and multiplicities are chosen from
the word before either history is read. -/
def HeldShellForest.spatialFillingCharge (F : HeldShellForest R) (P : WilsonSlicePair a n)
    (t : Per n) (v : WilsonFreeHistoryLink N a n) : ℝ :=
  let b := plane a t (F.rootVertex v.2.1)
  let w := F.spatialCycle v
  let U := fun e => (HeldShellForest.anchoredLinks P e).1
  let V := fun e => (HeldShellForest.anchoredLinks P e).2
  let cells := F.spatialFillingCells v
  let price := fun (Z : Links (Per n) SUtwo.El) c =>
    SUtwo.price (travel Z (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
      (square c.2.1.dir c.2.2.dir))
  returnChord (travel U b (signedReturnNormalWord w)) (travel V b (signedReturnNormalWord w)) +
    Real.sqrt (2*(cells.length:ℝ)*(cells.map (price U)).sum) +
    Real.sqrt (2*(cells.length:ℝ)*(cells.map (price V)).sum)

/-- All Wilson plaquette and winding data that pay a held member.
The temporal charge preserves the original time of every forest link. -/
def HeldShellForest.memberFillingCharge (F : HeldShellForest R)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (s : Fin (N+1))
    (v : WilsonFreeHistoryLink N a n) : ℝ :=
  let P := Fin.cons (α := fun _ => WilsonSlicePair a n) p q s
  let rail := fun l : WilsonFreeHistoryLink N a n => heldTemporalPlaquetteCharge p q s (l.1.succ,l.2)
  F.spatialFillingCharge P 0 v + (F.pathCharge rail v.2.1 + rail v +
    F.pathCharge rail (forward a v.2.1 v.2.2))

/-- The actual held-cycle bill is bounded by the combined ordinary
spatial plaquette prices, temporal plaquette prices, and winding
mismatch. The sum is over straddling interactions without merging
repeated member occurrences. -/
theorem held_shell_cycle_bill_le_filling {β : ℝ} (hβ : 0 ≤ β)
    (F : HeldShellForest R) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1))
    (root : ∀ l : WilsonFreeHistoryLink N a n, (l.1.succ,l.2) ∈ pinnedHeldCollar R →
      F.rootVertex l.2.1 = F.rootVertex (forward a l.2.1 l.2.2)) :
    let x := fun z : {v // wilsonShellInterior R v} => pinnedHistoryLink p q (z.1.1.succ,z.1.2)
    heldShellBasedReturnBill β R F x ≤
      4*pinnedContourMemberSum R (fun v => Fin.cases (fun _ => 0)
        (fun j e => if (j.succ,e) ∈ R then β*F.memberFillingCharge p q s (j,e) else 0) v.1 v.2) := by
  classical
  intro x
  unfold heldShellBasedReturnBill
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pinned_contour_member_sum_le
  intro k hk v hv
  rcases v with ⟨t,e⟩
  induction t using Fin.cases with
  | zero => exact le_rfl
  | succ j =>
    by_cases h : (j.succ,e) ∈ R
    · have hh : wilsonShellInterior R (j,e) := h
      have hr := root (j,e) (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨k,hk,hv⟩,h⟩)
      have pay := (F.based_link_filling_on_history p q s ⟨(j,e),hh⟩ hr).2.2
      simp only [Fin.cases_succ,h,if_true]
      exact mul_le_mul_of_nonneg_left pay hβ
    · simp [h]


private def spatialSliceLinks (X : Leaf SUtwo a n) : Config SUtwo n :=
  chain a (fun _ => (X,1))


private theorem spatial_slice_links_repaint (X : Leaf SUtwo a n) (t : Thread SUtwo a n) :
    spatialSliceLinks (repaint a X t) =
      Lattice.gauge (fun x => t (drop a x)) (spatialSliceLinks X) := by
  funext e
  rcases e with ⟨x,i⟩
  by_cases h : i = a
  · subst i
    have eq (v : Row a n) (s : Per n) :
        spatialSliceLinks (repaint a X t) (plane a s v,a) =
          Lattice.gauge (fun x => t (drop a x)) (spatialSliceLinks X) (plane a s v,a) := by
      simp only [Lattice.gauge, lift_time, spatialSliceLinks, chain_time,dropped,Pi.one_apply,
        mul_one,mul_inv_cancel]
    simpa only [plane_from] using eq (drop a x) (x a)
  · let d : Flat a := ⟨i,h⟩
    have eq (v : Row a n) (s : Per n) :
        spatialSliceLinks (repaint a X t) (plane a s v,d.val) =
          Lattice.gauge (fun x => t (drop a x)) (spatialSliceLinks X) (plane a s v,d.val) := by
      simp only [Lattice.gauge, Slice.shift (p := d), spatialSliceLinks, chain_space,dropped,repaint]
    simpa only [plane_from] using eq (drop a x) (x a)

private theorem constant_spatial_slice_links (g : Flat a → SUtwo.El) (x : Site n) (i : Axis) :
    spatialSliceLinks (n := n) (fun e => g e.2) (x,i) = if h : i = a then 1 else g ⟨i,h⟩ := by
  by_cases h : i = a <;> simp [h,spatialSliceLinks,chain]

private theorem native_winding_walk_closed (x : Site n) (i : Axis) :
    stop x (List.replicate n.val (posDir i)) = x := by
  have h (k : ℕ) (y : Site n) :
      stop y (List.replicate k (posDir i)) = y + k • step i := by
    induction k generalizing y with
    | zero => simp [stop]
    | succ k ih =>
      rw [List.replicate_succ,stop,Step.vec_pos,ih,succ_nsmul]
      abel
  rw [h]
  funext j
  simp [Pi.add_apply,nsmul_eq_mul]

private theorem constant_spatial_winding_read (g : Flat a → SUtwo.El) (x : Site n)
    (d : Flat a) (k : ℕ) :
    travel (spatialSliceLinks (n := n) (fun e => g e.2)) x
      (List.replicate k (posDir d.val)) = (g d)^k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp [travel,ih,constant_spatial_slice_links,d.property,pow_succ']

/-- Contractible receipts miss a native separating cut even in an arbitrary
periodic frame. The two leaves are flat, but the winding phase remains
charged by the full temporal cut, independently of its chosen collar. -/
theorem flat_winding_separates_full_thermal_cut
    (d : Flat a) (g : SUtwo.El) (wind : g^n.val ≠ 1)
    {β : ℝ} (βpos : 0 < β) :
    ∃ X W : Leaf SUtwo a n,
      (∀ x i j, travel (spatialSliceLinks X) x (square i j) = 1 ∧
        travel (spatialSliceLinks W) x (square i j) = 1) ∧
      ∀ (C : Finset (Tile a n)) (tx tw : Thread SUtwo a n),
        0 < thermalReturnCutCost β C (repaint a X tx) (repaint a W tw)
          (repaint a X tx) (repaint a W tw) := by
  classical
  let f (i : Flat a) := if i = d then g else 1
  let X : Leaf SUtwo a n := fun e => f e.2
  let W : Leaf SUtwo a n := fun _ => 1
  have flat (u : Flat a → SUtwo.El) (comm : ∀ i j, u i*u j = u j*u i)
      (x : Site n) (i j : Axis) :
      travel (spatialSliceLinks (n := n) (fun e => u e.2)) x (square i j) = 1 := by
    rw [square_val]
    simp only [constant_spatial_slice_links]
    by_cases hi : i = a
    · simp [hi]
    by_cases hj : j = a
    · simp [hj]
    rw [dif_neg hi,dif_neg hj,comm]
    group
  refine ⟨X,W,fun x i j => ⟨flat f (fun i j => by
      dsimp [f]; split_ifs <;> simp) x i j,flat (fun _ => 1) (by simp) x i j⟩,?_⟩
  intro C tx tw
  have diff : repaint a X tx ≠ repaint a W tw := by
    intro eq
    let p := List.replicate n.val (posDir d.val)
    have e := congrArg (fun Z : Leaf SUtwo a n => travel (spatialSliceLinks Z) 0 p) eq
    rw [spatial_slice_links_repaint,spatial_slice_links_repaint,travel_gauge,travel_gauge,
      native_winding_walk_closed] at e
    have one : travel (spatialSliceLinks W) 0 p = 1 := by
      change travel (spatialSliceLinks (fun _ => 1)) 0
        (List.replicate n.val (posDir d.val)) = 1
      rw [constant_spatial_winding_read (fun _ => 1)]
      simp
    have read : travel (spatialSliceLinks X) 0 p = g^n.val := by
      change travel (spatialSliceLinks (fun e => f e.2)) 0
        (List.replicate n.val (posDir d.val)) = _
      rw [constant_spatial_winding_read]
      simp [f]
    rw [read,one,mul_one,mul_inv_cancel] at e
    apply wind
    calc
      g^n.val = (tx (drop a (0 : Site n)))⁻¹ *
          (tx (drop a (0 : Site n)) * g^n.val * (tx (drop a (0 : Site n)))⁻¹) *
          tx (drop a (0 : Site n)) := by group
      _ = 1 := by
        change tx (drop a (0 : Site n)) * g^n.val * (tx (drop a (0 : Site n)))⁻¹ = 1 at e
        rw [e]
        group
  rw [thermal_return_cut_cost_repeated βpos.le]
  obtain ⟨v,hv⟩ := Function.ne_iff.mp diff
  have hl : (Orient.lift (repaint a X tx v) : ℍ[ℝ]) ≠ Orient.lift (repaint a W tw v) := by
    intro h
    exact hv (Orient.lift_inj h)
  have pos : 0 < ‖(Orient.lift (repaint a X tx v) : ℍ[ℝ]) -
      Orient.lift (repaint a W tw v)‖^2 := by
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hl)) _
  unfold thermalCollarDistance
  refine mul_pos βpos (pos.trans_le ?_)
  exact Finset.single_le_sum (f := fun e : Tile a n =>
    ‖(Orient.lift (repaint a X tx e) : ℍ[ℝ]) - Orient.lift (repaint a W tw e)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ v)




/-- The central negative identity realizes the winding discrepancy on
every odd side, including the three-site cutoff. -/
theorem exists_nontrivial_winding_on_odd_side (odd : Odd n.val) :
    ∃ g : SUtwo.El, g^n.val ≠ 1 := by
  let q : Bridge.S3 := ⟨(-1 : ℍ[ℝ]),by
    rw [Metric.mem_sphere,dist_zero_right,norm_neg,norm_one]⟩
  let g := Bridge.Φ q
  have h (k : ℕ) : (Orient.lift (g^k) : ℍ[ℝ]) = (-1)^k := by
    induction k with
    | zero => simp [Orient.lift_one]
    | succ k ih =>
      rw [pow_succ,Orient.lift_mul,ih,pow_succ]
      simp [g,q,Orient.lift_Φ]
  refine ⟨g,?_⟩
  intro eq
  have e := h n.val
  rw [eq,Orient.lift_one,odd.neg_one_pow] at e
  exact (by norm_num : (1 : ℝ) ≠ -1) (congrArg (fun x : ℍ[ℝ] => x.re) e)

/-- A vertex frame is read three times as a source and three times as
a target when all spatial members of the native cut are covered. -/
theorem wilson_cut_endpoint_frame_multiplicity (J : Row a n → ℝ) :
    (∑ e : Tile a n, (J e.1 + J (forward a e.1 e.2))) =
      6 * ∑ x,J x := by
  classical
  have shifted (d : Flat a) : (∑ x : Row a n,J (forward a x d)) = ∑ x,J x := by
    exact Equiv.sum_comp (Equiv.addRight (Pi.single d 1 : Row a n)) J
  have ends : (∑ e : Tile a n,J (forward a e.1 e.2)) =
      3 * ∑ x,J x := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [shifted,Finset.sum_const,Finset.card_univ,card_flat,nsmul_eq_mul,Nat.cast_ofNat]
  have starts : (∑ e : Tile a n,J e.1) = 3 * ∑ x,J x := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,card_flat,nsmul_eq_mul,Nat.cast_ofNat,
      ← Finset.mul_sum]
  rw [Finset.sum_add_distrib,starts,ends]
  ring

/-- Every member of the native thermal cut has an ordered return charge
in the same source frame. The charge includes primitive windings and
both endpoint frame differences. The exterior is included at its
original link addresses. -/
theorem wilson_full_thermal_cut_ordered_returns (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      (∀ e, (cells e).length ≤ returnReceiptCap (returnChartLength b e.1 + 1)) ∧
      ∀ (β : ℝ) (_ : 0 ≤ β) (C : Finset (Tile a n)) (X W Y Z : Leaf SUtwo a n),
        let U := spatialSliceLinks X
        let V := spatialSliceLinks W
        let U' := spatialSliceLinks Y
        let V' := spatialSliceLinks Z
        let t := orderedReturnFrame b U V
        let s := orderedReturnFrame b U' V'
        let T : Thread SUtwo a n := fun v => t (plane a 0 v)
        thermalReturnCutCost β C (repaint a X T) W (repaint a Y T) Z ≤
          β/2 * ((∑ e : Tile a n,
            let l : Edge (Site n) := (plane a 0 e.1,e.2.val)
            (returnLinkBudget b cells U V l)^2 + 3*(returnLinkBudget b cells U' V' l)^2) +
              18 * ∑ v : Row a n, (returnChord (t (plane a 0 v)) (s (plane a 0 v)))^2) := by
  obtain ⟨cells,cap,pay⟩ := ordered_return_synchronizes_cut b
  refine ⟨cells,cap,?_⟩
  intro β β0 C X W Y Z U V U' V' t s T
  let src (e : Tile a n) := returnLinkBudget b cells U V (plane a 0 e.1,e.2.val)
  let dst (e : Tile a n) := returnLinkBudget b cells U' V' (plane a 0 e.1,e.2.val) +
      returnChord (t (plane a 0 e.1)) (s (plane a 0 e.1)) +
      returnChord (t (plane a 0 (forward a e.1 e.2))) (s (plane a 0 (forward a e.1 e.2)))
  have wire (A : Leaf SUtwo a n) (e : Tile a n) :
      Lattice.gauge t (spatialSliceLinks A) (plane a 0 e.1,e.2.val) = repaint a A T e := by
    rcases e with ⟨v,d⟩
    simp [T,spatialSliceLinks,repaint,Lattice.gauge,Slice.shift]
  have read (A : Leaf SUtwo a n) (e : Tile a n) :
      spatialSliceLinks A (plane a 0 e.1,e.2.val) = A e := by
    rcases e with ⟨v,d⟩
    exact chain_space _ _ _ _ _
  have near (e : Tile a n) : returnChord (repaint a X T e) (W e) ≤ src e := by
    let l : Edge (Site n) := (plane a 0 e.1,e.2.val)
    have h := pay U V U V l
    change returnChord (Lattice.gauge t U l) (V l) ≤
      src e + returnChord (t l.1) (t l.1) + returnChord (t (l.1+step l.2)) (t (l.1+step l.2)) at h
    have v : V l = W e := read W e
    have u : Lattice.gauge t U l = repaint a X T e := wire X e
    rw [u,v] at h
    simpa only [returnChord,sub_self,norm_zero,add_zero] using h
  have far (e : Tile a n) : returnChord (repaint a Y T e) (Z e) ≤ dst e := by
    let l : Edge (Site n) := (plane a 0 e.1,e.2.val)
    have h := pay U V U' V' l
    change returnChord (Lattice.gauge t U' l) (V' l) ≤
      returnLinkBudget b cells U' V' l + returnChord (t l.1) (s l.1) +
        returnChord (t (l.1+step l.2)) (s (l.1+step l.2)) at h
    have v : V' l = Z e := read Z e
    have u : Lattice.gauge t U' l = repaint a Y T e := wire Y e
    have next : l.1+step l.2 = plane a 0 (forward a e.1 e.2) := Slice.shift _ _ _ _
    rw [u,v,next] at h
    exact h
  have tmp := thermal_return_cut_cost_le_support β0 C Finset.univ (repaint a X T) W (repaint a Y T) Z
    (fun e _ ne => (ne (Finset.mem_univ e)).elim)
  rw [Finset.union_eq_right.mpr (Finset.subset_univ C)] at tmp
  refine tmp.trans ?_
  have algebra :
      (thermalCollarDistance β Finset.univ (repaint a X T) W +
        thermalCollarDistance β Finset.univ (repaint a Y T) Z)/2 =
        β/2 * ∑ e : Tile a n,
          ((returnChord (repaint a X T e) (W e))^2 + (returnChord (repaint a Y T e) (Z e))^2) := by
    unfold thermalCollarDistance returnChord
    rw [Finset.sum_add_distrib]
    ring
  rw [algebra]
  let L (e : Tile a n) := returnLinkBudget b cells U' V' (plane a 0 e.1,e.2.val)
  let J (v : Row a n) := (returnChord (t (plane a 0 v)) (s (plane a 0 v)))^2
  change _ ≤ β/2 * ((∑ e : Tile a n, ((src e)^2+3*(L e)^2)) + 18*∑ v,J v)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ e : Tile a n, ((src e)^2+(dst e)^2) := by
      refine Finset.sum_le_sum fun e _ => ?_
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (near e) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (far e) 2)
    _ ≤ ∑ e : Tile a n, ((src e)^2+3*(L e)^2+3*(J e.1+J (forward a e.1 e.2))) := by
      apply Finset.sum_le_sum
      intro e _
      let v := returnChord (t (plane a 0 e.1)) (s (plane a 0 e.1))
      let w := returnChord (t (plane a 0 (forward a e.1 e.2)))
        (s (plane a 0 (forward a e.1 e.2)))
      change (src e)^2+(L e+v+w)^2 ≤ _+3*(v^2+w^2)
      nlinarith only [sq_nonneg (L e-v),sq_nonneg (L e-w),sq_nonneg (v-w)]
    _ = _ := by
      rw [Finset.sum_add_distrib (f := fun e : Tile a n => (src e)^2+3*(L e)^2),
        ← Finset.mul_sum,wilson_cut_endpoint_frame_multiplicity]
      ring


/-- A stencil shell that stays inside one lifted spatial chart has
ordinary plaquette receipts at every straddling member address. The
same chart covers both the inside and the exterior. -/
theorem wilson_stencil_shell_member_plaquette_budget
    (i : Fin (N+1)) (S : Finset (Tile a n)) (anchor : Row a n) (R r : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox anchor R e.1) (room : i.val+r < N)
    (thin : 2*(R+r+1)+1 < n.val) :
    ∃ b : Site n, ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      (∀ e, (cells e).length ≤ returnReceiptCap (returnChartLength b e.1 + 1)) ∧
      ∀ k ∈ pinnedCutInteractions (pinnedStencilShell i S r),
        ∀ v ∈ pinnedInteractionSupport k,
          let e : Edge (Site n) := (plane a 0 v.2.1,v.2.2.val)
          (cells e).length ≤ returnReceiptCap (8*(R+r+1)+1) ∧
          ∀ U V : Config SUtwo n,
          ‖(Orient.lift (Lattice.gauge (orderedReturnFrame b U V) U e) : ℍ[ℝ]) -
            Orient.lift (V e)‖^2 ≤
            4 * ((cells e).length : ℝ) * ∑ h : Fin (cells e).length,
              let cell := (cells e)[h]
              let x := stop b (positiveWalk cell.1)
              SUtwo.price (travel U x (square cell.2.1 cell.2.2)) +
                SUtwo.price (travel V x (square cell.2.1 cell.2.2)) := by
  obtain ⟨lower,hb⟩ := pinned_stencil_shell_nonwrapping_base i S anchor R r seed room thin
  let base := plane a 0 lower
  obtain ⟨cells,count,pay⟩ := gauge_extension_ordered_thermal_plaquette_budget base
  refine ⟨base,cells,count,?_⟩
  intro k hk v hv e
  have wrap : (e.1 e.2-base e.2).val+1 < n.val := by
    simpa only [e,base,plane_row] using (hb k hk v hv v.2.2).2
  have coord (d : Axis) : (e.1 d-base d).val ≤ 2*(R+r+1) := by
    by_cases same : d = a
    · subst d
      simp [e,base]
    · let dir : Flat a := ⟨d,same⟩
      change (plane a 0 v.2.1 dir.val-plane a 0 lower dir.val).val ≤ _
      simp only [plane_row]
      exact (hb k hk v hv dir).1
  have len : returnChartLength base e.1 ≤ 8*(R+r+1) := by
    have h₀ := coord 0
    have h₁ := coord 1
    have h₂ := coord 2
    have h₃ := coord 3
    unfold returnChartLength
    omega
  exact ⟨(count e).trans (return_receipt_cap_mono (Nat.add_le_add_right len 1)),
    fun U V => pay U V e wrap⟩

/-- Each square of the anchored lift either reads an actual spatial
plaquette of that slice or has zero price. The choice depends only
on the address and directions. -/
private theorem anchored_square_reads_spatial (z : Site n) (i j : Axis) :
    (∀ X : Leaf SUtwo a n, SUtwo.price (travel (spatialSliceLinks X) z (square i j)) = 0) ∨
    ∃ f : SmallFace a n,
      ∀ X : Leaf SUtwo a n, SUtwo.price (travel (spatialSliceLinks X) z (square i j)) =
        SUtwo.price (smallLoop a X f) := by
  let t := z a
  let v := drop a z
  have hz : plane a t v = z := plane_from _ _
  rw [← hz]
  by_cases eq : i = j
  · subst j
    left
    intro X
    rw [square_val]
    have g (A B : SUtwo.El) : A*B*B⁻¹*A⁻¹ = 1 := by group
    rw [g,SUtwo.price_one]
  by_cases hi : i = a
  · subst i
    let d : Flat a := ⟨j,Ne.symm eq⟩
    left
    intro X
    change SUtwo.price (travel (spatialSliceLinks X) (plane a t v) (square a d.val)) = 0
    rw [square_val, lift_time, Slice.shift (p := d)]
    simp [spatialSliceLinks,chain_time,chain_space,SUtwo.price_one]
  by_cases hj : j = a
  · subst j
    let d : Flat a := ⟨i,hi⟩
    left
    intro X
    change SUtwo.price (travel (spatialSliceLinks X) (plane a t v) (square d.val a)) = 0
    rw [square_val, Slice.shift (p := d), lift_time]
    simp [spatialSliceLinks,chain_time,chain_space,SUtwo.price_one]
  let I : Flat a := ⟨i,hi⟩
  let J : Flat a := ⟨j,hj⟩
  have read (X : Leaf SUtwo a n) (p q : Flat a) (lt : p.val < q.val) :
      travel (spatialSliceLinks X) (plane a t v) (square p.val q.val) =
        smallLoop a X (v,⟨(p,q),lt⟩) := by
    rw [square_val,Slice.shift,Slice.shift]
    simp [spatialSliceLinks,smallLoop]
  rcases lt_or_gt_of_ne eq with lt|lt
  · exact .inr ⟨(v,⟨(I,J),lt⟩),fun X => congrArg SUtwo.price (read X I J lt)⟩
  · right
    refine ⟨(v,⟨(J,I),lt⟩),fun X => ?_⟩
    have h := travel_reverse (square j i) (spatialSliceLinks X) (plane a t v)
    rw [square_stop,show reverse (square j i) = square i j from rfl] at h
    rw [h,SUtwo.price_inv,read X J I lt]

/-- A physical plaquette address for a return filling. The empty
address records a square of the spatial lift with zero physical
price. Time is retained on both sorts of actual receipts. -/
abbrev HeldReturnReceipt (N : ℕ) (a : Axis) (n : Side) :=
  Option ((Fin (N+1) × SmallFace a n) ⊕ (Fin N × Tile a n))

def heldReturnReceiptPrices (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    HeldReturnReceipt N a n → ℝ × ℝ
  | none => (0,0)
  | some (.inl (s,f)) =>
      let X := Fin.cons (α := fun _ => WilsonSlicePair a n) p q s
      (SUtwo.price (smallLoop a X.1 f),SUtwo.price (smallLoop a X.2 f))
  | some (.inr (j,e)) =>
      let X := pinnedHistoryLink p q (j.castSucc,e)
      let Y := pinnedHistoryLink p q (j.succ,e)
      (SUtwo.price (X.1*Y.1⁻¹),SUtwo.price (X.2*Y.2⁻¹))

def heldReturnReceiptPrice (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (r : HeldReturnReceipt N a n) : ℝ :=
  (heldReturnReceiptPrices p q r).1+(heldReturnReceiptPrices p q r).2

theorem held_return_receipt_prices_nonneg (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (r : HeldReturnReceipt N a n) :
    0 ≤ (heldReturnReceiptPrices p q r).1 ∧ 0 ≤ (heldReturnReceiptPrices p q r).2 := by
  rcases r with _|⟨⟨s,f⟩|⟨j,e⟩⟩
  · exact ⟨le_rfl,le_rfl⟩
  all_goals exact ⟨(SUtwo.price_range _).1,(SUtwo.price_range _).1⟩

theorem held_return_receipt_price_nonneg (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (r : HeldReturnReceipt N a n) :
    0 ≤ heldReturnReceiptPrice p q r :=
  add_nonneg (held_return_receipt_prices_nonneg p q r).1
    (held_return_receipt_prices_nonneg p q r).2

private def spatialReceiptAddress (z : Site n) (i j : Axis) : Option (SmallFace a n) := by
  classical
  exact if h : ∃ f : SmallFace a n, ∀ X : Leaf SUtwo a n,
      SUtwo.price (travel (spatialSliceLinks X) z (square i j)) =
        SUtwo.price (smallLoop a X f) then some h.choose else none

private theorem spatial_receipt_address_reads (z : Site n) (i j : Axis) (X : Leaf SUtwo a n) :
    (match spatialReceiptAddress (a := a) z i j with
      | none => 0
      | some f => SUtwo.price (smallLoop a X f)) =
        SUtwo.price (travel (spatialSliceLinks X) z (square i j)) := by
  classical
  unfold spatialReceiptAddress
  split_ifs with hf
  · exact (hf.choose_spec X).symm
  · rcases anchored_square_reads_spatial (a := a) z i j with h|h
    · exact (h X).symm
    · exact (hf h).elim

private def temporalReceiptIndex (s t : Fin (N+1))
    (k : Fin (s.val-t.val+(t.val-s.val))) : Fin N :=
  (pinned_temporal_path_step s t k.isLt).choose

/-- The actual ordered temporal receipts of one member's route.
Reversing the route changes orientation, while the address and
the physical Wilson price of each plaquette remain the same. -/
def heldTemporalReceipts (s : Fin (N+1)) (v : PinnedLink N a n) :
    List (HeldReturnReceipt N a n) :=
  List.ofFn (fun k : Fin (s.val-v.1.val+(v.1.val-s.val)) =>
    some (.inr (temporalReceiptIndex s v.1 k,v.2)))

def heldReturnReceiptChord (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (r : HeldReturnReceipt N a n) : ℝ :=
  Real.sqrt (2*(heldReturnReceiptPrices p q r).1) +
    Real.sqrt (2*(heldReturnReceiptPrices p q r).2)

private theorem price_difference_symm (x y : SUtwo.El) :
    SUtwo.price (x*y⁻¹) = SUtwo.price (y*x⁻¹) := by
  rw [← SUtwo.price_inv (x*y⁻¹),mul_inv_rev,inv_inv]

theorem held_temporal_receipts_pay_charge
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (v : PinnedLink N a n) :
    ((heldTemporalReceipts s v).map (heldReturnReceiptChord p q)).sum =
      heldTemporalPlaquetteCharge p q s v := by
  let m := s.val-v.1.val+(v.1.val-s.val)
  let X := fun k => pinnedHistoryLink p q (pinnedTemporalPath s v.1 k,v.2)
  let f := fun k => Real.sqrt (2*SUtwo.price ((X (k+1)).1*(X k).1⁻¹)) +
      Real.sqrt (2*SUtwo.price ((X (k+1)).2*(X k).2⁻¹))
  unfold heldTemporalReceipts
  rw [List.map_ofFn,List.sum_ofFn]
  change (∑ k : Fin m, heldReturnReceiptChord p q (some (.inr (temporalReceiptIndex s v.1 k,v.2)))) =
    ∑ k ∈ Finset.range m,f k
  rw [← Fin.sum_univ_eq_sum_range f m]
  apply Finset.sum_congr rfl
  intro k _
  have hs := (pinned_temporal_path_step s v.1 k.isLt).choose_spec
  change (pinnedTemporalPath s v.1 k = (temporalReceiptIndex s v.1 k).castSucc ∧
    pinnedTemporalPath s v.1 (k+1) = (temporalReceiptIndex s v.1 k).succ) ∨ _ at hs
  rcases hs with h|h
  · dsimp [f,X,heldReturnReceiptChord,heldReturnReceiptPrices]
    rw [h.1,h.2]
    let p₀ := pinnedHistoryLink p q ((temporalReceiptIndex s v.1 k).castSucc,v.2)
    let p₁ := pinnedHistoryLink p q ((temporalReceiptIndex s v.1 k).succ,v.2)
    change Real.sqrt (2*SUtwo.price (p₀.1*p₁.1⁻¹)) + Real.sqrt (2*SUtwo.price (p₀.2*p₁.2⁻¹)) =
      Real.sqrt (2*SUtwo.price (p₁.1*p₀.1⁻¹)) + Real.sqrt (2*SUtwo.price (p₁.2*p₀.2⁻¹))
    rw [price_difference_symm p₁.1 p₀.1,price_difference_symm p₁.2 p₀.2]
  · change pinnedTemporalPath s v.1 k = (temporalReceiptIndex s v.1 k).succ ∧
      pinnedTemporalPath s v.1 (k+1) = (temporalReceiptIndex s v.1 k).castSucc at h
    simp only [f,X,h.1,h.2,heldReturnReceiptChord,heldReturnReceiptPrices]

namespace HeldShellForest

/-- The original temporal receipt lists from each actual parent on
the chosen spatial forest path. Repeated plaquettes retain their
multiplicity. -/
def pathReceipts (F : HeldShellForest R) (s : Fin (N+1)) (u : Row a n) :
    List (HeldReturnReceipt N a n) :=
  if _hu : F.depth u = 0 then []
  else F.pathReceipts s (F.parent u) ++
    heldTemporalReceipts s ((F.link u).1.succ,(F.link u).2)
termination_by F.depth u
decreasing_by exact F.parent_lt u _hu

theorem path_receipts_pay_charge (F : HeldShellForest R)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (u : Row a n) :
    ((F.pathReceipts s u).map (heldReturnReceiptChord p q)).sum =
      F.pathCharge (fun l => heldTemporalPlaquetteCharge p q s (l.1.succ,l.2)) u := by
  induction h : F.depth u using Nat.strong_induction_on generalizing u with
  | h k ih =>
      by_cases hu : F.depth u = 0
      · rw [pathReceipts,dif_pos hu,pathCharge,dif_pos hu]; rfl
      · have prev := ih _ (h ▸ F.parent_lt u hu) _ rfl
        rw [pathReceipts,dif_neg hu,pathCharge,dif_neg hu,List.map_append,List.sum_append,
          prev,held_temporal_receipts_pay_charge]

/-- Every spatial filling receipt is read at its original plaquette
address on the anchor slice. -/
def spatialReceipts (F : HeldShellForest R) (s : Fin (N+1)) (v : WilsonFreeHistoryLink N a n) :
    List (HeldReturnReceipt N a n) :=
  let b := plane a 0 (F.rootVertex v.2.1)
  (F.spatialFillingCells v).map fun c =>
    (spatialReceiptAddress (a := a) (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
      c.2.1.dir c.2.2.dir).map (fun f => .inl (s,f))

/-- All rails of one based member, with their original time-labelled
occurrences. -/
def memberTemporalReceipts (F : HeldShellForest R) (s : Fin (N+1))
    (v : WilsonFreeHistoryLink N a n) : List (HeldReturnReceipt N a n) :=
  F.pathReceipts s v.2.1 ++ heldTemporalReceipts s (v.1.succ,v.2) ++
    F.pathReceipts s (forward a v.2.1 v.2.2)

theorem member_temporal_receipts_pay_charge (F : HeldShellForest R)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (v : WilsonFreeHistoryLink N a n) :
    ((F.memberTemporalReceipts s v).map (heldReturnReceiptChord p q)).sum =
      let rail := fun l : WilsonFreeHistoryLink N a n =>
        heldTemporalPlaquetteCharge p q s (l.1.succ,l.2)
      F.pathCharge rail v.2.1+rail v+F.pathCharge rail (forward a v.2.1 v.2.2) := by
  simp only [memberTemporalReceipts,List.map_append,List.sum_append,path_receipts_pay_charge,
    held_temporal_receipts_pay_charge]

/-- The native list behind the thermal charge of a based return. -/
def memberReceipts (F : HeldShellForest R) (s : Fin (N+1)) (v : WilsonFreeHistoryLink N a n) :
    List (HeldReturnReceipt N a n) :=
  F.spatialReceipts s v ++ F.memberTemporalReceipts s v

end HeldShellForest

private theorem sqrt_sum_products_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a*b)+Real.sqrt (c*d) ≤ Real.sqrt ((a+c)*(b+d)) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [Real.sqrt_mul ha,Real.sqrt_mul hc]
  have t : (Real.sqrt a*Real.sqrt b+Real.sqrt c*Real.sqrt d)^2 ≤
      ((Real.sqrt a)^2+(Real.sqrt c)^2)*((Real.sqrt b)^2+(Real.sqrt d)^2) := by
    nlinarith only [sq_nonneg (Real.sqrt a*Real.sqrt d-Real.sqrt c*Real.sqrt b)]
  rwa [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,Real.sq_sqrt hd] at t

private theorem held_return_receipt_chord_sq_le (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (r : HeldReturnReceipt N a n) :
    heldReturnReceiptChord p q r ^ 2 ≤ 4*heldReturnReceiptPrice p q r := by
  obtain ⟨a,b⟩ := held_return_receipt_prices_nonneg p q r
  unfold heldReturnReceiptChord heldReturnReceiptPrice
  nlinarith only [Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) a),
    Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) b),
    sq_nonneg (Real.sqrt (2*(heldReturnReceiptPrices p q r).1) -
      Real.sqrt (2*(heldReturnReceiptPrices p q r).2))]

private theorem held_receipt_chord_list_le (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (S : List (HeldReturnReceipt N a n)) :
    (S.map (heldReturnReceiptChord p q)).sum ≤
      Real.sqrt (4*(S.length:ℝ)*(S.map (heldReturnReceiptPrice p q)).sum) := by
  have sum_nonneg : 0 ≤ (S.map (heldReturnReceiptPrice p q)).sum := by
    apply List.sum_nonneg
    rintro x hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact held_return_receipt_price_nonneg p q r
  have chord_nonneg : 0 ≤ (S.map (heldReturnReceiptChord p q)).sum := by
    apply List.sum_nonneg
    rintro x hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (Real.le_sqrt chord_nonneg (by positivity)).mpr
  have listSum (g : HeldReturnReceipt N a n → ℝ) :
      (∑ i : Fin S.length,g S[i]) = (S.map g).sum := by
    rw [← List.sum_ofFn]
    congr
    exact List.ofFn_getElem_eq_map S g
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i : Fin S.length => heldReturnReceiptChord p q S[i])
  rw [listSum _,listSum (fun r => heldReturnReceiptChord p q r ^ 2),
    Finset.card_univ,Fintype.card_fin] at h
  have h' : (S.map (fun r => heldReturnReceiptChord p q r ^ 2)).sum ≤
      4*(S.map (heldReturnReceiptPrice p q)).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum (fun r _ => held_return_receipt_chord_sq_le p q r)
  exact h.trans ((mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg S.length)).trans_eq (by ring))

namespace HeldShellForest

set_option maxHeartbeats 1200000 in
/-- The part of a closed based return's chord beyond its winding
read has a square budget in the time-labelled physical receipts. -/
theorem based_return_excess_sq_le_receipts (F : HeldShellForest R)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (v : {v // wilsonShellInterior R v})
    (root : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2)) :
    let x := fun z : {l // wilsonShellInterior R l} => pinnedHistoryLink p q (z.1.1.succ,z.1.2)
    let P := Fin.cons (α := fun _ => WilsonSlicePair a n) p q s
    let b := plane a 0 (F.rootVertex v.1.2.1)
    let w := signedReturnNormalWord (F.spatialCycle v)
    let winding := returnChord (travel (spatialSliceLinks P.1) b w)
      (travel (spatialSliceLinks P.2) b w)
    let receipts := F.memberReceipts s v
    (max 0 (returnChord (F.basedLink x v).1 (F.basedLink x v).2-winding))^2 ≤
      4*(receipts.length:ℝ)*(receipts.map (heldReturnReceiptPrice p q)).sum := by
  intro x P b w winding receipts
  let S := F.spatialReceipts s v
  let T := F.memberTemporalReceipts s v
  let cells := F.spatialFillingCells v
  let S₁ := (S.map (fun r => (heldReturnReceiptPrices p q r).1)).sum
  let S₂ := (S.map (fun r => (heldReturnReceiptPrices p q r).2)).sum
  let G := (T.map (heldReturnReceiptPrice p q)).sum
  have S₁0 : 0 ≤ S₁ := by
    apply List.sum_nonneg
    rintro z hz
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    exact (held_return_receipt_prices_nonneg p q r).1
  have S₂0 : 0 ≤ S₂ := by
    apply List.sum_nonneg
    rintro z hz
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    exact (held_return_receipt_prices_nonneg p q r).2
  have G0 : 0 ≤ G := by
    apply List.sum_nonneg
    rintro z hz
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    exact held_return_receipt_price_nonneg p q r
  have ls : S.length = cells.length := by simp [S,cells,spatialReceipts]
  let read (X : Leaf SUtwo a n) (c : Walk × Step × Step) :=
    SUtwo.price (travel (spatialSliceLinks X) (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
      (square c.2.1.dir c.2.2.dir))
  have eq₁ : S₁ = (cells.map (read P.1)).sum := by
    unfold S₁ S spatialReceipts
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    change (heldReturnReceiptPrices p q ((spatialReceiptAddress
      (a := a) (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2) c.2.1.dir c.2.2.dir).map
      (fun f => Sum.inl (s,f)))).1 = read P.1 c
    have h := spatial_receipt_address_reads (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
      c.2.1.dir c.2.2.dir P.1
    cases ha : spatialReceiptAddress (a := a) (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
      c.2.1.dir c.2.2.dir <;> rw [ha] at h <;> exact h
  have eq₂ : S₂ = (cells.map (read P.2)).sum := by
    unfold S₂ S spatialReceipts
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    change (heldReturnReceiptPrices p q ((spatialReceiptAddress
      (a := a) (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2) c.2.1.dir c.2.2.dir).map
      (fun f => Sum.inl (s,f)))).2 = read P.2 c
    have h := spatial_receipt_address_reads (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
      c.2.1.dir c.2.2.dir P.2
    cases ha : spatialReceiptAddress (a := a) (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
      c.2.1.dir c.2.2.dir <;> rw [ha] at h <;> exact h
  have bill := (F.based_link_filling_on_history p q s v root).2.2
  change returnChord (F.basedLink x v).1 (F.basedLink x v).2 ≤ winding +
    Real.sqrt (2*(cells.length:ℝ)*(cells.map (read P.1)).sum) +
    Real.sqrt (2*(cells.length:ℝ)*(cells.map (read P.2)).sum) + _ at bill
  rw [← eq₁,← eq₂,← ls,← F.member_temporal_receipts_pay_charge] at bill
  have rail := held_receipt_chord_list_le p q T
  have rhs : returnChord (F.basedLink x v).1 (F.basedLink x v).2-winding ≤
      Real.sqrt (2*(S.length:ℝ)*S₁) + Real.sqrt (2*(S.length:ℝ)*S₂) +
        Real.sqrt (4*(T.length:ℝ)*G) := by
    have e : ((F.memberTemporalReceipts s v.1).map (heldReturnReceiptChord p q)).sum ≤
        Real.sqrt (4*(T.length:ℝ)*G) := rail
    linarith only [bill,e]
  have sBound : Real.sqrt (2*(S.length:ℝ)*S₁)+Real.sqrt (2*(S.length:ℝ)*S₂) ≤
      Real.sqrt (4*(S.length:ℝ)*(S₁+S₂)) := by
    have h := sqrt_sum_products_le (a := 2*(S.length:ℝ)) (c := 2*(S.length:ℝ))
      (by positivity) S₁0 (by positivity) S₂0
    convert h using 2
    ring
  have total : max 0 (returnChord (F.basedLink x v).1 (F.basedLink x v).2-winding) ≤
      Real.sqrt (4*((S.length:ℝ)+T.length)*(S₁+S₂+G)) := by
    apply max_le (Real.sqrt_nonneg _)
    refine rhs.trans ((add_le_add sBound (le_rfl : Real.sqrt (4*(T.length:ℝ)*G) ≤ _)).trans ?_)
    have h := sqrt_sum_products_le (a := 4*(S.length:ℝ)) (c := 4*(T.length:ℝ))
      (by positivity) (add_nonneg S₁0 S₂0) (by positivity) G0
    rw [show 4*(S.length:ℝ)+4*T.length = 4*((S.length:ℝ)+T.length) by ring] at h
    exact h
  have h0 : 0 ≤ 4*((S.length:ℝ)+T.length)*(S₁+S₂+G) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg S₁0 S₂0) G0)
  have e := pow_le_pow_left₀ (le_max_left 0 _) total 2
  rw [Real.sq_sqrt h0] at e
  have split : (receipts.map (heldReturnReceiptPrice p q)).sum = S₁+S₂+G := by
    change ((S++T).map (heldReturnReceiptPrice p q)).sum = _
    rw [List.map_append,List.sum_append]
    unfold heldReturnReceiptPrice
    rw [List.sum_map_add]
    rfl
  rw [split,show receipts.length = S.length+T.length from List.length_append]
  exact_mod_cast e

end HeldShellForest

def heldReceiptMultiplicity (L : List (HeldReturnReceipt N a n))
    (r : HeldReturnReceipt N a n) : ℕ := by
  classical
  exact (L : Multiset (HeldReturnReceipt N a n)).count r

private theorem receipt_sum_eq_address_sum
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (L : List (HeldReturnReceipt N a n)) :
    (L.map (heldReturnReceiptPrice p q)).sum =
      ∑ r : HeldReturnReceipt N a n, (heldReceiptMultiplicity L r:ℝ)*heldReturnReceiptPrice p q r := by
  classical
  let m := (L : Multiset (HeldReturnReceipt N a n))
  change (m.map (heldReturnReceiptPrice p q)).sum =
    ∑ r, (m.count r:ℝ)*heldReturnReceiptPrice p q r
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (f := fun r => (m.count r:ℝ)*heldReturnReceiptPrice p q r)
    (Finset.subset_univ _) ?_
  intro r _ hr
  have h : m.count r = 0 := Multiset.count_eq_zero.mpr (fun e => hr (Multiset.mem_toFinset.mpr e))
  simp [h]

/-- The multiplicity-weighted load of one physical receipt in a
collection of cut charts. A reused plaquette has one address and
carries the sum of its demands from the actual held occurrences. -/
def heldReturnReceiptLoad {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) (F : ∀ j, HeldShellForest (R j))
    (s : J → Fin (N+1)) (members : ∀ j, Finset {v // wilsonShellInterior (R j) v})
    (weight : ∀ j, {v // wilsonShellInterior (R j) v} → ℝ)
    (r : HeldReturnReceipt N a n) : ℝ := by
  classical
  exact ∑ j ∈ cuts, ∑ v ∈ members j,
    (4*weight j v*(((F j).memberReceipts (s j) v).length:ℝ)) *
      (heldReceiptMultiplicity ((F j).memberReceipts (s j) v) r : ℝ)

def HeldShellForest.returnExcess (F : HeldShellForest R)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (v : {v // wilsonShellInterior R v}) : ℝ :=
  let x := fun z : {l // wilsonShellInterior R l} => pinnedHistoryLink p q (z.1.1.succ,z.1.2)
  let P := Fin.cons (α := fun _ => WilsonSlicePair a n) p q s
  let b := plane a 0 (F.rootVertex v.1.2.1)
  let w := signedReturnNormalWord (F.spatialCycle v)
  let winding := returnChord (travel (spatialSliceLinks P.1) b w)
    (travel (spatialSliceLinks P.2) b w)
  max 0 (returnChord (F.basedLink x v).1 (F.basedLink x v).2-winding)

set_option maxHeartbeats 1200000 in
/-- The sum of the squared costs above winding, over a collection
of actual cut charts, is funded by a single sum over the original
plaquettes. This identity of addresses retains all multiplicities
and does not multiply the worst chart cost by the number of cuts. -/
theorem held_return_family_excess_le_receipt_load {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) (F : ∀ j, HeldShellForest (R j))
    (s : J → Fin (N+1)) (members : ∀ j, Finset {v // wilsonShellInterior (R j) v})
    (weight : ∀ j, {v // wilsonShellInterior (R j) v} → ℝ)
    (nonneg : ∀ j ∈ cuts, ∀ v ∈ members j, 0 ≤ weight j v)
    (root : ∀ j ∈ cuts, ∀ v ∈ members j,
      (F j).rootVertex v.1.2.1 = (F j).rootVertex (forward a v.1.2.1 v.1.2.2))
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    ∑ j ∈ cuts, ∑ v ∈ members j, weight j v * ((F j).returnExcess p q (s j) v)^2 ≤
      ∑ r : HeldReturnReceipt N a n,
        heldReturnReceiptLoad cuts R F s members weight r * heldReturnReceiptPrice p q r := by
  classical
  calc
    _ ≤ ∑ j ∈ cuts, ∑ v ∈ members j,
        (4*weight j v*(((F j).memberReceipts (s j) v).length:ℝ)) *
          (((F j).memberReceipts (s j) v).map (heldReturnReceiptPrice p q)).sum := by
      refine Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun v hv => ?_))
      have h := (F j).based_return_excess_sq_le_receipts p q (s j) v (root j hj v hv)
      have e := mul_le_mul_of_nonneg_left h (nonneg j hj v hv)
      exact e.trans_eq (by ring)
    _ = _ := by
      let c := fun j (v : {v // wilsonShellInterior (R j) v}) (r : HeldReturnReceipt N a n) =>
        (4*weight j v*(((F j).memberReceipts (s j) v).length:ℝ)) *
          (heldReceiptMultiplicity ((F j).memberReceipts (s j) v) r : ℝ)
      let h := heldReturnReceiptPrice p q
      simp_rw [receipt_sum_eq_address_sum,Finset.mul_sum]
      have group (j : J) :
          (∑ v ∈ members j, ∑ r, c j v r*h r) =
            ∑ r, ∑ v ∈ members j, c j v r*h r := Finset.sum_comm
      calc
        _ = ∑ j ∈ cuts, ∑ v ∈ members j, ∑ r, c j v r*h r := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro v _
          apply Finset.sum_congr rfl
          intro r _
          dsimp [c,h]
          ring
        _ = ∑ j ∈ cuts, ∑ r, ∑ v ∈ members j, c j v r*h r :=
          Finset.sum_congr rfl (fun j _ => group j)
        _ = ∑ r, ∑ j ∈ cuts, ∑ v ∈ members j, c j v r*h r := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro r _
          change (∑ j ∈ cuts, ∑ v ∈ members j, c j v r*h r) =
            (∑ j ∈ cuts, ∑ v ∈ members j, c j v r)*h r
          simp_rw [Finset.sum_mul]


private def heldReceiptSinglePrice
    (w : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n))
    (r : HeldReturnReceipt N a n) : ℝ :=
  let node := Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2
  match r with
  | none => 0
  | some (.inl (s,f)) => SUtwo.price (smallLoop a (node s) f)
  | some (.inr (j,e)) => SUtwo.price (connect a (node j.castSucc) (node j.succ) 1 e)

private theorem held_receipt_single_bm (r : HeldReturnReceipt N a n) :
    BM (fun w => heldReceiptSinglePrice w r) := by
  let H := Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)
  let node := fun t (w : H) => Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2 t
  have nc (t : Fin (N+1)) : Continuous (node t) := by
    induction t using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd
  rcases r with _|⟨⟨s,f⟩|⟨j,e⟩⟩
  · exact BM.const 0
  · have c : Continuous (fun w : H => SUtwo.price (smallLoop a (node s w) f)) :=
      SUtwo.continuous_price.comp ((small_con a f).comp (nc s))
    refine ⟨c.measurable,2,fun w => ?_⟩
    change |SUtwo.price (smallLoop a (node s w) f)| ≤ 2
    rw [abs_of_nonneg (SUtwo.price_range _).1]
    exact (SUtwo.price_range _).2
  · have c : Continuous (fun w : H =>
      SUtwo.price (connect a (node j.castSucc w) (node j.succ w) 1 e)) := by
      unfold connect
      fun_prop (disch := assumption)
    refine ⟨c.measurable,2,fun w => ?_⟩
    change |SUtwo.price (connect a (node j.castSucc w) (node j.succ w) 1 e)| ≤ 2
    rw [abs_of_nonneg (SUtwo.price_range _).1]
    exact (SUtwo.price_range _).2

private theorem held_receipt_price_factorizes (w : PairedHistory N a n)
    (r : HeldReturnReceipt N a n) :
    heldReturnReceiptPrice w.1 w.2 r =
      heldReceiptSinglePrice (pairedHistoryFirst w) r + heldReceiptSinglePrice (pairedHistorySecond w) r := by
  have nodes (t : Fin (N+1)) :
      (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 t) =
        (Fin.cons (α := fun _ => Leaf SUtwo a n) (pairedHistoryFirst w).1 (pairedHistoryFirst w).2 t,
         Fin.cons (α := fun _ => Leaf SUtwo a n) (pairedHistorySecond w).1 (pairedHistorySecond w).2 t) := by
    induction t using Fin.cases <;> rfl
  rcases r with _|⟨⟨s,f⟩|⟨j,e⟩⟩
  · rfl
  · dsimp only [heldReturnReceiptPrice,heldReturnReceiptPrices,heldReceiptSinglePrice]
    rw [nodes]
  · dsimp only [heldReturnReceiptPrice,heldReturnReceiptPrices,heldReceiptSinglePrice,pinnedHistoryLink]
    rw [nodes,nodes]
    simp [connect]

theorem held_return_receipt_price_bm (r : HeldReturnReceipt N a n) :
    BM (fun w : PairedHistory N a n => heldReturnReceiptPrice w.1 w.2 r) := by
  simp_rw [held_receipt_price_factorizes]
  obtain ⟨m₁,C₁,h₁⟩ := Replica.bm_comp (held_receipt_single_bm r) measurable_paired_history_first
  obtain ⟨m₂,C₂,h₂⟩ := Replica.bm_comp (held_receipt_single_bm r) measurable_paired_history_second
  refine ⟨m₁.add m₂,C₁+C₂,fun w => ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (h₁ w) (h₂ w))

set_option maxHeartbeats 1000000 in
/-- A receipt at any buffered source slice has the original local
thermal mean. Its address can be shared by any number of charts. -/
theorem held_return_receipt_thermal_mean (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (r : HeldReturnReceipt N a n)
    (buffer : ∀ s f, r = some (.inl (s,f)) → s.val < N) :
    β*(∫ w : PairedHistory N a n, heldReturnReceiptPrice w.1 w.2 r
        ∂wilsonStationaryPairPathLaw β N) ≤ 8*wilsonVacuumLocalThermalConstant a := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let f := fun w => heldReceiptSinglePrice w r
  have fm : Measurable f := (held_receipt_single_bm r).1
  have i₁ : Integrable (fun w => f (pairedHistoryFirst w)) μ :=
    (Replica.bm_comp (held_receipt_single_bm r) measurable_paired_history_first).int
  have i₂ : Integrable (fun w => f (pairedHistorySecond w)) μ :=
    (Replica.bm_comp (held_receipt_single_bm r) measurable_paired_history_second).int
  have eq : (∫ w,f (pairedHistorySecond w) ∂μ) = ∫ w,f (pairedHistoryFirst w) ∂μ := by
    rw [← integral_map measurable_paired_history_second.aemeasurable fm.aestronglyMeasurable,
      ← integral_map measurable_paired_history_first.aemeasurable fm.aestronglyMeasurable]
    exact congrArg (fun ν => ∫ w,f w ∂ν) (wilson_stationary_pair_history_marginals_eq β0)
  let C := wilsonVacuumLocalThermalConstant a
  have C0 : 0 ≤ C := by
    unfold C wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  have one : β*(∫ w,f (pairedHistoryFirst w) ∂μ) ≤ 4*C := by
    rcases r with _|⟨⟨s,g⟩|⟨j,e⟩⟩
    · simp [f,heldReceiptSinglePrice,C0]
    · let j : Fin N := ⟨s.val,buffer s g rfl⟩
      have hs : j.castSucc = s := Fin.ext rfl
      let g' := fun z : Leaf SUtwo a n × Leaf SUtwo a n => SUtwo.price (smallLoop a z.1 g)
      have gb : BM g' := by
        refine ⟨(SUtwo.continuous_price.comp ((small_con a g).comp continuous_fst)).measurable,2,?_⟩
        intro z
        change |SUtwo.price (smallLoop a z.1 g)| ≤ 2
        rw [abs_of_nonneg (SUtwo.price_range _).1]
        exact (SUtwo.price_range _).2
      have h := wilson_stationary_pair_path_adjacent_first_mean β0 j gb
      dsimp only at h
      rw [hs] at h
      have same (w : PairedHistory N a n) :
          f (pairedHistoryFirst w) =
            g' ((Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 s).1,
              (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 j.succ).1) := by
        induction s using Fin.cases <;> rfl
      simp_rw [same]
      rw [h]
      have b := wilson_vacuum_spatial_face_uniform_thermal_mean hn hβ g
      dsimp [g',C] at b ⊢
      linarith only [b]
    · let g' := fun z : Leaf SUtwo a n × Leaf SUtwo a n => SUtwo.price (connect a z.1 z.2 1 e)
      have gb : BM g' := by
        have gc : Continuous g' := by unfold g' connect; fun_prop
        refine ⟨gc.measurable,2,?_⟩
        intro z
        change |SUtwo.price (connect a z.1 z.2 1 e)| ≤ 2
        rw [abs_of_nonneg (SUtwo.price_range _).1]
        exact (SUtwo.price_range _).2
      have h := wilson_stationary_pair_path_adjacent_first_mean β0 j gb
      have same (w : PairedHistory N a n) :
          f (pairedHistoryFirst w) =
            g' ((Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 j.castSucc).1,
              (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 j.succ).1) := by
        cases j with
        | mk k hk =>
          cases k <;> rfl
      simp_rw [same]
      rw [h]
      have b := wilson_vacuum_temporal_link_uniform_thermal_mean hn hβ e
      dsimp [g',C] at b ⊢
      linarith only [b,C0]
  change β*(∫ w,heldReturnReceiptPrice w.1 w.2 r ∂μ) ≤ 8*C
  simp_rw [held_receipt_price_factorizes]
  change β*(∫ w,f (pairedHistoryFirst w)+f (pairedHistorySecond w) ∂μ) ≤ _
  rw [integral_add i₁ i₂,eq,mul_add]
  linarith only [one]

/-- A receipt in the recorded spacetime geometry has an actual
stationary history address. Time-containing squares read successive
slices of the same history. -/
theorem stationary_history_square_receipt (z : Site n) (i j : Axis)
    (buffer : (z a).val < N) (inside : (z a).val+1 < n.val) :
    ∃ r : HeldReturnReceipt N a n,
      (∀ s f, r = some (.inl (s,f)) → s.val < N) ∧
      ∀ (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n),
        SUtwo.price (travel (stationaryHistoryTorusField p q) z (square i j)) =
          heldReceiptSinglePrice (p,q) r := by
  let t := z a
  let v := drop a z
  let k : Fin N := ⟨t.val,buffer⟩
  have ht : (t+1).val = t.val+1 := by
    convert ZMod.val_natCast_of_lt inside using 1
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  have early : t.val < N+1 := by change (z a).val < N+1; omega
  have late : (t+1).val < N+1 := by rw [ht]; exact Nat.succ_lt_succ buffer
  have at_early (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
      (v' : Row a n) (d : Flat a) :
      stationaryHistoryTorusField p q (plane a t v',d.val) =
        (Fin.cons (α := fun _ => Leaf SUtwo a n) p q k.castSucc) (v',d) := by
    rw [stationaryHistoryTorusField,chain_space,dif_pos early]
    rfl
  have at_late (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
      (v' : Row a n) (d : Flat a) :
      stationaryHistoryTorusField p q (plane a (t+1) v',d.val) =
        (Fin.cons (α := fun _ => Leaf SUtwo a n) p q k.succ) (v',d) := by
    rw [stationaryHistoryTorusField,chain_space,dif_pos late]
    have eq : (⟨(t+1).val,late⟩ : Fin (N+1)) = k.succ := Fin.ext ht
    rw [eq]
  have along (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
      (s : Per n) (v' : Row a n) : stationaryHistoryTorusField p q (plane a s v',a) = 1 := by
    rw [stationaryHistoryTorusField,chain_time]
    rfl
  have base : plane a t v = z := plane_from a z
  have rev (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) (d e : Axis) :
      SUtwo.price (travel (stationaryHistoryTorusField p q) z (square d e)) =
        SUtwo.price (travel (stationaryHistoryTorusField p q) z (square e d)) := by
    have h := travel_reverse (square e d) (stationaryHistoryTorusField p q) z
    rw [square_stop,show reverse (square e d) = square d e from rfl] at h
    rw [h,SUtwo.price_inv]
  by_cases eq : i = j
  · subst j
    refine ⟨none,by simp,fun p q => ?_⟩
    rw [square_val]
    simp [heldReceiptSinglePrice]
  have time (d : Flat a) (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) :
      SUtwo.price (travel (stationaryHistoryTorusField p q) z (square d.val a)) =
        heldReceiptSinglePrice (p,q) (some (.inr (k,(v,d)))) := by
    rw [← base,square_val,Slice.shift (p := d),lift_time]
    simp only [along,at_early,at_late,heldReceiptSinglePrice,connect,
      mul_one,inv_one,Pi.one_apply]
  by_cases hi : i = a
  · subst i
    let d : Flat a := ⟨j,Ne.symm eq⟩
    refine ⟨some (.inr (k,(v,d))),by simp,fun p q => ?_⟩
    exact (rev p q a j).trans (time d p q)
  by_cases hj : j = a
  · subst j
    let d : Flat a := ⟨i,hi⟩
    exact ⟨some (.inr (k,(v,d))),by simp,time d⟩
  let I : Flat a := ⟨i,hi⟩
  let J : Flat a := ⟨j,hj⟩
  have space (d e : Flat a) (ord : d.val < e.val)
      (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) :
      SUtwo.price (travel (stationaryHistoryTorusField p q) z (square d.val e.val)) =
        heldReceiptSinglePrice (p,q) (some (.inl (k.castSucc,(v,⟨(d,e),ord⟩)))) := by
    rw [← base,square_val,Slice.shift (p := d),Slice.shift (p := e)]
    simp only [at_early,heldReceiptSinglePrice,smallLoop]
  rcases lt_or_gt_of_ne eq with lt|lt
  · refine ⟨some (.inl (k.castSucc,(v,⟨(I,J),lt⟩))),?_,space I J lt⟩
    intro s f h
    simp only [Option.some.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
    rw [← h.1]
    exact buffer
  · refine ⟨some (.inl (k.castSucc,(v,⟨(J,I),lt⟩))),?_,fun p q => ?_⟩
    · intro s f h
      simp only [Option.some.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
      rw [← h.1]
      exact buffer
    · exact (rev p q i j).trans (space J I lt p q)

/-- Charge the return to the original path law using every
occurrence in the literal plaquette filling. Both spatial and
temporal plaquettes keep their actual slice addresses. -/
theorem wilson_stationary_return_thermal_of_receipts (hn : 2 ≤ n.val)
    {β : ℝ} (hβ : 1 ≤ β) (b : Site n) (w : Walk)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (W1 : ∀ z, W z ≤ 1)
    (cells : List (Site n × Axis × Axis))
    (recorded : ∀ c ∈ cells, (c.1 a).val < N ∧ (c.1 a).val+1 < n.val)
    (pay : ∀ U : Config SUtwo n, SUtwo.price (travel U b w) ≤
      (cells.length : ℝ)*(cells.map fun c => SUtwo.price (travel U c.1 (square c.2.1 c.2.2))).sum) :
    let F (z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) := stationaryHistoryTorusField z.1 z.2
    β * (∫ z : PairedHistory N a n, W z*(SUtwo.price (travel (F (pairedHistoryFirst z)) b w) +
      SUtwo.price (travel (F (pairedHistorySecond z)) b w)) ∂wilsonStationaryPairPathLaw β N) ≤
      8*(cells.length : ℝ)^2*wilsonVacuumLocalThermalConstant a := by
  classical
  intro F
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let f (z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) := SUtwo.price (travel (F z) b w)
  have cb : Continuous f :=
    SUtwo.continuous_price.comp ((continuous_travel w b).comp continuous_stationary_history_torus_field)
  have fb : BM f := ⟨cb.measurable,2,fun z => by
    rw [abs_of_nonneg (SUtwo.price_range _).1]
    exact (SUtwo.price_range _).2⟩
  let X (z : PairedHistory N a n) := f (pairedHistoryFirst z) + f (pairedHistorySecond z)
  have xb : BM X := by
    refine ⟨(fb.1.comp measurable_paired_history_first).add
      (fb.1.comp measurable_paired_history_second),4,fun z => ?_⟩
    have hi := (SUtwo.price_range (travel (F (pairedHistoryFirst z)) b w))
    have hj := (SUtwo.price_range (travel (F (pairedHistorySecond z)) b w))
    change |SUtwo.price _ + SUtwo.price _| ≤ 4
    rw [abs_of_nonneg (add_nonneg hi.1 hj.1)]
    linarith only [hi.2,hj.2]
  let C := wilsonVacuumLocalThermalConstant a
  have listPay (l : List (Site n × Axis × Axis))
      (all : ∀ c ∈ l, (c.1 a).val < N ∧ (c.1 a).val+1 < n.val) :
      ∃ R : List (HeldReturnReceipt N a n), R.length = l.length ∧
        (∀ z : PairedHistory N a n, (l.map fun c =>
          SUtwo.price (travel (F (pairedHistoryFirst z)) c.1 (square c.2.1 c.2.2)) +
          SUtwo.price (travel (F (pairedHistorySecond z)) c.1 (square c.2.1 c.2.2))).sum =
            (R.map fun r => heldReturnReceiptPrice z.1 z.2 r).sum) ∧
        (∀ r ∈ R, ∀ s f, r = some (.inl (s,f)) → s.val < N) := by
    induction l with
    | nil => exact ⟨[],rfl,fun _ => rfl,by simp⟩
    | cons c l ih =>
      have data := all c (List.mem_cons_self ..)
      obtain ⟨r,buf,read⟩ := stationary_history_square_receipt c.1 c.2.1 c.2.2 data.1 data.2
      obtain ⟨R,rlen,matchRead,bufR⟩ := ih (fun x hx => all x (List.mem_cons_of_mem _ hx))
      refine ⟨r::R,by simp [rlen],?_,?_⟩
      · intro z
        simp only [List.map_cons,List.sum_cons,matchRead,held_receipt_price_factorizes]
        congr 1
        exact congrArg₂ (· + ·) (read (pairedHistoryFirst z).1 (pairedHistoryFirst z).2)
          (read (pairedHistorySecond z).1 (pairedHistorySecond z).2)
      · intro t ht
        rcases List.mem_cons.mp ht with eq|mem
        · subst t
          exact buf
        · exact bufR t mem
  obtain ⟨R,rlen,read,buffer⟩ := listPay cells recorded
  have sums (l : List (HeldReturnReceipt N a n))
      (buf : ∀ r ∈ l, ∀ s f, r = some (.inl (s,f)) → s.val < N) :
      Integrable (fun z : PairedHistory N a n => (l.map fun r => heldReturnReceiptPrice z.1 z.2 r).sum) μ ∧
        β * (∫ z : PairedHistory N a n, (l.map fun r => heldReturnReceiptPrice z.1 z.2 r).sum ∂μ) ≤
          8*(l.length : ℝ)*C := by
    induction l with
    | nil => simp
    | cons r l ih =>
      obtain ⟨li,budget⟩ := ih (fun x hx => buf x (List.mem_cons_of_mem _ hx))
      have one := held_return_receipt_thermal_mean hn hβ r (buf r (List.mem_cons_self ..))
      have ri := (held_return_receipt_price_bm r).int (μ := μ)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      refine ⟨ri.add li,?_⟩
      rw [integral_add ri li,mul_add]
      change β * (∫ z : PairedHistory N a n, heldReturnReceiptPrice z.1 z.2 r ∂μ) ≤ 8*C at one
      linarith only [one,budget]
  have point (z : PairedHistory N a n) :
      X z ≤ (cells.length : ℝ)*(R.map fun r => heldReturnReceiptPrice z.1 z.2 r).sum := by
    have bill := add_le_add (pay (F (pairedHistoryFirst z))) (pay (F (pairedHistorySecond z)))
    rw [← mul_add,← List.sum_map_add,read z] at bill
    exact bill
  obtain ⟨ri,cost⟩ := sums R buffer
  have bound := integral_mono xb.int (ri.const_mul (cells.length:ℝ)) point
  rw [integral_const_mul] at bound
  have weighted := integral_mono (μ := μ) (wb.mul xb).int xb.int fun z => by
    have x0 : 0 ≤ X z := add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (W1 z) x0
  change β*(∫ z,W z*X z ∂μ) ≤ _
  refine (mul_le_mul_of_nonneg_left (weighted.trans bound) β0).trans ?_
  rw [mul_left_comm]
  rw [rlen] at cost
  exact (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)).trans_eq (by ring)

namespace HeldShellForest

/-- The stationary pair written in its original recorded time coordinates. -/
def nativeHistoryLinks (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    Links (Per n) WilsonPairedLink :=
  fun e => (stationaryHistoryTorusField p.1 (fun j => (q j).1) e,
    stationaryHistoryTorusField p.2 (fun j => (q j).2) e)

private def timeRise (a : Axis) (t : ℕ) : Walk := List.replicate t (posDir a)

private theorem stop_timeRise (s : Per n) (v : Row a n) (t : ℕ) :
    stop (plane a s v) (timeRise a t) = plane a (s+(t:Per n)) v := by
  induction t generalizing s with
  | zero => simp [timeRise,stop]
  | succ t ih =>
    rw [timeRise,List.replicate_succ,stop,Step.vec_pos,lift_time]
    change stop (plane a (s+1) v) (timeRise a t) = _
    rw [ih,Nat.cast_succ,add_assoc,add_comm (1:Per n)]

private theorem native_timeRise_read (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Per n) (v : Row a n) (t : ℕ) :
    travel (nativeHistoryLinks p q) (plane a s v) (timeRise a t) = 1 := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [timeRise,List.replicate_succ,travel,Step.pos_read,Step.vec_pos,lift_time]
    change nativeHistoryLinks p q (plane a s v,a) *
      travel (nativeHistoryLinks p q) (plane a (s+1) v) (timeRise a t) = 1
    rw [ih,mul_one]
    simp [nativeHistoryLinks,stationaryHistoryTorusField,chain_time]

private theorem native_history_link_read (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (inside : N < n.val) (l : WilsonFreeHistoryLink N a n) :
    nativeHistoryLinks p q
        (plane a ((l.1.val+1:ℕ):Per n) l.2.1,l.2.2.val) =
      pinnedHistoryLink p q (l.1.succ,l.2) := by
  have late : l.1.val+1 < n.val := by have ht := l.1.isLt; omega
  have early : l.1.val+1 < N+1 := Nat.succ_lt_succ l.1.isLt
  have read (P : Leaf SUtwo a n) (Q : Fin N → Leaf SUtwo a n) :
      stationaryHistoryTorusField P Q (plane a ((l.1.val+1:ℕ):Per n) l.2.1,l.2.2.val) =
        Q l.1 l.2 := by
    rw [stationaryHistoryTorusField,chain_space,ZMod.val_natCast_of_lt late,dif_pos early]
    exact congrArg (fun j : Fin (N+1) => (Fin.cons (α := fun _ => Leaf SUtwo a n) P Q j) l.2)
      (show ⟨l.1.val+1,early⟩ = l.1.succ from Fin.ext rfl)
  exact Prod.ext (read _ _) (read _ _)

/-- A spatial occurrence is read at its original time. The vertical
portions return to time zero in the stationary temporal frame. -/
private def nativeStep (l : WilsonFreeHistoryLink N a n) (forward : Bool) : Walk :=
  (timeRise a (l.1.val+1) ++
    [if forward then posDir l.2.2.val else negDir l.2.2.val]) ++
    reverse (timeRise a (l.1.val+1))

private theorem native_step_read (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (inside : N < n.val) (l : WilsonFreeHistoryLink N a n) (forward : Bool) :
    let x := if forward then l.2.1 else Slice.forward a l.2.1 l.2.2
    let y := if forward then Slice.forward a l.2.1 l.2.2 else l.2.1
    let value := pinnedHistoryLink p q (l.1.succ,l.2)
    stop (plane a 0 x) (nativeStep l forward) = plane a 0 y ∧
      travel (nativeHistoryLinks p q) (plane a 0 x) (nativeStep l forward) =
        if forward then value else value⁻¹ := by
  intro x y value
  let t : Per n := (l.1.val+1:ℕ)
  let up := timeRise a (l.1.val+1)
  let h := if forward then posDir l.2.2.val else negDir l.2.2.val
  have upStart : stop (plane a 0 x) up = plane a t x := by
    rw [stop_timeRise,zero_add]
  have upEnd : stop (plane a 0 y) up = plane a t y := by
    rw [stop_timeRise,zero_add]
  have horizontal : plane a t x+h.vec = plane a t y := by
    cases forward
    · simp only [x,y,h,Bool.false_eq_true,if_false,Step.vec_neg,← shift]
      abel
    · simp only [x,y,h,if_true,Step.vec_pos,shift]
  change stop (plane a 0 x) ((up++[h])++reverse up) = _ ∧
    travel (nativeHistoryLinks p q) (plane a 0 x) ((up++[h])++reverse up) = _
  have turn : stop (plane a 0 x) (up++[h]) = stop (plane a 0 y) up := by
    rw [stop_append,upStart,upEnd]
    exact horizontal
  constructor
  · rw [stop_append,turn,reverse_stop]
  rw [travel_append,turn,travel_reverse,travel_append,upStart,
    native_timeRise_read,native_timeRise_read,one_mul,inv_one,mul_one]
  cases forward
  · simp only [x,h,Bool.false_eq_true,if_false,travel,Step.neg_read,mul_one]
    have back : plane a t (Slice.forward a l.2.1 l.2.2) - step l.2.2.val =
        plane a t l.2.1 := by rw [← shift]; abel
    rw [back]
    exact congrArg Inv.inv (native_history_link_read p q inside l)
  · simp only [x,h,if_true,travel,Step.pos_read,mul_one]
    exact native_history_link_read p q inside l

/-- The original forest route in spacetime, including the times of its
individual parent links. -/
def nativePath (F : HeldShellForest R) (v : Row a n) : Walk :=
  if _h : F.depth v = 0 then []
  else F.nativePath (F.parent v) ++ nativeStep (F.link v) (F.forwardRead v)
termination_by F.depth v
decreasing_by exact F.parent_lt v _h

theorem native_path_transport (F : HeldShellForest R) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (inside : N < n.val) (v : Row a n) :
    let x := fun l : {v // wilsonShellInterior R v} => pinnedHistoryLink p q (l.1.1.succ,l.1.2)
    let start := plane a 0 (F.rootVertex v)
    stop start (F.nativePath v) = plane a 0 v ∧
      travel (nativeHistoryLinks p q) start (F.nativePath v) = F.transport x v := by
  intro x start
  induction hd : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases h : F.depth v = 0
    · simp [start,nativePath,rootVertex,transport,h,stop,travel]
    · have prev := ih _ (hd ▸ F.parent_lt v h) (F.parent v) rfl
      have e := F.endpoints v h
      have root : F.rootVertex v = F.rootVertex (F.parent v) := by rw [rootVertex,dif_neg h]
      have step := native_step_read p q inside (F.link v) (F.forwardRead v)
      dsimp only at prev step e
      unfold start
      rw [root,nativePath,dif_neg h,stop_append,travel_append,prev.1,prev.2,transport_parent F x v h]
      have start' : F.parent v = (if F.forwardRead v then (F.link v).2.1
          else Slice.forward a (F.link v).2.1 (F.link v).2.2) := by
        split_ifs at e ⊢ <;> exact e.1
      have end' : v = (if F.forwardRead v then Slice.forward a (F.link v).2.1 (F.link v).2.2
          else (F.link v).2.1) := by
        split_ifs at e ⊢ <;> exact e.2
      rw [← start',← end'] at step
      exact ⟨step.1, congrArg (F.transport x (F.parent v) * ·) step.2⟩

/-- The fundamental Wilson return without first moving the held links
to an artificial common slice. -/
def nativeCycle (F : HeldShellForest R) (v : WilsonFreeHistoryLink N a n) : Walk :=
  (F.nativePath v.2.1 ++ nativeStep v true) ++ reverse (F.nativePath (forward a v.2.1 v.2.2))

theorem native_cycle_reads_based_link (F : HeldShellForest R) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (inside : N < n.val) (v : {l // wilsonShellInterior R l})
    (sameRoot : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2)) :
    let start := plane a 0 (F.rootVertex v.1.2.1)
    let x := fun l : {l // wilsonShellInterior R l} => pinnedHistoryLink p q (l.1.1.succ,l.1.2)
    stop start (F.nativeCycle v) = start ∧
      travel (nativeHistoryLinks p q) start (F.nativeCycle v) = F.basedLink x v := by
  intro start x
  let e := v.1.2
  have pPath := F.native_path_transport p q inside e.1
  have qPath := F.native_path_transport p q inside (forward a e.1 e.2)
  have read := native_step_read p q inside v.1 true
  dsimp only at pPath qPath
  simp only [if_true] at read
  rw [← sameRoot] at qPath
  have reach : stop start (F.nativePath e.1 ++ nativeStep v.1 true) =
      stop start (F.nativePath (forward a e.1 e.2)) := by
    unfold start
    rw [stop_append,pPath.1,qPath.1]
    exact read.1
  constructor
  · rw [nativeCycle,stop_append,reach,reverse_stop]
  · rw [nativeCycle,travel_append,reach,travel_reverse,travel_append]
    unfold start
    rw [pPath.1,pPath.2,qPath.2,read.2]
    rfl

private theorem cover_stop_shift_right (b d : Cover) (w : Walk) :
    stop (b+d) w = stop b w+d := by
  funext i
  simp only [cover_signed_stop,Pi.add_apply]
  abel

private theorem native_step_cover_stop (b : Cover) (l : WilsonFreeHistoryLink N a n) (side : Bool) :
    stop b (nativeStep l side) =
      stop b [if side then posDir l.2.2.val else negDir l.2.2.val] := by
  let d := if side then posDir l.2.2.val else negDir l.2.2.val
  change stop b ((timeRise a (l.1.val+1) ++ [d]) ++ reverse (timeRise a (l.1.val+1))) = _
  rw [stop_append,stop_append]
  change stop (stop b (timeRise a (l.1.val+1)) + d.vec) (reverse (timeRise a (l.1.val+1))) = b + d.vec
  rw [← cover_stop_shift_right,reverse_stop]

private theorem native_path_cover_stop (F : HeldShellForest R) (v : Row a n) (b : Cover) :
    stop b (F.nativePath v) = stop b (F.spatialPath v) := by
  induction hd : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases h : F.depth v = 0
    · simp [nativePath,spatialPath,h]
    · rw [nativePath,spatialPath,dif_neg h,dif_neg h,stop_append,stop_append,
        ih _ (hd ▸ F.parent_lt v h) _ rfl,native_step_cover_stop]

private theorem cover_stop_reverse_eq {P Q : Walk} (b : Cover) (h : stop (0:Cover) P = stop 0 Q) :
    stop b (reverse P) = stop b (reverse Q) := by
  have hp := reverse_stop P (0:Cover)
  have hq := reverse_stop Q (0:Cover)
  have at_zero : stop (0:Cover) (reverse P) = stop 0 (reverse Q) := by
    have p := cover_stop_shift_right (0:Cover) (stop 0 P) (reverse P)
    have q := cover_stop_shift_right (0:Cover) (stop 0 Q) (reverse Q)
    rw [zero_add,hp,h] at p
    rw [zero_add,hq] at q
    exact add_right_cancel (p.symm.trans q)
  have p := cover_stop_shift_right (0:Cover) b (reverse P)
  have q := cover_stop_shift_right (0:Cover) b (reverse Q)
  rw [zero_add,at_zero] at p
  rw [zero_add] at q
  exact p.trans q.symm

/-- The exact spacetime route has precisely the spatial winding.
When the original held chart has zero winding it is a closed return
on the integer cover, to which the Pisot receipt recursion applies. -/
theorem native_cycle_cover_stop (F : HeldShellForest R) (v : WilsonFreeHistoryLink N a n) (b : Cover) :
    stop b (F.nativeCycle v) = stop b (F.spatialCycle v) := by
  rw [nativeCycle,spatialCycle,stop_append,stop_append,stop_append,stop_append,
    native_path_cover_stop,native_step_cover_stop]
  exact cover_stop_reverse_eq _ (native_path_cover_stop F _ 0)

end HeldShellForest


/-- The ordered path for one spatial record in a time-zero frame. -/
def chartedHistoryRoute (a : Axis) (s : ℕ) (d : Axis) : Walk :=
  (HeldShellForest.timeRise a s ++ [posDir d]) ++ reverse (HeldShellForest.timeRise a s)

/-- Read a positive spatial edge at its chronological address, in
the temporal frame based at time zero. -/
private def chartedHistoryRead (a : Axis) (V : Links ℤ WilsonPairedLink)
    (x : Cover) (s : ℕ) (d : Axis) : WilsonPairedLink :=
  travel V x (chartedHistoryRoute a s d)

/-- The native history coordinates read on an integer chart. The
vertical transport to each recorded time fixes the temporal frame. -/
def chartedWilsonHistory (b : Row a n) (V : Links ℤ WilsonPairedLink) : PairedHistory N a n :=
  let read (s : ℕ) (e : Tile a n) := chartedHistoryRead a V (heldIntegerRow b e.1) s e.2.val
  let slice (s : ℕ) : WilsonSlicePair a n := (fun e => (read s e).1,fun e => (read s e).2)
  (slice 0,fun j => slice (j.val+1))

namespace HeldShellForest

private theorem native_step_reverse (l : WilsonFreeHistoryLink N a n) :
    reverse (nativeStep l true) = nativeStep l false := by
  have append (u v : Walk) : reverse (u++v) = reverse v++reverse u := by
    simp [reverse,List.reverse_append,List.map_append]
  have invol (w : Walk) : reverse (reverse w) = w := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      have single : reverse (reverse [d]) = [d] := by
        rcases d with ⟨d,t|t⟩ <;> rfl
      change reverse (reverse ([d]++w)) = [d]++w
      rw [append,append,single,ih]
  simp only [nativeStep,if_true,Bool.false_eq_true,if_false,append,invol]
  change timeRise a (l.1.val+1) ++ ([negDir l.2.2.val] ++ reverse (timeRise a (l.1.val+1))) = _
  rw [List.append_assoc]

private theorem charted_native_step_read (b : Row a n) (V : Links ℤ WilsonPairedLink)
    (hn : 2 ≤ n.val) (l : WilsonFreeHistoryLink N a n)
    (nowrap : (l.2.1 l.2.2-b l.2.2).val+1 < n.val) (right : Bool) :
    let x := if right then l.2.1 else forward a l.2.1 l.2.2
    let y := if right then forward a l.2.1 l.2.2 else l.2.1
    let v : PairedHistory N a n := chartedWilsonHistory b V
    let g := pinnedHistoryLink v.1 v.2 (l.1.succ,l.2)
    stop (heldIntegerRow b x) (nativeStep l right) = heldIntegerRow b y ∧
      travel V (heldIntegerRow b x) (nativeStep l right) = if right then g else g⁻¹ := by
  intro x y v g
  have next := heldIntegerRow_forward b l.2.1 l.2.2 hn nowrap
  have positive : stop (heldIntegerRow b l.2.1) (nativeStep l true) =
      heldIntegerRow b (forward a l.2.1 l.2.2) := by
    rw [native_step_cover_stop]
    simpa only [if_true,stop,Step.vec_pos] using next.symm
  have read : travel V (heldIntegerRow b l.2.1) (nativeStep l true) = g := by
    change _ = (((chartedWilsonHistory b V : PairedHistory N a n).2 l.1).1 l.2,
      ((chartedWilsonHistory b V : PairedHistory N a n).2 l.1).2 l.2)
    rfl
  cases right
  · simp only [x,y,Bool.false_eq_true,if_false]
    rw [← native_step_reverse,← positive,reverse_stop,travel_reverse,read]
    exact ⟨rfl,rfl⟩
  · simpa only [x,y,if_true] using And.intro positive read

/-- The held forest evaluated on the charted history reads the
original cover path, with the temporal return at each recorded link. -/
theorem native_path_charted_history (F : HeldShellForest R) (b : Row a n)
    (V : Links ℤ WilsonPairedLink) (hn : 2 ≤ n.val)
    (parents : ∀ x, F.depth x ≠ 0 →
      ((F.link x).2.1 (F.link x).2.2-b (F.link x).2.2).val+1 < n.val) (v : Row a n) :
    let z : PairedHistory N a n := chartedWilsonHistory b V
    let x := ((joinStationaryShell R).symm z).1
    let root := heldIntegerRow b (F.rootVertex v)
    stop root (F.nativePath v) = heldIntegerRow b v ∧ travel V root (F.nativePath v) = F.transport x v := by
  intro z x root
  have xRead : x = fun l : {v // wilsonShellInterior R v} =>
      pinnedHistoryLink z.1 z.2 (l.1.1.succ,l.1.2) := rfl
  induction hd : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases h : F.depth v = 0
    · simp [root,nativePath,rootVertex,transport,h,stop,travel]
    · have prev := ih _ (hd ▸ F.parent_lt v h) (F.parent v) rfl
      have ends := F.endpoints v h
      have root' : F.rootVertex v = F.rootVertex (F.parent v) := by rw [rootVertex,dif_neg h]
      have step := charted_native_step_read b V hn (F.link v) (parents v h) (F.forwardRead v)
      dsimp only at prev step ends
      unfold root
      rw [root',nativePath,dif_neg h,stop_append,travel_append,prev.1,prev.2,transport_parent F x v h]
      have start' : F.parent v = (if F.forwardRead v then (F.link v).2.1
          else forward a (F.link v).2.1 (F.link v).2.2) := by
        split_ifs at ends ⊢ <;> exact ends.1
      have end' : v = (if F.forwardRead v then forward a (F.link v).2.1 (F.link v).2.2
          else (F.link v).2.1) := by
        split_ifs at ends ⊢ <;> exact ends.2
      rw [← start',← end'] at step
      refine ⟨step.1,?_⟩
      exact congrArg (F.transport x (F.parent v)* ·) step.2

/-- A closing edge recuts the same held shell on the charted history.
No additional plaquette term results from changing the temporal frame. -/
theorem native_cycle_charted_history (F : HeldShellForest R) (b : Row a n)
    (V : Links ℤ WilsonPairedLink) (hn : 2 ≤ n.val)
    (parents : ∀ x, F.depth x ≠ 0 →
      ((F.link x).2.1 (F.link x).2.2-b (F.link x).2.2).val+1 < n.val)
    (v : {l // wilsonShellInterior R l}) (nowrap : (v.1.2.1 v.1.2.2-b v.1.2.2).val+1 < n.val)
    (sameRoot : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2)) :
    let z : PairedHistory N a n := chartedWilsonHistory b V
    let x := ((joinStationaryShell R).symm z).1
    let root := heldIntegerRow b (F.rootVertex v.1.2.1)
    stop root (F.nativeCycle v) = root ∧ travel V root (F.nativeCycle v) = F.basedLink x v := by
  intro z x root
  let e := v.1.2
  have p := F.native_path_charted_history b V hn parents e.1
  have q := F.native_path_charted_history b V hn parents (forward a e.1 e.2)
  have read := charted_native_step_read b V hn v.1 nowrap true
  dsimp only at p q
  simp only [if_true] at read
  rw [← sameRoot] at q
  have reach : stop root (F.nativePath e.1 ++ nativeStep v.1 true) =
      stop root (F.nativePath (forward a e.1 e.2)) := by
    unfold root
    rw [stop_append,p.1,q.1]
    exact read.1
  constructor
  · rw [nativeCycle,stop_append,reach,reverse_stop]
  · rw [nativeCycle,travel_append,reach,travel_reverse,travel_append]
    unfold root
    rw [p.1,p.2,q.2,read.2]
    rfl

end HeldShellForest

private def coverReturnVertices (b : Cover) : Walk → List Cover
  | [] => [b]
  | d::w => b :: coverReturnVertices (b+d.vec) w

private theorem return_read_link_has_cover_vertex (n : Side) (t b : Cover) (w : Walk)
    (e : Edge (Site n)) (he : e ∈ returnReadLinks (exchangeTorusSite n (t+b)) w) :
    ∃ x ∈ coverReturnVertices b w, e.1 = exchangeTorusSite n (t+x) := by
  induction w generalizing b with
  | nil => simp [returnReadLinks] at he
  | cons d w ih =>
    have project : exchangeTorusSite n (t+(b+d.vec)) =
        exchangeTorusSite n (t+b)+d.vec := by
      funext i
      rcases d with ⟨j,b|b⟩ <;> by_cases h : i = j <;>
        simp [exchangeTorusSite,Step.vec,step_apply,h,add_assoc]
    simp only [returnReadLinks,List.mem_cons] at he
    rcases he with eq|mem
    · rw [eq]
      cases sign : d.neg
      · exact ⟨b,List.mem_cons_self ..,by simp [Step.used,sign]⟩
      · refine ⟨b+d.vec,List.mem_cons_of_mem _ ?_,?_⟩
        · cases w <;> simp [coverReturnVertices]
        · rw [project]
          simp [Step.used,Step.vec,sign,sub_eq_add_neg]
    · rw [← project] at mem
      obtain ⟨x,hx,read⟩ := ih _ mem
      exact ⟨x,List.mem_cons_of_mem _ hx,read⟩

/-- One native history accommodates every return of a finite family
and every plaquette occurrence in its Pisot fillings. Both the
time translation and the cutoff threshold are common to the family. -/
theorem pisot_stationary_wilson_return_family_thermal (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) :
    ∃ k : ℕ, 0 < k ∧ ∀ {J : Type} [Fintype J] (b : J → Cover) (w : J → Walk),
      (∀ i, stop (b i) (w i) = b i) → ∃ C : J → ℕ,
      ∀ m : ℕ, ∃ (t : Cover) (M : ℕ), ∀ (n : Side) (N : ℕ), M < n.val → M ≤ N →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory N a n → ℝ), BM W → (∀ z, W z ≤ 1) →
          ∀ i : J,
            let path := refineReturnWalk (substitutionReturnPath sigma m) (w i)
            let root := exchangeTorusSite n (t + (sigma.mat^m).mulVec (b i))
            let F (z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) := stationaryHistoryTorusField z.1 z.2
            (∀ e ∈ returnReadLinks root path, (e.1 a).val < N) ∧
            β * (∫ z : PairedHistory N a n, W z*(SUtwo.price (travel (F (pairedHistoryFirst z)) root path) +
              SUtwo.price (travel (F (pairedHistorySecond z)) root path)) ∂wilsonStationaryPairPathLaw β N) /
              lambda^(2*m) ≤ 8*((C i:ℝ)*(1/2)^(m/k))^2*wilsonVacuumLocalThermalConstant a := by
  classical
  obtain ⟨k,k0,receipt⟩ := pisot_geometric_return_receipts sigma pisot irreducible lengths
  refine ⟨k,k0,fun {J} _ b w hw => ?_⟩
  choose C count using fun i => receipt (b i) (w i) (hw i)
  refine ⟨C,fun m => ?_⟩
  choose cells cost pay using fun i => count i m
  let u (i : J) := (sigma.mat^m).mulVec (b i)
  let refined (i : J) := refineReturnWalk (substitutionReturnPath sigma m) (w i)
  let vertices (i : J) := coverReturnVertices (u i) (refined i)
  let support := Finset.univ.biUnion fun i : J => ((cells i).map Prod.fst ++ vertices i).toFinset
  let size := support.sup fun x => (x a).natAbs
  let t : Cover := fun i => if i = a then (size : ℤ) else 0
  refine ⟨t,2*size+1,fun n N hn hN β hβ W wb W1 i => ?_⟩
  intro path root F
  let mapCell (c : Cover × Axis × Axis) := (exchangeTorusSite n (t+c.1),c.2.1,c.2.2)
  have recorded (x : Cover) (hx : x ∈ support) :
      (exchangeTorusSite n (t+x) a).val < N ∧ (exchangeTorusSite n (t+x) a).val+1<n.val := by
    have bound : (x a).natAbs ≤ size := Finset.le_sup (f := fun x : Cover => (x a).natAbs) hx
    let key : ℤ := (size:ℤ)+x a
    have lo : 0 ≤ key := by dsimp [key]; omega
    have hi : key.toNat ≤ 2*size := by dsimp [key]; omega
    have same : exchangeTorusSite n (t+x) a = (key.toNat : Per n) := by
      simp only [exchangeTorusSite,Pi.add_apply,t]
      change (key : Per n) = _
      rw [← Int.cast_natCast,Int.toNat_of_nonneg lo]
    rw [same,ZMod.val_natCast_of_lt (by omega)]
    omega
  have covered (x : Site n × Axis × Axis) (hx : x ∈ (cells i).map mapCell) :
      (x.1 a).val < N ∧ (x.1 a).val+1<n.val := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    exact recorded c.1 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem hc))⟩)
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨x,hx,eq⟩ := return_read_link_has_cover_vertex n t (u i) (refined i) e he
    rw [eq]
    exact (recorded x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      List.mem_toFinset.mpr (List.mem_append_right _ hx)⟩)).1
  have charged (U : Config SUtwo n) : SUtwo.price (travel U root path) ≤
      (((cells i).map mapCell).length : ℝ)*
      (((cells i).map mapCell).map fun c => SUtwo.price (travel U c.1 (square c.2.1 c.2.2))).sum := by
    apply wilson_return_price_le_square_receipts
    let V : CoverConfig SUtwo := fun e => U (exchangeTorusSite n e.1,e.2)
    have h := pay i (fun e => V (t+e.1,e.2))
    simp only [cover_travel_shift] at h
    rw [List.map_map]
    simpa only [exchange_torus_travel,Function.comp_def,mapCell,V,path,root] using h
  have thermal := wilson_stationary_return_thermal_of_receipts (a := a) (N := N)
    (show 2 ≤ n.val by omega) hβ root path W wb W1 ((cells i).map mapCell) covered charged
  simp only [List.length_map] at thermal
  have lambda_pos := zero_lt_one.trans pisot.2.1
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  rw [mul_comm 2 m,pow_mul]
  calc
    _ ≤ (8*((cells i).length:ℝ)^2*wilsonVacuumLocalThermalConstant a)/(lambda^m)^2 :=
      div_le_div_of_nonneg_right thermal (sq_nonneg _)
    _ = 8*(((cells i).length:ℝ)/lambda^m)^2*wilsonVacuumLocalThermalConstant a := by
      rw [div_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg lambda_pos.le _)) (cost i) 2) (by norm_num)) C0

/-- At each refinement depth the native stationary path law pays the
literal Pisot filling. A common time translation places the return
and all filling receipts inside the history. The thermal coefficient
is uniform in both cutoffs and in the Wilson coupling, including
after weighting by a bounded surviving mass. -/
theorem pisot_stationary_wilson_return_thermal (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) :
    ∃ k : ℕ, 0 < k ∧ ∀ (b : Cover) (w : Walk), stop b w = b → ∃ C : ℕ,
      ∀ m : ℕ, ∃ (t : Cover) (M : ℕ), ∀ (n : Side) (N : ℕ), M < n.val → M ≤ N →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory N a n → ℝ), BM W → (∀ z, W z ≤ 1) →
          let path := refineReturnWalk (substitutionReturnPath sigma m) w
          let root := exchangeTorusSite n (t + (sigma.mat^m).mulVec b)
          let F (z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) := stationaryHistoryTorusField z.1 z.2
          (∀ e ∈ returnReadLinks root path, (e.1 a).val < N) ∧
          β * (∫ z : PairedHistory N a n, W z*(SUtwo.price (travel (F (pairedHistoryFirst z)) root path) +
            SUtwo.price (travel (F (pairedHistorySecond z)) root path)) ∂wilsonStationaryPairPathLaw β N) /
            lambda^(2*m) ≤ 8*((C:ℝ)*(1/2)^(m/k))^2*wilsonVacuumLocalThermalConstant a := by
  obtain ⟨k,k0,estimate⟩ := pisot_stationary_wilson_return_family_thermal sigma pisot irreducible lengths a
  refine ⟨k,k0,fun b w hw => ?_⟩
  obtain ⟨C,bound⟩ := estimate (fun _ : Unit => b) (fun _ : Unit => w) (fun _ => hw)
  refine ⟨C (),fun m => ?_⟩
  obtain ⟨t,M,atDepth⟩ := bound m
  exact ⟨t,M,fun n N hn hN β hβ W wb W1 => atDepth n N hn hN hβ W wb W1 ()⟩

private def pinnedInteractionReceipt : PinnedInteraction N a n → HeldReturnReceipt N a n
  | .inl _ => none
  | .inr (j,.inl e) => some (.inr (j,e))
  | .inr (j,.inr (.inl f)) => some (.inl (j.castSucc,f))
  | .inr (j,.inr (.inr f)) => some (.inl (j.succ,f))

private theorem pinned_pair_plaquette_price_eq_receipt
    (w : PairedHistory N a n) (k : PinnedInteraction N a n) :
    pinnedPairPlaquettePrice w.1 w.2 k =
      heldReturnReceiptPrice w.1 w.2 (pinnedInteractionReceipt k) := by
  rcases k with u | ⟨j,e|f|f⟩
  · simp [pinnedPairPlaquettePrice,pinnedInteractionReceipt,heldReturnReceiptPrice,heldReturnReceiptPrices]
  all_goals rfl

/-- The original curvature term of the box exchange is paid by the
stationary thermal mean at each actual cut occurrence. The estimate
uses neither a lower bound on the heat kernel nor the lattice volume. -/
theorem wilson_box_cut_curvature_thermal_mean (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (buffer : Fin.last N ∉ times) :
    let cuts := pinnedCutInteractions (pinnedBoxRegion times box)
    (∫ w : PairedHistory N a n,
      β * ∑ k ∈ cuts,pinnedPairPlaquettePrice w.1 w.2 k ∂wilsonStationaryPairPathLaw β N) ≤
      (cuts.card : ℝ)*(8*wilsonVacuumLocalThermalConstant a) := by
  classical
  intro cuts
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  have early (k : PinnedInteraction N a n) (hk : k ∈ cuts) (s f)
      (eq : pinnedInteractionReceipt k = some (.inl (s,f))) : s.val < N := by
    rcases k with _ | ⟨j,e|g|g⟩
    · simp [pinnedInteractionReceipt] at eq
    · simp [pinnedInteractionReceipt] at eq
    · have h : j.castSucc = s := congrArg Prod.fst (Sum.inl.inj (Option.some.inj eq))
      rw [← h]
      exact j.isLt
    · have h : j.succ = s := congrArg Prod.fst (Sum.inl.inj (Option.some.inj eq))
      obtain ⟨v,hv,held⟩ := (Finset.mem_filter.mp hk).2.1
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
      have ht : j.succ ∈ times := (Finset.mem_filter.mp held).2.1
      rw [← h]
      apply lt_of_le_of_ne (Nat.le_of_lt_succ j.succ.isLt)
      intro late
      have jlast : j.succ = Fin.last N := Fin.ext late
      exact buffer (jlast ▸ ht)
  change (∫ w, β * ∑ k ∈ cuts,pinnedPairPlaquettePrice w.1 w.2 k ∂μ) ≤ _
  simp_rw [pinned_pair_plaquette_price_eq_receipt]
  rw [integral_const_mul,integral_finsetSum _ (fun k _ =>
    (held_return_receipt_price_bm (pinnedInteractionReceipt k)).int),Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ cuts, (8*wilsonVacuumLocalThermalConstant a) := Finset.sum_le_sum
      fun k hk => held_return_receipt_thermal_mean hn hβ (pinnedInteractionReceipt k) (early k hk)
    _ = _ := by simp [nsmul_eq_mul]

private theorem held_temporal_receipts_no_spatial
    (s : Fin (N+1)) (v : PinnedLink N a n) (t : Fin (N+1)) (f : SmallFace a n) :
    some (.inl (t,f)) ∉ heldTemporalReceipts s v := by
  intro h
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
  cases hj

private theorem held_path_receipts_no_spatial (F : HeldShellForest R)
    (s : Fin (N+1)) (v : Row a n) (t : Fin (N+1)) (f : SmallFace a n) :
    some (.inl (t,f)) ∉ F.pathReceipts s v := by
  induction h : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
      by_cases hv : F.depth v = 0
      · rw [HeldShellForest.pathReceipts,dif_pos hv]
        simp
      · rw [HeldShellForest.pathReceipts,dif_neg hv,List.mem_append]
        exact fun hm => hm.elim (ih _ (h ▸ F.parent_lt v hv) _ rfl)
          (held_temporal_receipts_no_spatial s _ t f)

theorem held_member_spatial_receipt_time (F : HeldShellForest R)
    (s : Fin (N+1)) (v : WilsonFreeHistoryLink N a n)
    (t : Fin (N+1)) (f : SmallFace a n)
    (mem : some (.inl (t,f)) ∈ F.memberReceipts s v) : t = s := by
  rw [HeldShellForest.memberReceipts,List.mem_append] at mem
  rcases mem with h|h
  · obtain ⟨c,_,hc⟩ := List.mem_map.mp h
    cases tag : spatialReceiptAddress (a := a) (signedPlaquetteCorner
        (stop (plane a 0 (F.rootVertex v.2.1)) c.1) c.2.1 c.2.2) c.2.1.dir c.2.2.dir with
    | none => simp [tag] at hc
    | some face =>
        simp [tag] at hc
        exact hc.1.symm
  · rw [HeldShellForest.memberTemporalReceipts,List.mem_append,List.mem_append] at h
    exact False.elim (h.elim
      (fun h => h.elim (held_path_receipts_no_spatial F s _ t f)
        (held_temporal_receipts_no_spatial s _ t f))
      (held_path_receipts_no_spatial F s _ t f))

/-- The full load retains exactly the cost of all receipt
occurrences. Sharing an address changes the accounting of its
energy, and the load records each use of that energy. -/
theorem held_return_receipt_load_sum {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) (F : ∀ j, HeldShellForest (R j))
    (s : J → Fin (N+1)) (members : ∀ j, Finset {v // wilsonShellInterior (R j) v})
    (weight : ∀ j, {v // wilsonShellInterior (R j) v} → ℝ) :
    (∑ r : HeldReturnReceipt N a n, heldReturnReceiptLoad cuts R F s members weight r) =
      ∑ j ∈ cuts, ∑ v ∈ members j, 4*weight j v*(((F j).memberReceipts (s j) v).length:ℝ)^2 := by
  classical
  let c := fun j (v : {v // wilsonShellInterior (R j) v}) (r : HeldReturnReceipt N a n) =>
    (4*weight j v*(((F j).memberReceipts (s j) v).length:ℝ)) *
      (heldReceiptMultiplicity ((F j).memberReceipts (s j) v) r : ℝ)
  change (∑ r, ∑ j ∈ cuts, ∑ v ∈ members j, c j v r) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  let L := (F j).memberReceipts (s j) v
  have sum : (∑ r : HeldReturnReceipt N a n, (heldReceiptMultiplicity L r:ℝ)) = L.length := by
    let m := (L : Multiset (HeldReturnReceipt N a n))
    have h : (∑ r : HeldReturnReceipt N a n, m.count r) = L.length := by
      exact Multiset.sum_count_eq_card (s := Finset.univ) (m := m) (fun a _ => Finset.mem_univ a)
    exact_mod_cast h
  change (∑ r, (4*weight j v*(L.length:ℝ))*(heldReceiptMultiplicity L r:ℝ)) =
    4*weight j v*(L.length:ℝ)^2
  rw [← Finset.mul_sum,sum]
  ring

set_option maxHeartbeats 1600000 in
theorem held_receipt_load_thermal_energy {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) (F : ∀ j, HeldShellForest (R j))
    (anchor : J → Fin N) (members : ∀ j, Finset {v // wilsonShellInterior (R j) v})
    (weight : ∀ j, {v // wilsonShellInterior (R j) v} → ℝ)
    (nonneg : ∀ j ∈ cuts, ∀ v ∈ members j, 0 ≤ weight j v)
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) :
    let s := fun j => (anchor j).castSucc
    let load := heldReturnReceiptLoad cuts R F s members weight
    let energy := fun w : PairedHistory N a n =>
      β*(∑ r, load r*heldReturnReceiptPrice w.1 w.2 r)
    BM energy ∧ (∀ w, 0 ≤ energy w) ∧ (∀ r, 0 ≤ load r) ∧
      (∫ w,energy w ∂wilsonStationaryPairPathLaw β N) ≤
        8*wilsonVacuumLocalThermalConstant a * ∑ r,load r := by
  classical
  intro s load energy
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let C := wilsonVacuumLocalThermalConstant a
  have load0 (r) : 0 ≤ load r := by
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro v hv
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (nonneg j hj v hv))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have loadBuffer (r : HeldReturnReceipt N a n) (nz : load r ≠ 0) :
      ∀ t f, r = some (.inl (t,f)) → t.val < N := by
    intro t f eq
    by_contra! late
    apply nz
    unfold load heldReturnReceiptLoad
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro v hv
    have count : heldReceiptMultiplicity ((F j).memberReceipts (s j) v) r = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hm
      rw [eq] at hm
      have h := held_member_spatial_receipt_time (F j) (s j) v t f hm
      exact (not_lt_of_ge late) (h.symm ▸ (anchor j).isLt)
    simp [count]
  have gb : BM energy :=
    (BM.const β).mul (by
      exact ⟨Finset.measurable_sum _ (fun r _ => measurable_const.mul (held_return_receipt_price_bm r).1),
        ∑ r, load r*4,fun w => by
          rw [abs_of_nonneg (Finset.sum_nonneg
            (fun r _ => mul_nonneg (load0 r) (held_return_receipt_price_nonneg w.1 w.2 r)))]
          apply Finset.sum_le_sum
          intro r _
          have ranges : heldReturnReceiptPrice w.1 w.2 r ≤ 4 := by
            rcases r with _|⟨⟨t,f⟩|⟨j,e⟩⟩
            · simp [heldReturnReceiptPrice,heldReturnReceiptPrices]
            all_goals exact (add_le_add (SUtwo.price_range _).2 (SUtwo.price_range _).2).trans_eq (by norm_num)
          exact mul_le_mul_of_nonneg_left ranges (load0 r)⟩)
  have energy0 (w) : 0 ≤ energy w := mul_nonneg β0
    (Finset.sum_nonneg (fun r _ => mul_nonneg (load0 r) (held_return_receipt_price_nonneg w.1 w.2 r)))
  have average : (∫ w,energy w ∂μ) ≤ 8*C*∑ r,load r := by
    dsimp only [energy]
    rw [integral_const_mul,integral_finsetSum _ (fun r _ =>
      ((held_return_receipt_price_bm r).int (μ := μ)).const_mul _),Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [integral_const_mul]
    by_cases hr : load r = 0
    · simp [hr]
    · have h := mul_le_mul_of_nonneg_left
        (held_return_receipt_thermal_mean hn hβ r (loadBuffer r hr)) (load0 r)
      simpa only [mul_left_comm,mul_comm] using h
  exact ⟨gb,energy0,load0,average⟩

set_option maxHeartbeats 1600000 in
/-- Under the original two-sheet Wilson law the combined chart
budget is paid by the actual receipt load. The event and its weight
are computed on the same source history. -/
theorem held_return_family_thermal_good_source {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) (F : ∀ j, HeldShellForest (R j))
    (anchor : J → Fin N) (members : ∀ j, Finset {v // wilsonShellInterior (R j) v})
    (weight : ∀ j, {v // wilsonShellInterior (R j) v} → ℝ)
    (nonneg : ∀ j ∈ cuts, ∀ v ∈ members j, 0 ≤ weight j v)
    (roots : ∀ j ∈ cuts, ∀ v ∈ members j,
      (F j).rootVertex v.1.2.1 = (F j).rootVertex (forward a v.1.2.1 v.1.2.2))
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) :
    let s := fun j => (anchor j).castSucc
    let B := 1+16*wilsonVacuumLocalThermalConstant a *
      (∑ r, heldReturnReceiptLoad cuts R F s members weight r)
    ∃ good : Set (PairedHistory N a n), MeasurableSet good ∧
      (1/2:ℝ) ≤ (wilsonStationaryPairPathLaw β N).real good ∧
      ∀ w ∈ good, β*(∑ j ∈ cuts, ∑ v ∈ members j,
        weight j v * ((F j).returnExcess w.1 w.2 (s j) v)^2) ≤ B := by
  classical
  intro s B
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let C := wilsonVacuumLocalThermalConstant a
  have C0 : 0 ≤ C := by
    unfold C wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  let load := heldReturnReceiptLoad cuts R F s members weight
  let energy := fun w : PairedHistory N a n =>
    β*(∑ r, load r*heldReturnReceiptPrice w.1 w.2 r)
  obtain ⟨gb,energy0,load0,average⟩ :=
    held_receipt_load_thermal_energy cuts R F anchor members weight nonneg hn hβ
  have Bpos : 0 < B := by
    change 0 < 1+16*C*∑ r,load r
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (by norm_num) C0) (Finset.sum_nonneg (fun r _ => load0 r)))
  let good := {w | energy w ≤ B}
  have gm : MeasurableSet good := measurableSet_le gb.1 measurable_const
  refine ⟨good,gm,?_,?_⟩
  · have mark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Eventually.of_forall energy0) gb.int B
    have sub : goodᶜ ⊆ {w | B ≤ energy w} := by
      intro w h
      change ¬ energy w ≤ B at h
      exact (lt_of_not_ge h).le
    have est := (mul_le_mul_of_nonneg_left (measureReal_mono sub) Bpos.le).trans (mark.trans average)
    have half : μ.real goodᶜ ≤ (1/2:ℝ) := by
      apply le_of_mul_le_mul_left _ Bpos
      change _ ≤ (1+16*C*(∑ r,load r))*(1/2:ℝ)
      linarith only [est]
    rw [measureReal_compl gm,probReal_univ] at half
    linarith only [half]
  · intro w hw
    exact (mul_le_mul_of_nonneg_left
      (held_return_family_excess_le_receipt_load cuts R F s members weight nonneg roots w.1 w.2)
      β0).trans hw

/-- The actual held members of a cut, at their original time
indices. No choice of source field enters this set. -/
def heldCutMembers (R : Finset (PinnedLink N a n)) :
    Finset {v // wilsonShellInterior R v} := by
  classical
  exact Finset.univ.filter (fun v => (v.1.1.succ,v.1.2) ∈ pinnedHeldCollar R)

/-- Each native straddling interaction funds its own occurrence of
the member. The weight is the number of such interactions. -/
def heldCutMemberWeight (R : Finset (PinnedLink N a n))
    (v : {v // wilsonShellInterior R v}) : ℝ :=
  ((pinnedCutInteractions R).filter
    (fun k => (v.1.1.succ,v.1.2) ∈ pinnedInteractionSupport k)).card

/-- The original time-labelled parent occurrences of the chart. -/
def HeldShellForest.parentOccurrences (F : HeldShellForest R) :
    Finset (WilsonFreeHistoryLink N a n) :=
  (Finset.univ.filter (fun v => F.depth v ≠ 0)).image F.link

theorem HeldShellForest.return_excess_eq_zero_on_parent (F : HeldShellForest R)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (v : {v // wilsonShellInterior R v})
    (parent : v.1 ∈ F.parentOccurrences) :
    F.returnExcess p q s v = 0 := by
  obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp parent
  have depth := (Finset.mem_filter.mp hu).2
  have he : (⟨F.link u,F.held u depth⟩ : {v // wilsonShellInterior R v}) = v :=
    Subtype.ext eq
  dsimp only [HeldShellForest.returnExcess]
  rw [← he]
  simp only [F.based_link_parent _ u depth]
  change max 0 (returnChord 1 1 - _) = 0
  rw [show returnChord 1 1 = 0 by simp [returnChord],zero_sub]
  exact max_eq_left (neg_nonpos.mpr (returnChord_nonneg _ _))


/-- The chronological parent reads carry no squared return charge.
Only the actual held occurrences outside the chosen forest need
filling receipts. -/
def heldCutCycleMembers (F : HeldShellForest R) :
    Finset {v // wilsonShellInterior R v} :=
  (heldCutMembers R).filter (fun v => v.1 ∉ F.parentOccurrences)

theorem held_cut_charge_off_parents (F : HeldShellForest R)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) :
    (∑ v ∈ heldCutCycleMembers F, heldCutMemberWeight R v * (F.returnExcess p q s v)^2) =
    ∑ v ∈ heldCutMembers R, heldCutMemberWeight R v * (F.returnExcess p q s v)^2 := by
  classical
  unfold heldCutCycleMembers
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro v hv h
  have par : v.1 ∈ F.parentOccurrences := by
    by_contra hp
    exact h (Finset.mem_filter.mpr ⟨hv,hp⟩)
  simp only [F.return_excess_eq_zero_on_parent p q s v par,zero_pow (by decide : 2 ≠ 0),mul_zero]

/-- Parent occurrences agree exactly in both based frames and have
zero squared chord, before taking any expectations. -/
theorem held_cut_chord_off_parents (F : HeldShellForest R) (x : ShellInteriorField R) :
    (∑ v ∈ heldCutCycleMembers F,
      heldCutMemberWeight R v*(returnChord (F.basedLink x v).1 (F.basedLink x v).2)^2) =
      ∑ v ∈ heldCutMembers R,
        heldCutMemberWeight R v*(returnChord (F.basedLink x v).1 (F.basedLink x v).2)^2 := by
  classical
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro v hv outside
  have par : v.1 ∈ F.parentOccurrences := by
    by_contra h
    exact outside (Finset.mem_filter.mpr ⟨hv,h⟩)
  obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp par
  have nu := (Finset.mem_filter.mp hu).2
  have id : v = ⟨F.link u,F.held u nu⟩ := Subtype.ext eq.symm
  have line : F.basedLink x v = 1 := (congrArg (F.basedLink x) id).trans (F.based_link_parent x u nu)
  rw [line]
  simp [returnChord]

/-- Use the actual held side of every chosen cut, including all of
its incidences. The source event is determined by the combined
receipt load of the canonical geometric forests. -/
theorem wilson_held_cuts_good_source {J : Type*} (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) (anchor : J → Fin N) (hN : 0 < N)
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ F : ∀ j, HeldShellForest (R j),
      (∀ j (l : WilsonFreeHistoryLink N a n), (l.1.succ,l.2) ∈ pinnedHeldCollar (R j) →
        (F j).rootVertex l.2.1 = (F j).rootVertex (forward a l.2.1 l.2.2)) ∧
      let s := fun j => (anchor j).castSucc
      let B := 1+16*wilsonVacuumLocalThermalConstant a *
        (∑ r, heldReturnReceiptLoad cuts R F s (fun j => heldCutCycleMembers (F j))
          (fun j => heldCutMemberWeight (R j)) r)
      ∃ good : Set (PairedHistory N a n), MeasurableSet good ∧
        (1/2:ℝ) ≤ (wilsonStationaryPairPathLaw β N).real good ∧
        ∀ w ∈ good, β*(∑ j ∈ cuts, ∑ v ∈ heldCutMembers (R j),
          heldCutMemberWeight (R j) v * ((F j).returnExcess w.1 w.2 (s j) v)^2) ≤ B := by
  classical
  let F := fun j => (held_shell_forest_exists (R j) hN).choose
  have root (j) (l : WilsonFreeHistoryLink N a n) (hm) :
      (F j).rootVertex l.2.1 = (F j).rootVertex (forward a l.2.1 l.2.2) :=
    (held_shell_forest_exists (R j) hN).choose_spec.2 l hm
  refine ⟨F,root,?_⟩
  obtain ⟨good,gm,mass,pay⟩ := held_return_family_thermal_good_source cuts R F anchor
    (fun j => heldCutCycleMembers (F j)) (fun j => heldCutMemberWeight (R j))
    (fun _ _ _ _ => Nat.cast_nonneg _)
    (fun j _ v hv => by
      have h := (Finset.mem_filter.mp hv).1
      unfold heldCutMembers at h
      exact root j v.1 (Finset.mem_filter.mp h).2) hn hβ
  refine ⟨good,gm,mass,?_⟩
  intro w hw
  have eq (j : J) := held_cut_charge_off_parents (F j) w.1 w.2 (anchor j).castSucc
  simpa only [eq] using pay w hw


/-- The canonical chart covers every parent and every closing link
of an actual held shell forest. -/
theorem held_stencil_shell_cycles_zero_displacement
    (i : Fin (N+1)) (S : Finset (Tile a n)) (origin : Row a n) (R r : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox origin R e.1) (room : i.val+r < N)
    (thin : 2*(R+r+1)+1 < n.val) (hn : 2 ≤ n.val)
    (F : HeldShellForest (pinnedStencilShell i S r))
    (parents : ∀ v, F.depth v ≠ 0 →
      ((F.link v).1.succ,(F.link v).2) ∈ pinnedHeldCollar (pinnedStencilShell i S r))
    (roots : ∀ l : WilsonFreeHistoryLink N a n,
      (l.1.succ,l.2) ∈ pinnedHeldCollar (pinnedStencilShell i S r) →
        F.rootVertex l.2.1 = F.rootVertex (forward a l.2.1 l.2.2)) :
    ∀ l : WilsonFreeHistoryLink N a n,
      (l.1.succ,l.2) ∈ pinnedHeldCollar (pinnedStencilShell i S r) →
      ∀ d, signedAxisDisplacement (F.spatialCycle l) d = 0 := by
  classical
  obtain ⟨b,hb⟩ := pinned_stencil_shell_nonwrapping_base i S origin R r seed room thin
  have chart (l : WilsonFreeHistoryLink N a n)
      (held : (l.1.succ,l.2) ∈ pinnedHeldCollar (pinnedStencilShell i S r)) :
      (l.2.1 l.2.2-b l.2.2).val+1 < n.val := by
    obtain ⟨k,hk,hm⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp held).1
    exact (hb k hk (l.1.succ,l.2) hm l.2.2).2
  intro l held
  exact F.spatial_cycle_zero_displacement_of_chart b hn
    (fun v hv => chart (F.link v) (parents v hv)) l (roots l held) (chart l held)

/-- With zero lifted winding, the receipt estimate pays the entire
based-link discrepancy. -/
theorem HeldShellForest.returnExcess_eq_chord_of_zero_displacement
    (F : HeldShellForest R) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s : Fin (N+1)) (v : {v // wilsonShellInterior R v})
    (zero : ∀ d, signedAxisDisplacement (F.spatialCycle v.1) d = 0) :
    F.returnExcess p q s v =
      returnChord
        (F.basedLink (fun u => pinnedHistoryLink p q (u.1.1.succ,u.1.2)) v).1
        (F.basedLink (fun u => pinnedHistoryLink p q (u.1.1.succ,u.1.2)) v).2 := by
  unfold HeldShellForest.returnExcess
  rw [signed_return_normal_word_empty_of_zero_displacement _ zero]
  simp only [travel,show returnChord 1 1 = 0 by simp [returnChord],sub_zero]
  exact max_eq_right (returnChord_nonneg _ _)

/-- The receipt load of the canonical held forests pays the full
based chord on every selected nonwrapping stencil shell. The good
event and the prices use the original stationary two-history law. -/
theorem wilson_held_stencil_cuts_good_source {J : Type*} (cuts : Finset J)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (origin : Row a n) (R₀ : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox origin R₀ e.1)
    (radius : J → ℕ) (anchor : J → Fin N)
    (room : ∀ j ∈ cuts, i.val+radius j < N)
    (thin : ∀ j ∈ cuts, 2*(R₀+radius j+1)+1 < n.val)
    (hN : 0 < N) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) :
    let R := fun j => pinnedStencilShell i S (radius j)
    ∃ F : ∀ j, HeldShellForest (R j),
      let s := fun j => (anchor j).castSucc
      let B := 1+16*wilsonVacuumLocalThermalConstant a *
        (∑ r, heldReturnReceiptLoad cuts R F s (fun j => heldCutCycleMembers (F j))
          (fun j => heldCutMemberWeight (R j)) r)
      ∃ good : Set (PairedHistory N a n), MeasurableSet good ∧
        (1/2:ℝ) ≤ (wilsonStationaryPairPathLaw β N).real good ∧
        ∀ w ∈ good, β*(∑ j ∈ cuts, ∑ v ∈ heldCutMembers (R j),
          let h := (F j).basedLink (fun u => pinnedHistoryLink w.1 w.2 (u.1.1.succ,u.1.2)) v
          heldCutMemberWeight (R j) v * (returnChord h.1 h.2)^2) ≤ B := by
  classical
  intro R
  let F := fun j => (held_shell_forest_exists (R j) hN).choose
  have Fparents (j) (v) (hv) :
      (((F j).link v).1.succ,((F j).link v).2) ∈ pinnedHeldCollar (R j) :=
    (held_shell_forest_exists (R j) hN).choose_spec.1 v hv
  have Froot (j) (l : WilsonFreeHistoryLink N a n) (hm) :
      (F j).rootVertex l.2.1 = (F j).rootVertex (forward a l.2.1 l.2.2) :=
    (held_shell_forest_exists (R j) hN).choose_spec.2 l hm
  refine ⟨F,?_⟩
  let s := fun j => (anchor j).castSucc
  obtain ⟨good,gm,mass,pay⟩ := held_return_family_thermal_good_source cuts R F anchor
    (fun j => heldCutCycleMembers (F j)) (fun j => heldCutMemberWeight (R j))
    (fun _ _ _ _ => Nat.cast_nonneg _)
    (fun j _ v hv => Froot j v.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
    hn hβ
  refine ⟨good,gm,mass,?_⟩
  intro w hw
  refine le_trans (le_of_eq ?_) (pay w hw)
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [held_cut_charge_off_parents]
  apply Finset.sum_congr rfl
  intro v hv
  have ho : (v.1.1.succ,v.1.2) ∈ pinnedHeldCollar (R j) := (Finset.mem_filter.mp hv).2
  have z := held_stencil_shell_cycles_zero_displacement i S origin R₀ (radius j)
    seed (room j hj) (thin j hj) hn (F j) (Fparents j) (Froot j) v.1 ho
  rw [(F j).returnExcess_eq_chord_of_zero_displacement w.1 w.2 (s j) v z]


/-- Assign a cost to each held member using its actual time address.
Each original cut incidence pays once, even when the same member
appears in several crossing plaquettes. -/
theorem held_member_sum_eq_weighted (hn : 2 ≤ n.val) (R : Finset (PinnedLink N a n))
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (c : {v // wilsonShellInterior R v} → ℝ) :
    let cost (v : PinnedLink N a n) := Fin.cases (fun _ => 0)
      (fun j e => if hm : wilsonShellInterior R (j,e) then c ⟨(j,e),hm⟩ else 0) v.1 v.2
    pinnedContourMemberSum R cost =
      ∑ v ∈ heldCutMembers R, heldCutMemberWeight R v * c v := by
  classical
  intro cost
  let tagged (v : {v // wilsonShellInterior R v}) : PinnedLink N a n := (v.1.1.succ,v.1.2)
  let W (v : PinnedLink N a n) : ℝ :=
    ((pinnedCutInteractions R).filter fun k => v ∈ pinnedInteractionSupport k).card
  let H := pinnedHeldCollar R
  have covered : (heldCutMembers R).image tagged = H := by
    ext v
    constructor
    · rintro h
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hm).2
    · rcases v with ⟨t,e⟩
      induction t using Fin.cases with
      | zero =>
        intro h
        exact (noParent e (Finset.mem_inter.mp h).2).elim
      | succ j =>
        intro h
        let m : {v // wilsonShellInterior R v} := ⟨(j,e),(Finset.mem_inter.mp h).2⟩
        exact Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have inj : Function.Injective tagged := by
    intro v w h
    apply Subtype.ext
    have time : v.1.1 = w.1.1 := Fin.succ_injective _ (congrArg Prod.fst h)
    have tile : v.1.2 = w.1.2 := congrArg (fun z : PinnedLink N a n => z.2) h
    exact Prod.ext time tile
  have vanish (v : PinnedLink N a n) (hv : v ∉ H) : W v*cost v = 0 := by
    by_cases h : ∃ k ∈ pinnedCutInteractions R, v ∈ pinnedInteractionSupport k
    · have off : v ∉ R := by
        intro vr
        obtain ⟨k,hk,hv'⟩ := h
        exact hv (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨k,hk,hv'⟩,vr⟩)
      rcases v with ⟨t,e⟩
      induction t using Fin.cases with
      | zero => simp [cost]
      | succ j => simp [cost,wilsonShellInterior,off]
    · have empty : (pinnedCutInteractions R).filter (fun k => v ∈ pinnedInteractionSupport k) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        exact h ⟨k,(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2⟩
      simp [W,empty]
  rw [pinned_contour_member_sum_eq_support_sum hn R noVacuum]
  have move :
      (∑ k ∈ pinnedCutInteractions R,∑ v ∈ pinnedInteractionSupport k,cost v) =
        ∑ v,W v*cost v := by
    calc
      _ = ∑ k ∈ pinnedCutInteractions R, ∑ v : PinnedLink N a n,
          if v ∈ pinnedInteractionSupport k then cost v else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_filter]
        have e : Finset.univ.filter (fun v => v ∈ pinnedInteractionSupport k) =
            pinnedInteractionSupport k := by ext v; simp
        rw [e]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [move,← Finset.sum_subset (Finset.subset_univ H) (fun v _ hv => vanish v hv),← covered,
    Finset.sum_image (fun _ _ _ _ e => inj e)]
  apply Finset.sum_congr rfl
  intro v _
  have hv : wilsonShellInterior R (v.1.1,v.1.2) := v.2
  simp only [W,heldCutMemberWeight,cost,tagged,Fin.cases_succ,dif_pos hv]

/-- The linear held bill uses exactly the same weights as the squared
receipt load. Both are sums over the original cut incidences. -/
theorem held_shell_based_return_bill_eq_weighted_chords
    (hn : 2 ≤ n.val) (β : ℝ) (R : Finset (PinnedLink N a n))
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (F : HeldShellForest R) (x : ShellInteriorField R) :
    heldShellBasedReturnBill β R F x =
      4*β * ∑ v ∈ heldCutMembers R,
        heldCutMemberWeight R v * returnChord (F.basedLink x v).1 (F.basedLink x v).2 := by
  classical
  unfold heldShellBasedReturnBill
  let c := fun v => β * returnChord (F.basedLink x v).1 (F.basedLink x v).2
  change 4 * pinnedContourMemberSum R (fun v => Fin.cases (fun _ => 0)
      (fun j e => if hm : wilsonShellInterior R (j,e) then c ⟨(j,e),hm⟩ else 0) v.1 v.2) = _
  rw [held_member_sum_eq_weighted hn R noParent noVacuum c]
  simp_rw [c,show ∀ W d : ℝ, W*(β*d) = β*(W*d) by intro W d; ring, ← Finset.mul_sum]
  ring

/-- Apply the boxed cut estimate in the actual held-forest frame.
All gauges on the free arcs disappear from the cost. The remaining
curvature prices are those of the original stationary source. -/
theorem wilson_box_selected_action_le_weighted_based_squares_and_curvature
    (hn : 2 ≤ n.val) {β ρ : ℝ} (hβ : 0 ≤ β) (ρ0 : 0 < ρ)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (noParent : 0 ∉ times) (buffer : Fin.last N ∉ times)
    (w : PairedHistory N a n) :
    let R := pinnedBoxRegion times box
    ∀ F : HeldShellForest R,
    let x := ((joinStationaryShell R).symm w).1
    |selectedShellLogAction β R F.frame w| ≤
      ((1+ρ⁻¹)*β)*(∑ v ∈ heldCutMembers R, heldCutMemberWeight R v *
        (returnChord (F.basedLink x v).1 (F.basedLink x v).2)^2) +
      (β*ρ) * ∑ k ∈ pinnedCutInteractions R,pinnedPairPlaquettePrice w.1 w.2 k := by
  classical
  intro R F x
  let y := ((joinStationaryShell R).symm w).2
  let z := repaintPairedHistory (F.frame x)⁻¹ w
  have p0 (e : Tile a n) : (0,e) ∉ R := fun h => noParent (Finset.mem_filter.mp h).2.1
  have v0 : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R := by
    intro hv
    obtain ⟨v,hm,hr⟩ := (Finset.mem_filter.mp hv).2.1
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hm
    exact buffer (Finset.mem_filter.mp hr).2.1
  let c := fun v : {v // wilsonShellInterior R v} =>
    ((1+ρ⁻¹)*β)*(returnChord (F.basedLink x v).1 (F.basedLink x v).2)^2
  have framed (v : {v // wilsonShellInterior R v}) :
      pinnedExchangeChord z.1 z.2 (v.1.1.succ,v.1.2) =
        returnChord (F.basedLink x v).1 (F.basedLink x v).2 := by
    have join : joinStationaryShell R (x,y) = w := (joinStationaryShell R).apply_symm_apply w
    have h := held_shell_framed_occurrence_chord R F x y v
    dsimp only at h
    rw [join] at h
    exact h
  have cost (v : PinnedLink N a n) :
      (if v ∈ R then ((1+ρ⁻¹)*β)*(pinnedExchangeChord z.1 z.2 v)^2 else 0) =
      Fin.cases (fun _ => (0:ℝ))
        (fun j e => if hm : wilsonShellInterior R (j,e) then c ⟨(j,e),hm⟩ else 0) v.1 v.2 := by
    rcases v with ⟨t,e⟩
    induction t using Fin.cases with
    | zero => simp [p0 e]
    | succ j =>
      by_cases h : wilsonShellInterior R (j,e)
      · have hm : (j.succ,e) ∈ R := h
        simp only [if_pos hm,Fin.cases_succ,dif_pos h,c,framed ⟨(j,e),h⟩]
      · have hm : (j.succ,e) ∉ R := h
        simp only [if_neg hm,Fin.cases_succ,dif_neg h]
  have A := pinned_box_contour_action_le_weighted_held_squares_and_curvature hβ ρ0 z.1 z.2 times box buffer
  change |selectedShellLogAction β R F.frame w| ≤ pinnedContourMemberSum R
    (fun v => if v ∈ R then ((1+ρ⁻¹)*β)*(pinnedExchangeChord z.1 z.2 v)^2 else 0) +
      (β*ρ)*∑ k ∈ pinnedCutInteractions R,pinnedPairPlaquettePrice z.1 z.2 k at A
  have priceEq (k : PinnedInteraction N a n) :
      pinnedPairPlaquettePrice z.1 z.2 k = pinnedPairPlaquettePrice w.1 w.2 k :=
    pinned_pair_plaquette_price_repaint (F.frame x)⁻¹ w k
  simp_rw [cost,held_member_sum_eq_weighted hn R p0 v0 c,priceEq] at A
  simp_rw [c,show ∀ W d : ℝ, W*(((1+ρ⁻¹)*β)*d) = ((1+ρ⁻¹)*β)*(W*d) by intro W d; ring, ← Finset.mul_sum] at A
  exact A

/-- Apply the boxed cut estimate in the actual held-forest frame.
All gauges on the free arcs disappear from the cost. The remaining
curvature prices are those of the original stationary source. -/
theorem wilson_box_selected_action_le_based_squares_and_curvature
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (noParent : 0 ∉ times) (buffer : Fin.last N ∉ times)
    (w : PairedHistory N a n) :
    let R := pinnedBoxRegion times box
    ∀ F : HeldShellForest R,
    let x := ((joinStationaryShell R).symm w).1
    |selectedShellLogAction β R F.frame w| ≤
      2*β*(∑ v ∈ heldCutMembers R, heldCutMemberWeight R v *
        (returnChord (F.basedLink x v).1 (F.basedLink x v).2)^2) +
      β * ∑ k ∈ pinnedCutInteractions R,pinnedPairPlaquettePrice w.1 w.2 k := by
  simpa only [inv_one,one_add_one_eq_two,mul_one,one_mul] using
    wilson_box_selected_action_le_weighted_based_squares_and_curvature
      (ρ := 1) hn hβ zero_lt_one times box noParent buffer w

set_option maxHeartbeats 1350000 in
/-- The held cycles lie beyond the earlier cut data when two layers
fit between the boxes. Their incidence weights pay the full held
return charge because every tree link has already matched exactly. -/
theorem wilson_box_survivor_held_front_charge (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 < β)
    (times : ℕ → Finset (Fin (N+1))) (box : ℕ → Flat a → Finset (Per n)) (k : ℕ)
    (time : ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N)
    (past : ∀ r < k, pinnedContourGrow (pinnedContourGrow (pinnedBoxRegion (times r) (box r))) ⊆
      pinnedBoxRegion (times k) (box k))
    (F : ∀ r, HeldShellForest (pinnedBoxRegion (times r) (box r))) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
      let members := heldCutCycleMembers (F k)
      let A := fun r => selectedShellLogAction β (R r) (F r).frame
      let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (A r w)|
      let H := fun w => let x := ((joinStationaryShell (R k)).symm w).1
        ∑ v ∈ heldCutMembers (R k), heldCutMemberWeight (R k) v *
          (returnChord ((F k).basedLink x v).1 ((F k).basedLink x v).2)^2
      ∃ room : ∀ v : members, v.1.1.1.val+1 < N,
        let l := fun v : members => (plane a 1 v.1.1.2.1,v.1.1.2.2.val)
        let Y := fun v : members => firstHistoryMiddleWindow v.1.1.1 (room v)
        let d := fun v => ((Orient.through (l v)).card : ℝ)
        let c := fun v : members => heldCutMemberWeight (R k) v.1 / d v
        let M := fun v w => d v-‖Orient.sq (Y v w) (l v)‖ +
          (d v-‖Orient.sq (Y v (swapPairedHistory w)) (l v)‖)
        let G := fun v : members => heldLinkStapleArcGap (F k) v.1.1.1 (room v) v.1.1.2
        let slow := ∑ v : members, c v * (6*β*(∫ w,W w*M v w ∂μ)+3*β*(∫ w,W w*G v w ∂μ))
        β*(∫ w,W w*H w ∂μ) ≤
          12*max (2*Radial.K) 2*(∑ v : members,c v)*(∫ w,W w ∂μ)+slow := by
  classical
  intro R μ members A W H
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le N
  let address := fun v : members => (v.1.1.1.succ,v.1.1.2)
  have touch (v : members) : ∃ i ∈ pinnedCutInteractions (R k), address v ∈ pinnedInteractionSupport i := by
    have hm : v.1 ∈ heldCutMembers (R k) := (Finset.mem_filter.mp v.2).1
    have h : address v ∈ pinnedHeldCollar (R k) := (Finset.mem_filter.mp hm).2
    exact Finset.mem_biUnion.mp (Finset.mem_inter.mp h).1
  let room := fun v : members => show v.1.1.1.val+1 < N from by
    obtain ⟨i,hi,hv⟩ := touch v
    exact (pinned_box_cut_time_buffer (times k) (box k) time i hi (address v) hv).2
  refine ⟨room,?_⟩
  intro l Y d c M G slow
  let h := fun (v : members) (w : PairedHistory N a n) =>
    let q := (F k).basedLink (((joinStationaryShell (R k)).symm w).1) v.1
    (returnChord q.1 q.2)^2
  have dpos (v : members) : 0 < d v := by
    dsimp [d]
    exact_mod_cast (Orient.through_nonempty (l v)).card_pos
  have p (v : members) : β*(heldCutMemberWeight (R k) v.1*(∫ w,W w*h v w ∂μ)) ≤
      12*max (2*Radial.K) 2*c v*(∫ w,W w ∂μ) +
        c v*(6*β*(∫ w,W w*M v w ∂μ)+3*β*(∫ w,W w*G v w ∂μ)) := by
    obtain ⟨i,hi,hv⟩ := touch v
    have fresh (r) (hr : r < k) : address v ∉ pinnedContourGrow (R r) :=
      pinned_cut_member_outside_earlier_growth (R r) (R k) (past r hr) i hi (address v) hv
    have raw := wilson_ordered_exchange_survivor_held_link_chord hn hβ R F k v.1.1.1
      (room v) v.1.1.2 v.1.2 fresh
    change d v*β*(∫ w,W w*h v w ∂μ) ≤ 12*max (2*Radial.K) 2*(∫ w,W w ∂μ)+
      6*β*(∫ w,W w*M v w ∂μ)+3*β*(∫ w,W w*G v w ∂μ) at raw
    have c0 : 0 ≤ c v := div_nonneg (Nat.cast_nonneg _) (dpos v).le
    have cancel : c v*d v = heldCutMemberWeight (R k) v.1 := div_mul_cancel₀ _ (dpos v).ne'
    calc
      _ = c v*(d v*β*(∫ w,W w*h v w ∂μ)) := by rw [← cancel]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left raw c0).trans_eq (by ring)
  have wb (r) : BM (A r) := selected_shell_log_action_bm hβ.le _ _ (F r).continuous_frame.measurable
  have wB : BM W := by
    refine ⟨Finset.measurable_prod _ (fun r _ => (continuous_contourOdds.measurable.comp (wb r).1).abs),
      1,fun w => ?_⟩
    rw [abs_of_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
      (fun _ _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le))
  have hI (v : members) : Integrable (fun w => W w*h v w) μ := by
    let b := fun x : ShellInteriorField (R k) => (F k).basedLink x v.1
    have bc : Continuous b := by
      unfold b HeldShellForest.basedLink
      exact (((F k).continuous_transport v.1.1.2.1).mul (continuous_apply _)).mul
        ((F k).continuous_transport (forward a v.1.1.2.1 v.1.1.2.2)).inv
    have lift : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
      continuous_subtype_val.comp Orient.lift_cont
    have hc := (((lift.comp bc.fst).sub (lift.comp bc.snd)).norm.pow 2)
    obtain ⟨C,hC⟩ := (isCompact_univ.image hc.abs).bddAbove
    have hb : BM (h v) := by
      refine ⟨hc.measurable.comp (measurable_fst.comp (joinStationaryShell (R k)).symm.measurable),C,fun w => ?_⟩
      exact hC ⟨((joinStationaryShell (R k)).symm w).1,Set.mem_univ _,rfl⟩
    exact (wB.mul hb).int
  have count (w : PairedHistory N a n) : W w*H w =
      ∑ v : members, heldCutMemberWeight (R k) v.1*(W w*h v w) := by
    let x := ((joinStationaryShell (R k)).symm w).1
    have reduce : H w = ∑ v ∈ members, heldCutMemberWeight (R k) v *
        (returnChord ((F k).basedLink x v).1 ((F k).basedLink x v).2)^2 :=
      (held_cut_chord_off_parents (F k) x).symm
    rw [reduce]
    rw [← Finset.sum_coe_sort,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    dsimp [h]
    ring
  simp_rw [count]
  rw [integral_finsetSum _ (fun v _ => (hI v).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun v _ => p v).trans_eq ?_
  rw [Finset.sum_add_distrib]
  unfold slow
  simp_rw [mul_assoc (12*max (2*Radial.K) 2),← Finset.mul_sum,Finset.sum_mul]

private theorem wilson_box_held_occurrence_exists (times : Finset (Fin (N+1)))
    (box : Flat a → Finset (Per n)) (parent : 0 ∉ times) (buffer : Fin.last N ∉ times)
    (i : pinnedCutInteractions (pinnedBoxRegion times box)) :
    let R := pinnedBoxRegion times box
    ∃ v : {v // wilsonShellInterior R v},
      (v.1.1.succ,v.1.2) ∈ pinnedInteractionSupport i.1 ∧
      (∀ u ∈ pinnedInteractionSupport i.1, u ∈ R → u = (v.1.1.succ,v.1.2)) ∧
      ∀ (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
        (β ρ : ℝ), 0 ≤ β → 0 < ρ →
          |pinnedInteractionLogCharge β p q R i.1| ≤
            (1+ρ⁻¹)*(β*(pinnedExchangeChord p q (v.1.1.succ,v.1.2))^2) +
            ρ*(β*pinnedPairPlaquettePrice p q i.1) := by
  intro R
  obtain ⟨⟨t,e⟩,inc,held,only,bound⟩ := pinned_box_crossing_held_link times box buffer i.1 i.2
  induction t using Fin.cases with
  | zero => exact (parent (Finset.mem_filter.mp held).2.1).elim
  | succ j => exact ⟨⟨(j,e),held⟩,inc,only,bound⟩

/-- The unique held address of a straddling plaquette of the box. -/
def wilsonBoxHeldOccurrence (times : Finset (Fin (N+1)))
    (box : Flat a → Finset (Per n)) (parent : 0 ∉ times) (buffer : Fin.last N ∉ times)
    (i : pinnedCutInteractions (pinnedBoxRegion times box)) :
    {v // wilsonShellInterior (pinnedBoxRegion times box) v} :=
  (wilson_box_held_occurrence_exists times box parent buffer i).choose

/-- Summing over actual straddlers is exactly the weighted sum over
their held links. Two plaquettes meeting the same link still contribute
two occurrences. -/
theorem wilson_box_held_occurrence_sum (hn : 2 ≤ n.val) (times : Finset (Fin (N+1)))
    (box : Flat a → Finset (Per n)) (parent : 0 ∉ times) (buffer : Fin.last N ∉ times) :
    let R := pinnedBoxRegion times box
    ∀ f : {v // wilsonShellInterior R v} → ℝ,
      (∑ i : pinnedCutInteractions R, f (wilsonBoxHeldOccurrence times box parent buffer i)) =
        ∑ v ∈ heldCutMembers R, heldCutMemberWeight R v*f v := by
  classical
  intro R f
  have noParent (e : Tile a n) : (0,e) ∉ R := fun h => parent (Finset.mem_filter.mp h).2.1
  have noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R := by
    intro h
    obtain ⟨v,inc,held⟩ := (Finset.mem_filter.mp h).2.1
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp inc
    exact buffer (Finset.mem_filter.mp held).2.1
  let cost (v : PinnedLink N a n) : ℝ := Fin.cases (motive := fun _ => Tile a n → ℝ) (fun _ => 0) (fun j e =>
    if h : wilsonShellInterior R (j,e) then f ⟨(j,e),h⟩ else 0) v.1 v.2
  have eq : pinnedContourMemberSum R cost = _ :=
    held_member_sum_eq_weighted hn R noParent noVacuum f
  rw [← eq,pinned_contour_member_sum_eq_support_sum hn R noVacuum,
    ← Finset.sum_coe_sort (pinnedCutInteractions R) (fun k => ∑ v ∈ pinnedInteractionSupport k,cost v)]
  apply Finset.sum_congr rfl
  intro i _
  let v := wilsonBoxHeldOccurrence times box parent buffer i
  let address : PinnedLink N a n := (v.1.1.succ,v.1.2)
  have h := (wilson_box_held_occurrence_exists times box parent buffer i).choose_spec
  change f v = ∑ u ∈ pinnedInteractionSupport i.1,cost u
  rw [Finset.sum_eq_single_of_mem address h.1]
  · have hv : wilsonShellInterior R (v.val.1,v.val.2) := v.2
    simp only [cost,address,Fin.cases_succ,dif_pos hv]
    exact congrArg f (Subtype.ext (Prod.eta v.1).symm)
  · intro u inc ne
    have off : u ∉ R := fun hu => ne (h.2.1 u inc hu)
    rcases u with ⟨s,e⟩
    induction s using Fin.cases with
    | zero => rfl
    | succ j =>
      have h : ¬ wilsonShellInterior R (j,e) := off
      simp only [cost,Fin.cases_succ,dif_neg h]

/-- The restriction to non-parent crossings uses the same incidence
weights as the family of held Wilson returns. -/
theorem wilson_box_held_cycle_occurrence_sum (hn : 2 ≤ n.val) (times : Finset (Fin (N+1)))
    (box : Flat a → Finset (Per n)) (parent : 0 ∉ times) (buffer : Fin.last N ∉ times) :
    let R := pinnedBoxRegion times box
    let hold := wilsonBoxHeldOccurrence times box parent buffer
    ∀ (F : HeldShellForest R) (f : {v // wilsonShellInterior R v} → ℝ),
      (∑ i ∈ (Finset.univ : Finset (pinnedCutInteractions R)).filter
        (fun i => (hold i).1 ∉ F.parentOccurrences), f (hold i)) =
        ∑ v ∈ heldCutCycleMembers F, heldCutMemberWeight R v*f v := by
  classical
  intro R hold F f
  have h := wilson_box_held_occurrence_sum hn times box parent buffer
    (fun v => if v.1 ∉ F.parentOccurrences then f v else 0)
  unfold heldCutCycleMembers
  rw [Finset.sum_filter,Finset.sum_filter]
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp [R]

/-- The squared discrepancy of a held link after transport to the
common forest root. -/
def heldBasedChordSq (F : HeldShellForest R) (v : {v // wilsonShellInterior R v})
    (w : PairedHistory N a n) : ℝ :=
  let x := ((joinStationaryShell R).symm w).1
  (returnChord (F.basedLink x v).1 (F.basedLink x v).2)^2

/-- A held discrepancy reads the two actual histories on one closed
spacetime return. In particular the time labels are those of the link,
rather than those of a reference slice. -/
theorem held_based_chord_sq_eq_native_cycle (F : HeldShellForest R)
    (v : {l // wilsonShellInterior R l}) (noWrapTime : N < n.val)
    (root : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2))
    (z : PairedHistory N a n) :
    let start := plane a 0 (F.rootVertex v.1.2.1)
    let read := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) start (F.nativeCycle v.1)
    heldBasedChordSq F v z = (returnChord read.1 read.2)^2 := by
  intro start read
  change _ = (returnChord
    (travel (HeldShellForest.nativeHistoryLinks z.1 z.2) start (F.nativeCycle v.1)).1
    (travel (HeldShellForest.nativeHistoryLinks z.1 z.2) start (F.nativeCycle v.1)).2)^2
  rw [(F.native_cycle_reads_based_link z.1 z.2 noWrapTime v root).2]
  rfl

/-- Read the fine stationary fields along the actual substituted edges
of one translated integer cover. -/
def refinedWilsonCoverLinks (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf) : Links ℤ WilsonPairedLink :=
  pullReturnField ((sigma.mat^m).mulVec) (substitutionReturnPath sigma m)
    (fun e => HeldShellForest.nativeHistoryLinks z.1 z.2 (exchangeTorusSite nf (t+e.1),e.2))

theorem refined_wilson_cover_travel (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf) (x : Cover) (w : Walk) :
    travel (refinedWilsonCoverLinks sigma m t z) x w =
      travel (HeldShellForest.nativeHistoryLinks z.1 z.2) (exchangeTorusSite nf (t+(sigma.mat^m).mulVec x))
        (refineReturnWalk (substitutionReturnPath sigma m) w) := by
  unfold refinedWilsonCoverLinks
  rw [refine_return_travel _ _ (substitution_cover_endpoint sigma m)]
  let V := HeldShellForest.nativeHistoryLinks z.1 z.2
  let lift (e : Edge Cover) := V (exchangeTorusSite nf e.1,e.2)
  let path := refineReturnWalk (substitutionReturnPath sigma m) w
  exact (cover_travel_shift_links lift t ((sigma.mat^m).mulVec x) path).trans
    (exchange_torus_travel_links nf V (t+(sigma.mat^m).mulVec x) path)

/-- The same native shell history, read through the integer chart at
any Pisot refinement depth. Every coarse link is an ordered fine
Wilson transport in the chronological frame. -/
def refinedWilsonHistory (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf) : PairedHistory N a n :=
  chartedWilsonHistory b (refinedWilsonCoverLinks sigma m t z)

/-- This identity holds on the actual native bill of the recut history
at every depth. The fine fields are read along the refined closed word. -/
theorem held_based_chord_sq_refined_history (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (F : HeldShellForest R) (b : Row a n) (hn : 2 ≤ n.val)
    (parents : ∀ x, F.depth x ≠ 0 →
      ((F.link x).2.1 (F.link x).2.2-b (F.link x).2.2).val+1 < n.val)
    (v : {l // wilsonShellInterior R l}) (nowrap : (v.1.2.1 v.1.2.2-b v.1.2.2).val+1 < n.val)
    (sameRoot : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2))
    {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf) :
    let root := exchangeTorusSite nf (t+(sigma.mat^m).mulVec (heldIntegerRow b (F.rootVertex v.1.2.1)))
    let path := refineReturnWalk (substitutionReturnPath sigma m) (F.nativeCycle v)
    let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) root path
    heldBasedChordSq F v (refinedWilsonHistory sigma m t b z) = (returnChord u.1 u.2)^2 := by
  intro root path u
  have eq := (F.native_cycle_charted_history b (refinedWilsonCoverLinks sigma m t z)
    hn parents v nowrap sameRoot).2
  rw [refined_wilson_cover_travel] at eq
  change _ = (returnChord
    (travel (HeldShellForest.nativeHistoryLinks z.1 z.2) root path).1
    (travel (HeldShellForest.nativeHistoryLinks z.1 z.2) root path).2)^2
  rw [show travel (HeldShellForest.nativeHistoryLinks z.1 z.2) root path = _ from eq]
  rfl

private theorem held_based_chord_sq_bm (F : HeldShellForest R) (v : {v // wilsonShellInterior R v}) :
    BM (heldBasedChordSq F v) := by
  let read := fun x : ShellInteriorField R => F.basedLink x v
  have rc : Continuous read := by
    unfold read HeldShellForest.basedLink
    exact (((F.continuous_transport v.1.2.1).mul (continuous_apply v)).mul
      ((F.continuous_transport (forward a v.1.2.1 v.1.2.2)).inv))
  have lift : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
    continuous_subtype_val.comp Orient.lift_cont
  let g := fun x : ShellInteriorField R => (returnChord (read x).1 (read x).2)^2
  have gc : Continuous g := ((lift.comp rc.fst).sub (lift.comp rc.snd)).norm.pow 2
  obtain ⟨B,hB⟩ := (isCompact_univ.image gc.abs).bddAbove
  refine ⟨gc.measurable.comp (measurable_fst.comp (joinStationaryShell R).symm.measurable),B,?_⟩
  intro w
  exact hB ⟨((joinStationaryShell R).symm w).1,Set.mem_univ _,rfl⟩

/-- Cover receipts for a fine forest circuit pay its actual two-history
held discrepancy. The physical base is the forest root and every
plaquette is charged at its recorded fine address. -/
theorem native_held_cycle_thermal_of_cover_receipts {β : ℝ} (hβ : 1 ≤ β)
    (hn : 2 ≤ n.val) (F : HeldShellForest R)
    (v : {l // wilsonShellInterior R l}) (noWrapTime : N < n.val)
    (root : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2))
    (b : Cover) (base : exchangeTorusSite n b = plane a 0 (F.rootVertex v.1.2.1))
    (cells : List (Cover × Axis × Axis))
    (recorded : ∀ c ∈ cells, (exchangeTorusSite n c.1 a).val < N)
    (pay : ∀ U : CoverConfig SUtwo, returnChord (travel U b (F.nativeCycle v.1)) 1 ≤
      (cells.map fun c => returnChord (travel U c.1 (square c.2.1 c.2.2)) 1).sum)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (W0 : ∀ z, 0 ≤ W z) (W1 : ∀ z, W z ≤ 1) :
    β*(∫ z,W z*heldBasedChordSq F v z ∂wilsonStationaryPairPathLaw β N) ≤
      32*(cells.length:ℝ)^2*wilsonVacuumLocalThermalConstant a := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  let p := F.nativeCycle v.1
  let site := exchangeTorusSite n b
  let address (c : Cover × Axis × Axis) := (exchangeTorusSite n c.1,c.2.1,c.2.2)
  let mapped := cells.map address
  have inside (c : Site n × Axis × Axis) (hc : c ∈ mapped) :
      (c.1 a).val < N ∧ (c.1 a).val+1 < n.val := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    change (exchangeTorusSite n d.1 a).val < N ∧ (exchangeTorusSite n d.1 a).val+1 < n.val
    exact ⟨recorded d hd,by have := recorded d hd; omega⟩
  have charged (U : Config SUtwo n) : SUtwo.price (travel U site p) ≤
      (mapped.length:ℝ)*(mapped.map fun c => SUtwo.price (travel U c.1 (square c.2.1 c.2.2))).sum := by
    apply wilson_return_price_le_square_receipts
    have h := pay (fun e => U (exchangeTorusSite n e.1,e.2))
    simpa only [mapped,site,p,address,List.map_map,Function.comp_def,exchange_torus_travel] using h
  have thermal := wilson_stationary_return_thermal_of_receipts hn hβ site p W wb W1 mapped inside charged
  let T (z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) :=
    travel (stationaryHistoryTorusField z.1 z.2) site p
  let P (z : PairedHistory N a n) := SUtwo.price (T (pairedHistoryFirst z)) + SUtwo.price (T (pairedHistorySecond z))
  have tc : Continuous T :=
    (continuous_travel _ _).comp continuous_stationary_history_torus_field
  have pc : BM P := by
    refine ⟨((SUtwo.continuous_price.comp tc).measurable.comp measurable_paired_history_first).add
      ((SUtwo.continuous_price.comp tc).measurable.comp measurable_paired_history_second),4,?_⟩
    intro z
    have a := SUtwo.price_range (T (pairedHistoryFirst z))
    have b := SUtwo.price_range (T (pairedHistorySecond z))
    unfold P
    rw [abs_of_nonneg (add_nonneg a.1 b.1)]
    linarith only [a.2,b.2]
  have point (z : PairedHistory N a n) : heldBasedChordSq F v z ≤ 4*P z := by
    have eq := held_based_chord_sq_eq_native_cycle F v noWrapTime root z
    dsimp only at eq
    rw [← base,HeldShellForest.travel_pair_projections] at eq
    change heldBasedChordSq F v z = (returnChord (T (pairedHistoryFirst z)) (T (pairedHistorySecond z)))^2 at eq
    let u := T (pairedHistoryFirst z)
    let w := T (pairedHistorySecond z)
    have triangle := returnChord_triangle u 1 w
    rw [returnChord_symm 1 w] at triangle
    have squared := pow_le_pow_left₀ (show 0 ≤ returnChord u w from norm_nonneg _) triangle 2
    rw [eq]
    change (returnChord u w)^2 ≤ 4*(SUtwo.price u+SUtwo.price w)
    nlinarith only [squared,return_chord_identity_sq u,return_chord_identity_sq w,
      sq_nonneg (returnChord u 1-returnChord w 1)]
  have bound := integral_mono (μ := μ) (wb.mul (held_based_chord_sq_bm F v)).int
    ((wb.mul pc).int.const_mul 4) fun z =>
      (mul_le_mul_of_nonneg_left (point z) (W0 z)).trans_eq (by ring)
  rw [integral_const_mul] at bound
  simp only [mapped,List.length_map] at thermal
  change β*(∫ z,W z*P z ∂μ) ≤ 8*(cells.length:ℝ)^2*wilsonVacuumLocalThermalConstant a at thermal
  exact (mul_le_mul_of_nonneg_left bound (zero_le_one.trans hβ)).trans
    ((le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left thermal (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)))

open PisotSpec.Subst in
/-- The shared strip pays for fine forest circuits created at the
current depth, on the original stationary Wilson measure. The same
receipt budget applies at every eligible root. Repeated addresses
with an empty receipt list need no extra charge. -/
theorem pisot_refined_exchange_native_held_thermal (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (u z : List Axis) (b : Cover) (balanced : ab u = ab z) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let upper := u.flatMap (sigma.iter m)
      let lower := z.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ∃ receipts : Edge Cover → List (Cover × Axis × Axis),
        ∀ {β : ℝ}, 1 ≤ β → ∀ (F : HeldShellForest R) (v : {l // wilsonShellInterior R l})
          (x t : Cover), N < n.val → 2 ≤ n.val →
          F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2) →
          exchangeTorusSite n (t+x) = plane a 0 (F.rootVertex v.1.2.1) →
          stop x (F.nativeCycle v.1) = x →
          (∀ e ∈ coverReturnReadLinks x (F.nativeCycle v.1), ∃ i : Fin upper.length,
            e = ((exchangeOccurrence c upper i).2,(exchangeOccurrence c upper i).1) ∨
            e = ((exchangeOccurrence c lower i).2,(exchangeOccurrence c lower i).1)) →
          let E := coverReturnReadLinks x (F.nativeCycle v.1)
          (E.filter fun e => !(receipts e).isEmpty).Nodup →
          (∀ r ∈ E.flatMap receipts, (exchangeTorusSite n (t+r.1) a).val < N) →
          ∀ W : PairedHistory N a n → ℝ, BM W → (∀ y, 0 ≤ W y) → (∀ y, W y ≤ 1) →
            β*(∫ y,W y*heldBasedChordSq F v y ∂wilsonStationaryPairPathLaw β N) ≤
              32*(ε*lambda^m)^2*wilsonVacuumLocalThermalConstant a := by
  intro ε ε0
  obtain ⟨K,levels⟩ := pisot_refined_exchange_covered_walk_receipts sigma pisot irreducible
    lengths u z b balanced ε ε0
  refine ⟨K,fun m hm => ?_⟩
  obtain ⟨receipts,cap,charge⟩ := levels m hm
  refine ⟨receipts,?_⟩
  intro β hβ F v x t noWrapTime hn root base closed covered E distinct recorded W wb W0 W1
  let move (r : Cover × Axis × Axis) := (t+r.1,r.2.1,r.2.2)
  let cells := (E.flatMap receipts).map move
  have inTime (r : Cover × Axis × Axis) (hr : r ∈ cells) : (exchangeTorusSite n r.1 a).val < N := by
    change r ∈ (E.flatMap receipts).map move at hr
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp hr
    rw [← eq]
    exact recorded d hd
  have pay (U : CoverConfig SUtwo) :
      returnChord (travel U (t+x) (F.nativeCycle v.1)) 1 ≤
        (cells.map fun r => returnChord (travel U r.1 (square r.2.1 r.2.2)) 1).sum := by
    have h := charge x (F.nativeCycle v.1) closed covered (fun e => U (t+e.1,e.2))
    simpa only [E,cells,move,List.map_map,Function.comp_def,cover_travel_shift] using h
  have bound := native_held_cycle_thermal_of_cover_receipts hβ hn F v noWrapTime root (t+x)
    base cells inTime pay W wb W0 W1
  have size : (cells.length : ℝ) ≤ ε*lambda^m := by
    simpa only [cells,List.length_map] using cap E distinct
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  exact bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2) (by norm_num)) C0)

private theorem held_based_chord_sq_eq_zero_on_parent (F : HeldShellForest R)
    (v : {v // wilsonShellInterior R v}) (mem : v.1 ∈ F.parentOccurrences) (w : PairedHistory N a n) :
    heldBasedChordSq F v w = 0 := by
  obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp mem
  have h := (Finset.mem_filter.mp hu).2
  have ve : (⟨F.link u,F.held u h⟩ : {v // wilsonShellInterior R v}) = v := Subtype.ext eq
  rw [← ve]
  simp [heldBasedChordSq,F.based_link_parent _ u h,returnChord]

private theorem wilson_box_survivor_weights {β : ℝ} (hβ : 0 ≤ β)
    (R : ℕ → Finset (PinnedLink N a n)) (F : ∀ r, HeldShellForest (R r)) (k : ℕ) :
    let A := fun r => selectedShellLogAction β (R r) (F r).frame
    let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (A r w)|
    BM (A k) ∧ BM W ∧ ∀ w, 0 ≤ W w := by
  intro A W
  have aB (r) : BM (A r) := selected_shell_log_action_bm hβ _ _ (F r).continuous_frame.measurable
  have w0 (w : PairedHistory N a n) : 0 ≤ W w := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have wb : BM W := by
    refine ⟨Finset.measurable_prod _ (fun r _ => (continuous_contourOdds.measurable.comp (aB r).1).abs),
      1,fun w => ?_⟩
    rw [abs_of_nonneg (w0 w)]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
      (fun _ _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le))
  exact ⟨aB k,wb,w0⟩

set_option maxHeartbeats 1300000 in
/-- The same exterior addresses price the absolute signed action for
every balance between the held returns and the exterior curvature. -/
private theorem wilson_box_survivor_signed_bill (hn : 3 ≤ n.val) {β : ℝ}
    (hβ : 0 < β) (times : ℕ → Finset (Fin (N+1))) (box : ℕ → Flat a → Finset (Per n))
    (k : ℕ) (time : ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N)
    (past : ∀ r < k, pinnedContourGrow (pinnedBoxRegion (times r) (box r)) ⊆
      pinnedBoxRegion (times k) (box k)) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let cut := pinnedCutInteractions (R k)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    ∀ F : ∀ r, HeldShellForest (R r),
      let A := fun r => selectedShellLogAction β (R r) (F r).frame
      let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (A r w)|
      let H := fun w => let x := ((joinStationaryShell (R k)).symm w).1
        ∑ v ∈ heldCutMembers (R k), heldCutMemberWeight (R k) v *
          (returnChord ((F k).basedLink x v).1 ((F k).basedLink x v).2)^2
      let t := ∫ w,W w ∂μ
      ∃ (j : cut → Fin N) (room : ∀ i, (j i).val+1 < N) (e : cut → Tile a n),
        (∀ i, ((j i).succ,e i) ∉ R k ∧ ((j i).succ,e i) ∈ pinnedInteractionSupport i.val) ∧
        let l := fun i => (plane a 1 (e i).1,(e i).2.val)
        let Y := fun i => firstHistoryMiddleWindow (j i) (room i)
        let D := fun i w => ((Orient.through (l i)).card-‖Orient.sq (Y i w) (l i)‖) +
          ((Orient.through (l i)).card-‖Orient.sq (Y i (swapPairedHistory w)) (l i)‖)
        let held := β*(∫ w,W w*H w ∂μ)
        let exterior := 2*max (2*Radial.K) 2*(cut.card:ℝ)*t+
          β*(∑ i : cut, ∫ w,W w*D i w ∂μ)
        0 ≤ held ∧ 0 ≤ exterior ∧
          ∀ (ρ : ℝ), 0 < ρ →
            (∫ w,W w*|A k w| ∂μ) ≤ (1+ρ⁻¹)*held+ρ*exterior := by
  classical
  intro R cut μ F A W H t
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le N
  have bfr := pinned_box_cut_time_buffer (times k) (box k) time
  obtain ⟨j,room,e,loc,paid⟩ := wilson_ordered_exchange_survivor_cut_curvature hn hβ R
    (fun r => (F r).frame) (fun r => (F r).continuous_frame.measurable) k past
    (fun i hi v hv _ => bfr i hi v hv)
  refine ⟨j,room,e,loc,?_⟩
  intro l Y D held exterior
  have noParent : (0 : Fin (N+1)) ∉ times k := fun h => by
    have lo := (time 0 h).1
    simp at lo
  have noVacuum : Fin.last N ∉ times k := fun h => by
    have hi := (time (Fin.last N) h).2
    simp at hi
  have point (ρ : ℝ) (ρ0 : 0 < ρ) (w : PairedHistory N a n) : |A k w| ≤
      ((1+ρ⁻¹)*β)*H w+(β*ρ)*∑ i : cut, pinnedPairPlaquettePrice w.1 w.2 i.val := by
    have h := wilson_box_selected_action_le_weighted_based_squares_and_curvature (by omega : 2 ≤ n.val)
      hβ.le ρ0 (times k) (box k) noParent noVacuum w (F k)
    change _ ≤ ((1+ρ⁻¹)*β)*H w+(β*ρ)*∑ i ∈ cut,pinnedPairPlaquettePrice w.1 w.2 i at h
    rw [← Finset.sum_coe_sort cut (fun i => pinnedPairPlaquettePrice w.1 w.2 i)] at h
    exact h
  obtain ⟨aB,wb,w0⟩ := wilson_box_survivor_weights hβ.le R F k
  have ab : BM (fun w => |A k w|) := by
    obtain ⟨C,hC⟩ := aB.2
    exact ⟨aB.1.abs,C,fun w => by simpa only [abs_abs] using hC w⟩
  have hc : Continuous (fun x : ShellInteriorField (R k) =>
      ∑ v ∈ heldCutMembers (R k), heldCutMemberWeight (R k) v *
        (returnChord ((F k).basedLink x v).1 ((F k).basedLink x v).2)^2) := by
    apply continuous_finsetSum
    intro v _
    have read : Continuous (fun x : ShellInteriorField (R k) => (F k).basedLink x v) := by
      unfold HeldShellForest.basedLink
      exact (((F k).continuous_transport v.1.2.1).mul (continuous_apply v)).mul
        ((F k).continuous_transport (forward a v.1.2.1 v.1.2.2)).inv
    have lift : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
      continuous_subtype_val.comp Orient.lift_cont
    exact continuous_const.mul (((lift.comp read.fst).sub (lift.comp read.snd)).norm.pow 2)
  have xb : BM H := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image hc.abs).bddAbove
    refine ⟨hc.measurable.comp (measurable_fst.comp (joinStationaryShell (R k)).symm.measurable),C,?_⟩
    intro w
    exact hC ⟨((joinStationaryShell (R k)).symm w).1,Set.mem_univ _,rfl⟩
  have pI (i : cut) : Integrable (fun w => W w*pinnedPairPlaquettePrice w.1 w.2 i.val) μ := by
    simp_rw [pinned_pair_plaquette_price_eq_receipt]
    have hb : BM (fun w : PairedHistory N a n =>
        heldReturnReceiptPrice w.1 w.2 (pinnedInteractionReceipt i.val)) :=
      held_return_receipt_price_bm (pinnedInteractionReceipt i.val)
    exact (wb.mul hb).int (μ := μ)
  have held0 : 0 ≤ held :=
    mul_nonneg hβ.le (integral_nonneg fun w => mul_nonneg (w0 w)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  have exterior0 : 0 ≤ exterior := by
    have t0 : 0 ≤ t := integral_nonneg w0
    have each (i : cut) (w : PairedHistory N a n) : 0 ≤ D i w :=
      add_nonneg (sub_nonneg.mpr (Orient.sq_norm_le _ _)) (sub_nonneg.mpr (Orient.sq_norm_le _ _))
    exact add_nonneg (mul_nonneg (by positivity) t0)
      (mul_nonneg hβ.le (Finset.sum_nonneg fun i _ => integral_nonneg fun w => mul_nonneg (w0 w) (each i w)))
  refine ⟨held0,exterior0,fun ρ ρ0 => ?_⟩
  have bound (w : PairedHistory N a n) : W w*|A k w| ≤
      ((1+ρ⁻¹)*β)*(W w*H w)+(β*ρ)*(∑ i : cut, W w*pinnedPairPlaquettePrice w.1 w.2 i.val) := by
    refine (mul_le_mul_of_nonneg_left (point ρ ρ0 w) (w0 w)).trans_eq ?_
    rw [← Finset.mul_sum]
    ring
  have ih : Integrable (fun w => W w*H w) μ := (wb.mul xb).int
  have ip := integrable_finsetSum Finset.univ fun i _ => pI i
  have b := integral_mono (μ := μ) (wb.mul ab).int
    ((ih.const_mul ((1+ρ⁻¹)*β)).add (ip.const_mul (β*ρ))) bound
  change (∫ w,W w*|A k w| ∂μ) ≤
    ∫ w,((1+ρ⁻¹)*β)*(W w*H w)+(β*ρ)*(∑ i : cut, W w*pinnedPairPlaquettePrice w.1 w.2 i.val) ∂μ at b
  rw [integral_add (ih.const_mul ((1+ρ⁻¹)*β)) (ip.const_mul (β*ρ)),
    integral_const_mul,integral_const_mul,integral_finsetSum Finset.univ (fun i _ => pI i)] at b
  change β*(∑ i : cut, ∫ w,W w*pinnedPairPlaquettePrice w.1 w.2 i.val ∂μ) ≤
    2*max (2*Radial.K) 2*(cut.card:ℝ)*t+β*(∑ i : cut, ∫ w,W w*D i w ∂μ) at paid
  refine b.trans ?_
  calc
    _ = ((1+ρ⁻¹)*β)*(∫ w,W w*H w ∂μ)+
      ρ*(β*(∑ i : cut, ∫ w,W w*pinnedPairPlaquettePrice w.1 w.2 i.val ∂μ)) := by ring
    _ ≤ ((1+ρ⁻¹)*β)*(∫ w,W w*H w ∂μ)+
      ρ*(2*max (2*Radial.K) 2*(cut.card:ℝ)*t+β*(∑ i : cut, ∫ w,W w*D i w ∂μ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left paid ρ0.le)
    _ = _ := by dsimp [held,exterior]; ring
/-- Optimize the held and exterior bills at their actual values.
In particular an exactly matched held boundary has zero bill. -/
private theorem contour_bill_le_geometric_mean {x held exterior : ℝ}
    (h0 : 0 ≤ held) (e0 : 0 ≤ exterior)
    (bill : ∀ ρ : ℝ, 0 < ρ → x ≤ (1+ρ⁻¹)*held+ρ*exterior) :
    x ≤ held+2*Real.sqrt (held*exterior) := by
  have small (ε : ℝ) (hε : 0 < ε) :
      x ≤ (held+ε)+2*Real.sqrt ((held+ε)*(exterior+ε)) := by
    let u := Real.sqrt (held+ε)
    let v := Real.sqrt (exterior+ε)
    have u0 : 0 < u := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos h0 hε)
    have v0 : 0 < v := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos e0 hε)
    have h := bill (u/v) (div_pos u0 v0)
    have b := add_le_add
      (mul_le_mul_of_nonneg_left (show held ≤ held+ε from le_add_of_nonneg_right hε.le)
        (show 0 ≤ 1+(u/v)⁻¹ by positivity))
      (mul_le_mul_of_nonneg_left (show exterior ≤ exterior+ε from le_add_of_nonneg_right hε.le)
        (by positivity : 0 ≤ u/v))
    refine h.trans (b.trans_eq ?_)
    rw [Real.sqrt_mul (add_nonneg h0 hε.le), ← show u = Real.sqrt (held+ε) from rfl,
      ← show v = Real.sqrt (exterior+ε) from rfl]
    have hu : u^2 = held+ε := Real.sq_sqrt (add_nonneg h0 hε.le)
    have hv : v^2 = exterior+ε := Real.sq_sqrt (add_nonneg e0 hε.le)
    rw [← hu,← hv,inv_div]
    field_simp [u0.ne',v0.ne']; ring
  let g (ε : ℝ) := (held+ε)+2*Real.sqrt ((held+ε)*(exterior+ε))
  have c : Continuous g := by unfold g; fun_prop
  have t : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)) :=
    c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ (ε : ℝ) in 𝓝[>] (0:ℝ), x ≤ g ε := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with ε hε
    exact small ε hε
  simpa [g] using le_of_tendsto_of_tendsto tendsto_const_nhds t he

private theorem contour_paid_mass_from_shell_bill {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {A W : X → ℝ}
    (aB : BM A) (wb : BM W) (w0 : ∀ w, 0 ≤ W w) {C : ℝ}
    (scaled : (∫ w,W w*|A w| ∂μ) ≤ C*(∫ w,W w ∂μ)) :
    (∫ w,W w ∂μ)*Real.exp (-C) ≤ ∫ w,W w*(1-|contourOdds (A w)|) ∂μ := by
  have ab : BM (fun w => |A w|) := by
    obtain ⟨B,hB⟩ := aB.2
    exact ⟨aB.1.abs,B,fun w => by simpa only [abs_abs] using hB w⟩
  have pay := contour_paid_mass_from_mean (μ := μ) wb ab w0 scaled
  have fastB : BM (fun w => Real.exp (-|A w|)) := by
    refine ⟨aB.1.abs.neg.exp,1,fun w => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have paidB : BM (fun w => 1-|contourOdds (A w)|) := by
    refine ⟨measurable_const.sub (continuous_contourOdds.measurable.comp aB.1).abs,1,fun w => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ((abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)))]
    exact sub_le_self _ (abs_nonneg _)
  rw [mul_comm]
  exact pay.trans (integral_mono (wb.mul fastB).int (wb.mul paidB).int (fun w =>
    mul_le_mul_of_nonneg_left (by linarith only [abs_contourOdds_le (A w)]) (w0 w)))

set_option maxHeartbeats 1500000 in
/-- Optimize before summing over the native crossing plaquettes.
Each exterior charge is paid only by the squared return at its own
held address. Crossings on the forest have zero charge. -/
theorem wilson_box_crossing_action_mean_of_measure {β : ℝ} (hβ : 0 ≤ β)
    (μ : Measure (PairedHistory N a n)) [IsProbabilityMeasure μ]
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (parent : 0 ∉ times) (buffer : Fin.last N ∉ times) :
    let R := pinnedBoxRegion times box
    let cut := pinnedCutInteractions R
    ∀ (F : HeldShellForest R) (W : PairedHistory N a n → ℝ), BM W → (∀ w, 0 ≤ W w) →
      let hold := wilsonBoxHeldOccurrence times box parent buffer
      let active := (Finset.univ : Finset cut).filter (fun i => (hold i).1 ∉ F.parentOccurrences)
      let H (i : cut) := β*(∫ w,W w*heldBasedChordSq F (hold i) w ∂μ)
      let P (i : cut) := β*(∫ w,W w*pinnedPairPlaquettePrice w.1 w.2 i.1 ∂μ)
      (∫ w,W w*|selectedShellLogAction β R F.frame w| ∂μ) ≤
        ∑ i ∈ active, (H i+2*Real.sqrt (H i*P i)) := by
  classical
  intro R cut F W wb W0 hold active H P
  let z := fun w : PairedHistory N a n =>
    repaintPairedHistory (F.frame ((joinStationaryShell R).symm w).1)⁻¹ w
  let logCharge (i : cut) (w : PairedHistory N a n) :=
    pinnedInteractionLogCharge β (z w).1 (z w).2 R i.1
  have intLog (i : cut) : Integrable (fun w => W w*|logCharge i w|) μ :=
    (wb.mul (bm_of_selected_shell_frame R F.frame F.continuous_frame.measurable
      (fun w => |pinnedInteractionLogCharge β w.1 w.2 R i.1|)
      (pinned_interaction_joint_log_charge_continuous hβ R i.1).abs)).int
  have px (i : cut) : BM (fun w : PairedHistory N a n => pinnedPairPlaquettePrice w.1 w.2 i.1) := by
    simp_rw [pinned_pair_plaquette_price_eq_receipt]
    exact held_return_receipt_price_bm (pinnedInteractionReceipt i.1)
  have h0 (i : cut) : 0 ≤ H i :=
    mul_nonneg hβ (integral_nonneg fun w => mul_nonneg (W0 w) (sq_nonneg _))
  have p0 (i : cut) : 0 ≤ P i := by
    apply mul_nonneg hβ
    apply integral_nonneg
    intro w
    change 0 ≤ W w*pinnedPairPlaquettePrice w.1 w.2 i.1
    rw [pinned_pair_plaquette_price_eq_receipt]
    exact mul_nonneg (W0 w) (held_return_receipt_price_nonneg w.1 w.2 _)
  have localMean (i : cut) :
      (∫ w,W w*|logCharge i w| ∂μ) ≤ H i+2*Real.sqrt (H i*P i) := by
    apply contour_bill_le_geometric_mean (h0 i) (p0 i)
    intro ρ hρ
    have point (w : PairedHistory N a n) :
        |logCharge i w| ≤ (1+ρ⁻¹)*(β*heldBasedChordSq F (hold i) w) +
          ρ*(β*pinnedPairPlaquettePrice w.1 w.2 i.1) := by
      let x := ((joinStationaryShell R).symm w).1
      let y := ((joinStationaryShell R).symm w).2
      have frame := held_shell_framed_occurrence_chord R F x y (hold i)
      have join : joinStationaryShell R (x,y) = w := (joinStationaryShell R).apply_symm_apply w
      dsimp only at frame
      rw [join] at frame
      have charge := (wilson_box_held_occurrence_exists times box parent buffer i).choose_spec.2.2
        (z w).1 (z w).2 β ρ hβ hρ
      change |logCharge i w| ≤ (1+ρ⁻¹)*(β*
        (pinnedExchangeChord (z w).1 (z w).2 ((hold i).1.1.succ,(hold i).1.2))^2) +
        ρ*(β*pinnedPairPlaquettePrice (z w).1 (z w).2 i.1) at charge
      rw [show pinnedPairPlaquettePrice (z w).1 (z w).2 i.1 =
        pinnedPairPlaquettePrice w.1 w.2 i.1 from pinned_pair_plaquette_price_repaint (F.frame x)⁻¹ w i.1,
        show pinnedExchangeChord (z w).1 (z w).2 ((hold i).1.1.succ,(hold i).1.2) =
          returnChord (F.basedLink x (hold i)).1 (F.basedLink x (hold i)).2 from frame] at charge
      exact charge
    have hI := (wb.mul (held_based_chord_sq_bm F (hold i))).int (μ := μ)
    have pI := (wb.mul (px i)).int (μ := μ)
    have b := integral_mono (intLog i)
      ((hI.const_mul ((1+ρ⁻¹)*β)).add (pI.const_mul (ρ*β))) fun w =>
        (mul_le_mul_of_nonneg_left (point w) (W0 w)).trans_eq (by simp only [Pi.add_apply]; ring)
    change _ ≤ (∫ w, ((1+ρ⁻¹)*β)*(W w*heldBasedChordSq F (hold i) w) +
      (ρ*β)*(W w*pinnedPairPlaquettePrice w.1 w.2 i.1) ∂μ) at b
    rw [integral_add (hI.const_mul ((1+ρ⁻¹)*β)) (pI.const_mul (ρ*β)),
      integral_const_mul,integral_const_mul] at b
    exact b.trans_eq (by unfold H P; ring)
  have ab := selected_shell_log_action_bm hβ R F.frame F.continuous_frame.measurable
  have absB : BM (fun w => |selectedShellLogAction β R F.frame w|) := by
    obtain ⟨B,hB⟩ := ab.2
    exact ⟨ab.1.abs,B,fun w => by simpa only [abs_abs] using hB w⟩
  have integralBound := integral_mono (wb.mul absB).int
    (integrable_finsetSum Finset.univ (fun i _ => intLog i)) fun w => by
      have eq : selectedShellLogAction β R F.frame w = ∑ i : cut, logCharge i w := by
        unfold selectedShellLogAction pinnedContourLogAction
        rw [← Finset.sum_coe_sort]
      rw [eq,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (W0 w)
  rw [integral_finsetSum Finset.univ (fun i _ => intLog i)] at integralBound
  refine integralBound.trans ((Finset.sum_le_sum fun i _ => localMean i).trans_eq ?_)
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi outside
  have mem : (hold i).1 ∈ F.parentOccurrences := by
    by_contra! h
    exact outside (Finset.mem_filter.mpr ⟨hi,h⟩)
  have zero : H i = 0 := by simp [H,held_based_chord_sq_eq_zero_on_parent F (hold i) mem]
  simp [zero]

/-- Held-link chords at the indexed occurrences of the original
interaction, evaluated in the forest frame selected by this history. -/
def nativeHeldCutChord (R : Finset (PinnedLink N a n)) (F : HeldShellForest R)
    (i : PinnedInteraction N a n) (w : PairedHistory N a n) : ℝ :=
  let z := repaintPairedHistory (F.frame ((joinStationaryShell R).symm w).1)⁻¹ w
  pinnedInteractionMemberSum (fun v => if v ∈ R then pinnedExchangeChord z.1 z.2 v else 0) i

/-- The fine bill retains just the held based returns. In particular,
forest parents contribute zero at every occurrence of their address. -/
theorem native_held_cut_chord_eq_based (R : Finset (PinnedLink N a n))
    (noParent : ∀ e : Tile a n, (0,e) ∉ R) (F : HeldShellForest R)
    (i : PinnedInteraction N a n) (w : PairedHistory N a n) :
    nativeHeldCutChord R F i w = pinnedInteractionMemberSum
      (fun v => Fin.cases (fun _ => 0) (fun j e =>
        if h : wilsonShellInterior R (j,e) then
          if (j,e) ∈ F.parentOccurrences then 0 else Real.sqrt (heldBasedChordSq F ⟨(j,e),h⟩ w)
        else 0) v.1 v.2) i := by
  unfold nativeHeldCutChord
  apply congrArg (fun cost => pinnedInteractionMemberSum cost i)
  funext v
  rcases v with ⟨t,e⟩
  induction t using Fin.cases with
  | zero => simp [noParent e]
  | succ j =>
    by_cases h : wilsonShellInterior R (j,e)
    · let v : {v // wilsonShellInterior R v} := ⟨(j,e),h⟩
      let x := ((joinStationaryShell R).symm w).1
      let y := ((joinStationaryShell R).symm w).2
      have join : joinStationaryShell R (x,y) = w := (joinStationaryShell R).apply_symm_apply w
      have eq := held_shell_framed_occurrence_chord R F x y v
      dsimp only at eq
      rw [join] at eq
      have mem : (j.succ,e) ∈ R := h
      simp only [if_pos mem,Fin.cases_succ,dif_pos h]
      change _ = if v.1 ∈ F.parentOccurrences then 0 else Real.sqrt (heldBasedChordSq F v w)
      rw [eq]
      have sqrt_chord : Real.sqrt (heldBasedChordSq F v w) =
          returnChord (F.basedLink x v).1 (F.basedLink x v).2 :=
        Real.sqrt_sq (norm_nonneg _)
      split_ifs with parent
      · rw [held_based_chord_sq_eq_zero_on_parent F v parent,Real.sqrt_zero] at sqrt_chord
        exact sqrt_chord.symm
      · exact sqrt_chord.symm
    · have mem : (j.succ,e) ∉ R := h
      simp only [if_neg mem,Fin.cases_succ,dif_neg h]

private theorem native_held_cut_chord_sq_bm (R : Finset (PinnedLink N a n))
    (F : HeldShellForest R) (i : PinnedInteraction N a n) :
    BM (fun w => (nativeHeldCutChord R F i w)^2) := by
  classical
  apply bm_of_selected_shell_frame R F.frame F.continuous_frame.measurable
    (fun z => (pinnedInteractionMemberSum
      (fun v => if v ∈ R then pinnedExchangeChord z.1 z.2 v else 0) i)^2)
  apply Continuous.pow _ 2
  have node (j : Fin (N+1)) : Continuous (fun z : PairedHistory N a n =>
      Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j) := by
    induction j using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd
  have held (v : PinnedLink N a n) : Continuous (fun z : PairedHistory N a n =>
      if v ∈ R then pinnedExchangeChord z.1 z.2 v else 0) := by
    by_cases hv : v ∈ R
    · simp only [if_pos hv]
      let lift := fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])
      have lc : Continuous lift := continuous_subtype_val.comp Orient.lift_cont
      unfold pinnedExchangeChord pinnedHistoryLink
      exact ((lc.comp ((continuous_apply v.2).comp (node v.1).snd)).sub
        (lc.comp ((continuous_apply v.2).comp (node v.1).fst))).norm
    · simp only [if_neg hv]
      exact continuous_const
  rcases i with _ | ⟨j,e|f|f⟩
  · exact continuous_const
  · exact (held (j.castSucc,e)).add (held (j.succ,e))
  · exact continuous_finsetSum _ fun k _ => held (j.castSucc,smallFaceMember f k)
  · exact continuous_finsetSum _ fun k _ => held (j.succ,smallFaceMember f k)

/-- The exact fine history action, measured on the whole actual cut.
The local optimization uses each native interaction's own held return
and pure curvature. A split terminal vacuum retains its original bill. -/
def nativeHeldCutActionBill (β : ℝ) (μ : Measure (PairedHistory N a n))
    (R : Finset (PinnedLink N a n)) (F : HeldShellForest R) (W : PairedHistory N a n → ℝ) : ℝ :=
  open Classical in
  ∑ i ∈ pinnedCutInteractions R,
    if i = .inl () then
      ∫ w,W w*|pinnedInteractionLogCharge β
        (repaintPairedHistory (F.frame ((joinStationaryShell R).symm w).1)⁻¹ w).1
        (repaintPairedHistory (F.frame ((joinStationaryShell R).symm w).1)⁻¹ w).2 R i| ∂μ
    else
      let h := pinnedInteractionWeight β i * (∫ w,W w*(nativeHeldCutChord R F i w)^2 ∂μ)
      let p := pinnedInteractionWeight β i * (∫ w,W w*pinnedPairPlaquettePrice w.1 w.2 i ∂μ)
      h+2*Real.sqrt (h*p)

set_option maxHeartbeats 1800000 in
theorem native_held_cut_action_mean {β : ℝ} (hβ : 0 ≤ β)
    (μ : Measure (PairedHistory N a n)) [IsProbabilityMeasure μ]
    (R : Finset (PinnedLink N a n)) (F : HeldShellForest R)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (W0 : ∀ w, 0 ≤ W w) :
    (∫ w,W w*|selectedShellLogAction β R F.frame w| ∂μ) ≤
      nativeHeldCutActionBill β μ R F W := by
  classical
  let z (w : PairedHistory N a n) :=
    repaintPairedHistory (F.frame ((joinStationaryShell R).symm w).1)⁻¹ w
  let charge (i : PinnedInteraction N a n) (w : PairedHistory N a n) :=
    pinnedInteractionLogCharge β (z w).1 (z w).2 R i
  have intLog (i : PinnedInteraction N a n) : Integrable (fun w => W w*|charge i w|) μ :=
    (wb.mul (bm_of_selected_shell_frame R F.frame F.continuous_frame.measurable
      (fun w => |pinnedInteractionLogCharge β w.1 w.2 R i|)
      (pinned_interaction_joint_log_charge_continuous hβ R i).abs)).int
  have ab := selected_shell_log_action_bm hβ R F.frame F.continuous_frame.measurable
  have absB : BM (fun w => |selectedShellLogAction β R F.frame w|) := by
    obtain ⟨B,hB⟩ := ab.2
    exact ⟨ab.1.abs,B,fun w => by simpa only [abs_abs] using hB w⟩
  have integralBound := integral_mono (wb.mul absB).int
    (integrable_finsetSum (pinnedCutInteractions R) (fun i _ => intLog i)) fun w => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (W0 w)
  rw [integral_finsetSum (pinnedCutInteractions R) (fun i _ => intLog i)] at integralBound
  unfold nativeHeldCutActionBill
  refine integralBound.trans (Finset.sum_le_sum fun i hi => ?_)
  split_ifs with vac
  · exact le_rfl
  let c := pinnedInteractionWeight β i
  let D (w : PairedHistory N a n) := nativeHeldCutChord R F i w
  let P (w : PairedHistory N a n) := pinnedPairPlaquettePrice w.1 w.2 i
  have c0 : 0 ≤ c := pinned_interaction_weight_nonneg hβ i
  have p0 (w : PairedHistory N a n) : 0 ≤ P w := by
    unfold P
    rw [pinned_pair_plaquette_price_eq_receipt]
    exact held_return_receipt_price_nonneg w.1 w.2 _
  apply contour_bill_le_geometric_mean
    (mul_nonneg c0 (integral_nonneg (fun w => mul_nonneg (W0 w) (sq_nonneg (D w)))))
    (mul_nonneg c0 (integral_nonneg (fun w => mul_nonneg (W0 w) (p0 w))))
  intro ρ hρ
  have point (w : PairedHistory N a n) :
      |charge i w| ≤ (1+ρ⁻¹)*(c*(D w)^2)+ρ*(c*P w) := by
    have h := pinned_crossing_held_action_bound hβ hρ (z w).1 (z w).2 R i hi vac
    dsimp only at h
    rw [pinned_pair_plaquette_price_repaint] at h
    exact h
  have dI := (wb.mul (native_held_cut_chord_sq_bm R F i)).int (μ := μ)
  have pB : BM P := by
    unfold P
    simp_rw [pinned_pair_plaquette_price_eq_receipt]
    exact held_return_receipt_price_bm (pinnedInteractionReceipt i)
  have pI := (wb.mul pB).int (μ := μ)
  have m := integral_mono (intLog i)
    ((dI.const_mul ((1+ρ⁻¹)*c)).add (pI.const_mul (ρ*c))) fun w =>
      (mul_le_mul_of_nonneg_left (point w) (W0 w)).trans_eq (by simp only [Pi.add_apply]; ring)
  change _ ≤ (∫ w, ((1+ρ⁻¹)*c)*(W w*(D w)^2)+(ρ*c)*(W w*P w) ∂μ) at m
  rw [integral_add (dI.const_mul ((1+ρ⁻¹)*c)) (pI.const_mul (ρ*c)),
    integral_const_mul,integral_const_mul] at m
  exact m.trans_eq (by ring)

/-- The crossing-wise action estimate on the native stationary
Wilson measure. -/
theorem wilson_box_crossing_action_mean {β : ℝ} (hβ : 0 ≤ β)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (parent : 0 ∉ times) (buffer : Fin.last N ∉ times) :
    let R := pinnedBoxRegion times box
    let cut := pinnedCutInteractions R
    ∀ (F : HeldShellForest R) (W : PairedHistory N a n → ℝ), BM W → (∀ w, 0 ≤ W w) →
      let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
      let hold := wilsonBoxHeldOccurrence times box parent buffer
      let active := (Finset.univ : Finset cut).filter (fun i => (hold i).1 ∉ F.parentOccurrences)
      let H (i : cut) := β*(∫ w,W w*heldBasedChordSq F (hold i) w ∂μ)
      let P (i : cut) := β*(∫ w,W w*pinnedPairPlaquettePrice w.1 w.2 i.1 ∂μ)
      (∫ w,W w*|selectedShellLogAction β R F.frame w| ∂μ) ≤
        ∑ i ∈ active, (H i+2*Real.sqrt (H i*P i)) := by
  intro R cut F W wb W0 μ hold active H P
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  exact wilson_box_crossing_action_mean_of_measure hβ μ times box parent buffer F W wb W0

/-- The shell likelihood charge per unit of surviving mass, with one
term per crossing whose held edge is outside the forest. -/
def wilsonBoxCrossingCost (β : ℝ) (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (parent : 0 ∉ times) (buffer : Fin.last N ∉ times)
    (F : HeldShellForest (pinnedBoxRegion times box)) (W : PairedHistory N a n → ℝ)
    (exterior : pinnedCutInteractions (pinnedBoxRegion times box) → ℝ) : ℝ :=
  let cut := pinnedCutInteractions (pinnedBoxRegion times box)
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let hold := wilsonBoxHeldOccurrence times box parent buffer
  let H (i : cut) := β*(∫ w,W w*heldBasedChordSq F (hold i) w ∂μ)
  (∑ i ∈ (Finset.univ : Finset cut).filter (fun i => (hold i).1 ∉ F.parentOccurrences),
    (H i+2*Real.sqrt (H i*exterior i)))/(∫ w,W w ∂μ)

theorem wilson_box_crossing_cost_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (parent : 0 ∉ times) (buffer : Fin.last N ∉ times)
    (F : HeldShellForest (pinnedBoxRegion times box)) (W : PairedHistory N a n → ℝ)
    (W0 : ∀ w, 0 ≤ W w) (exterior : pinnedCutInteractions (pinnedBoxRegion times box) → ℝ) :
    0 ≤ wilsonBoxCrossingCost β times box parent buffer F W exterior := by
  unfold wilsonBoxCrossingCost
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    add_nonneg (mul_nonneg hβ (integral_nonneg fun w => mul_nonneg (W0 w) (sq_nonneg _)))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) (integral_nonneg W0)

set_option maxHeartbeats 1350000 in
/-- Price a native ordered cut with its own exterior staple at each
crossing. Optimizing the balance separately retains the exact zero
charges of the chronological forest occurrences. -/
theorem wilson_box_survivor_crossing_payment (hn : 3 ≤ n.val) {β : ℝ}
    (hβ : 0 < β) (times : ℕ → Finset (Fin (N+1))) (box : ℕ → Flat a → Finset (Per n))
    (k : ℕ) (time : ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N)
    (past : ∀ r < k, pinnedContourGrow (pinnedBoxRegion (times r) (box r)) ⊆
      pinnedBoxRegion (times k) (box k))
    (parent : 0 ∉ times k) (buffer : Fin.last N ∉ times k) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let cut := pinnedCutInteractions (R k)
    ∀ F : ∀ r, HeldShellForest (R r),
      let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
      let A := fun r => selectedShellLogAction β (R r) (F r).frame
      let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (A r w)|
      let t := ∫ w,W w ∂μ
      ∃ (j : cut → Fin N) (room : ∀ i, (j i).val+1 < N) (e : cut → Tile a n),
        (∀ i, ((j i).succ,e i) ∉ R k ∧ ((j i).succ,e i) ∈ pinnedInteractionSupport i.val) ∧
        let l := fun i => (plane a 1 (e i).1,(e i).2.val)
        let Y := fun i => firstHistoryMiddleWindow (j i) (room i)
        let D := fun i w => ((Orient.through (l i)).card-‖Orient.sq (Y i w) (l i)‖) +
          ((Orient.through (l i)).card-‖Orient.sq (Y i (swapPairedHistory w)) (l i)‖)
        let exterior (i : cut) := 2*max (2*Radial.K) 2*t+β*(∫ w,W w*D i w ∂μ)
        0 < t →
          t*Real.exp (-wilsonBoxCrossingCost β (times k) (box k) parent buffer (F k) W exterior) ≤
            ∫ w,W w*(1-|contourOdds (A k w)|) ∂μ := by
  classical
  intro R cut F μ A W t
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le N
  have bfr := pinned_box_cut_time_buffer (times k) (box k) time
  obtain ⟨j,room,e,loc,pay⟩ := wilson_ordered_exchange_survivor_crossing_curvature hn hβ R
    (fun r => (F r).frame) (fun r => (F r).continuous_frame.measurable) k past
    (fun i hi v hv _ => bfr i hi v hv)
  refine ⟨j,room,e,loc,?_⟩
  intro l Y D exterior t0
  obtain ⟨aB,wb,w0⟩ := wilson_box_survivor_weights hβ.le R F k
  have signed := wilson_box_crossing_action_mean hβ.le (times k) (box k) parent buffer (F k) W wb w0
  apply contour_paid_mass_from_shell_bill aB wb w0
  unfold wilsonBoxCrossingCost
  change _ ≤ _ / t * t
  rw [div_mul_cancel₀ _ t0.ne']
  refine signed.trans (Finset.sum_le_sum fun i _ => ?_)
  have h : 0 ≤ β*(∫ w,W w*heldBasedChordSq (F k)
      (wilsonBoxHeldOccurrence (times k) (box k) parent buffer i) w ∂μ) :=
    mul_nonneg hβ.le (integral_nonneg fun w => mul_nonneg (w0 w) (sq_nonneg _))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (pay i) h)) (by norm_num))

set_option maxHeartbeats 1300000 in
/-- The boxed exchange pays its fast curvature cost on the surviving
mass itself. The remaining charges are the actual held returns and
the exterior staple minima. The frame and odds are those of the
original ordered exchange, including all previously recorded cuts. -/
theorem wilson_box_survivor_payment_from_weighted_native_minima (hn : 3 ≤ n.val) {β ρ : ℝ} (ρ0 : 0 < ρ)
    (hβ : 0 < β) (times : ℕ → Finset (Fin (N+1))) (box : ℕ → Flat a → Finset (Per n))
    (k : ℕ) (time : ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N)
    (past : ∀ r < k, pinnedContourGrow (pinnedBoxRegion (times r) (box r)) ⊆
      pinnedBoxRegion (times k) (box k)) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let cut := pinnedCutInteractions (R k)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    ∀ F : ∀ r, HeldShellForest (R r),
      let A := fun r => selectedShellLogAction β (R r) (F r).frame
      let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (A r w)|
      let H := fun w => let x := ((joinStationaryShell (R k)).symm w).1
        ∑ v ∈ heldCutMembers (R k), heldCutMemberWeight (R k) v *
          (returnChord ((F k).basedLink x v).1 ((F k).basedLink x v).2)^2
      let t := ∫ w,W w ∂μ
      ∃ (j : cut → Fin N) (room : ∀ i, (j i).val+1 < N) (e : cut → Tile a n),
        (∀ i, ((j i).succ,e i) ∉ R k ∧ ((j i).succ,e i) ∈ pinnedInteractionSupport i.val) ∧
        let l := fun i => (plane a 1 (e i).1,(e i).2.val)
        let Y := fun i => firstHistoryMiddleWindow (j i) (room i)
        let D := fun i w => ((Orient.through (l i)).card-‖Orient.sq (Y i w) (l i)‖) +
          ((Orient.through (l i)).card-‖Orient.sq (Y i (swapPairedHistory w)) (l i)‖)
        let slow := ((1+ρ⁻¹)*β)*(∫ w,W w*H w ∂μ) + (β*ρ)*(∑ i : cut, ∫ w,W w*D i w ∂μ)
        0 < t →
          t*Real.exp (-(ρ*(2*max (2*Radial.K) 2*(cut.card:ℝ))+slow/t)) ≤
            ∫ w,W w*(1-|contourOdds (A k w)|) ∂μ := by
  intro R cut μ F A W H t
  obtain ⟨j,room,e,loc,_,_,bill⟩ :=
    wilson_box_survivor_signed_bill hn hβ times box k time past F
  refine ⟨j,room,e,loc,?_⟩
  intro l Y D slow t0
  have bound := bill ρ ρ0
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le N
  obtain ⟨aB,wb,w0⟩ := wilson_box_survivor_weights hβ.le R F k
  apply contour_paid_mass_from_shell_bill aB wb w0
  change _ ≤ (ρ*(2*max (2*Radial.K) 2*(cut.card:ℝ))+slow/t)*t
  have eq : (ρ*(2*max (2*Radial.K) 2*(cut.card:ℝ))+slow/t)*t =
      ρ*(2*max (2*Radial.K) 2*(cut.card:ℝ))*t+slow := by
    rw [add_mul,div_mul_cancel₀ _ t0.ne']
  rw [eq]
  refine bound.trans_eq ?_
  dsimp [slow]
  ring

set_option maxHeartbeats 1300000 in
/-- The full native box exchange pays only the held return bill and
its geometric mean with the exterior bill. No independent exterior
charge survives when all the held returns agree. -/
theorem wilson_box_survivor_payment_from_held_return (hn : 3 ≤ n.val) {β : ℝ}
    (hβ : 0 < β) (times : ℕ → Finset (Fin (N+1))) (box : ℕ → Flat a → Finset (Per n))
    (k : ℕ) (time : ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N)
    (past : ∀ r < k, pinnedContourGrow (pinnedBoxRegion (times r) (box r)) ⊆
      pinnedBoxRegion (times k) (box k)) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let cut := pinnedCutInteractions (R k)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    ∀ F : ∀ r, HeldShellForest (R r),
      let A := fun r => selectedShellLogAction β (R r) (F r).frame
      let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (A r w)|
      let H := fun w => let x := ((joinStationaryShell (R k)).symm w).1
        ∑ v ∈ heldCutMembers (R k), heldCutMemberWeight (R k) v *
          (returnChord ((F k).basedLink x v).1 ((F k).basedLink x v).2)^2
      let t := ∫ w,W w ∂μ
      ∃ (j : cut → Fin N) (room : ∀ i, (j i).val+1 < N) (e : cut → Tile a n),
        (∀ i, ((j i).succ,e i) ∉ R k ∧ ((j i).succ,e i) ∈ pinnedInteractionSupport i.val) ∧
        let l := fun i => (plane a 1 (e i).1,(e i).2.val)
        let Y := fun i => firstHistoryMiddleWindow (j i) (room i)
        let D := fun i w => ((Orient.through (l i)).card-‖Orient.sq (Y i w) (l i)‖) +
          ((Orient.through (l i)).card-‖Orient.sq (Y i (swapPairedHistory w)) (l i)‖)
        let held := β*(∫ w,W w*H w ∂μ)
        let exterior := 2*max (2*Radial.K) 2*(cut.card:ℝ)*t+
          β*(∑ i : cut, ∫ w,W w*D i w ∂μ)
        0 < t →
          t*Real.exp (-((held+2*Real.sqrt (held*exterior))/t)) ≤
            ∫ w,W w*(1-|contourOdds (A k w)|) ∂μ := by
  intro R cut μ F A W H t
  obtain ⟨j,room,e,loc,held0,ext0,bill⟩ :=
    wilson_box_survivor_signed_bill hn hβ times box k time past F
  refine ⟨j,room,e,loc,?_⟩
  intro l Y D held exterior t0
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le N
  obtain ⟨aB,wb,w0⟩ := wilson_box_survivor_weights hβ.le R F k
  apply contour_paid_mass_from_shell_bill aB wb w0
  rw [div_mul_cancel₀ _ t0.ne']
  exact contour_bill_le_geometric_mean held0 ext0 bill

set_option maxHeartbeats 1300000 in
/-- The boxed exchange pays its fast curvature cost on the surviving
mass itself. The remaining charges are the actual held returns and
the exterior staple minima. The frame and odds are those of the
original ordered exchange, including all previously recorded cuts. -/
theorem wilson_box_survivor_payment_from_native_minima (hn : 3 ≤ n.val) {β : ℝ}
    (hβ : 0 < β) (times : ℕ → Finset (Fin (N+1))) (box : ℕ → Flat a → Finset (Per n))
    (k : ℕ) (time : ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N)
    (past : ∀ r < k, pinnedContourGrow (pinnedBoxRegion (times r) (box r)) ⊆
      pinnedBoxRegion (times k) (box k)) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let cut := pinnedCutInteractions (R k)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    ∀ F : ∀ r, HeldShellForest (R r),
      let A := fun r => selectedShellLogAction β (R r) (F r).frame
      let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (A r w)|
      let H := fun w => let x := ((joinStationaryShell (R k)).symm w).1
        ∑ v ∈ heldCutMembers (R k), heldCutMemberWeight (R k) v *
          (returnChord ((F k).basedLink x v).1 ((F k).basedLink x v).2)^2
      let t := ∫ w,W w ∂μ
      ∃ (j : cut → Fin N) (room : ∀ i, (j i).val+1 < N) (e : cut → Tile a n),
        (∀ i, ((j i).succ,e i) ∉ R k ∧ ((j i).succ,e i) ∈ pinnedInteractionSupport i.val) ∧
        let l := fun i => (plane a 1 (e i).1,(e i).2.val)
        let Y := fun i => firstHistoryMiddleWindow (j i) (room i)
        let D := fun i w => ((Orient.through (l i)).card-‖Orient.sq (Y i w) (l i)‖) +
          ((Orient.through (l i)).card-‖Orient.sq (Y i (swapPairedHistory w)) (l i)‖)
        let slow := 2*β*(∫ w,W w*H w ∂μ) + β*(∑ i : cut, ∫ w,W w*D i w ∂μ)
        0 < t →
          t*Real.exp (-(2*max (2*Radial.K) 2*(cut.card:ℝ)+slow/t)) ≤
            ∫ w,W w*(1-|contourOdds (A k w)|) ∂μ := by
  simpa only [inv_one,one_add_one_eq_two,mul_one,one_mul] using
    wilson_box_survivor_payment_from_weighted_native_minima
      (ρ := 1) hn zero_lt_one hβ times box k time past

/-- The log cost of one ordered box exchange on its surviving law.
The inputs record the original exterior and held link occurrences
used to price each part of the cut. -/
def wilsonBoxArcCost (β : ℝ) (R : ℕ → Finset (PinnedLink N a n))
    (F : ∀ r, HeldShellForest (R r)) (k : ℕ)
    (j : pinnedCutInteractions (R k) → Fin N) (room : ∀ i, (j i).val+1 < N)
    (e : pinnedCutInteractions (R k) → Tile a n)
    (heldRoom : ∀ v : heldCutCycleMembers (F k), v.1.1.1.val+1 < N) (ρ : ℝ := 1) : ℝ :=
  let cut := pinnedCutInteractions (R k)
  let members := heldCutCycleMembers (F k)
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let A := fun r => selectedShellLogAction β (R r) (F r).frame
  let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (A r w)|
  let t := ∫ w,W w ∂μ
  let l := fun i => (plane a 1 (e i).1,(e i).2.val)
  let Y := fun i => firstHistoryMiddleWindow (j i) (room i)
  let minPair := fun (edge : Edge (Site n)) (Z : PairedHistory N a n → Config SUtwo n) w =>
    ((Orient.through edge).card-‖Orient.sq (Z w) edge‖) +
      ((Orient.through edge).card-‖Orient.sq (Z (swapPairedHistory w)) edge‖)
  let heldLink := fun v : members => (plane a 1 v.1.1.2.1,v.1.1.2.2.val)
  let Z := fun v : members => firstHistoryMiddleWindow v.1.1.1 (heldRoom v)
  let c := fun v : members => heldCutMemberWeight (R k) v.1 / (Orient.through (heldLink v)).card
  let G := fun v : members => heldLinkStapleArcGap (F k) v.1.1.1 (heldRoom v) v.1.1.2
  let S := ∑ v : members, c v * (6*β*(∫ w,W w*minPair (heldLink v) (Z v) w ∂μ)+
    3*β*(∫ w,W w*G v w ∂μ))
  let exterior := β*(∑ i : cut, ∫ w,W w*minPair (l i) (Y i) w ∂μ)
  let fast := 2*max (2*Radial.K) 2*(ρ*(cut.card:ℝ)+6*(1+ρ⁻¹)*(∑ v : members,c v))
  fast+((1+ρ⁻¹)*S+ρ*exterior)/t

theorem wilsonBoxArcCost_nonneg {β ρ : ℝ} (hβ : 0 ≤ β) (ρ0 : 0 < ρ) (R : ℕ → Finset (PinnedLink N a n))
    (F : ∀ r, HeldShellForest (R r)) (k : ℕ)
    (j : pinnedCutInteractions (R k) → Fin N) (room : ∀ i, (j i).val+1 < N)
    (e : pinnedCutInteractions (R k) → Tile a n)
    (heldRoom : ∀ v : heldCutCycleMembers (F k), v.1.1.1.val+1 < N) :
    0 ≤ wilsonBoxArcCost β R F k j room e heldRoom ρ := by
  unfold wilsonBoxArcCost
  dsimp only
  have P (l : Edge (Site n)) (Y : Config SUtwo n) : 0 ≤ (Orient.through l).card-‖Orient.sq Y l‖ :=
    sub_nonneg.mpr (Orient.sq_norm_le Y l)
  have W (w : PairedHistory N a n) : 0 ≤
      ∏ r ∈ Finset.range k, |contourOdds (selectedShellLogAction β (R r) (F r).frame w)| :=
    Finset.prod_nonneg fun r _ => abs_nonneg _
  have G (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) :
      0 ≤ heldLinkStapleArcGap (F k) j room e w := by
    unfold heldLinkStapleArcGap framedStapleArcGap
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ρ1 : 0 ≤ 1+ρ⁻¹ := by positivity
  refine add_nonneg (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg ρ0.le (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) ρ1) (Finset.sum_nonneg fun v _ =>
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))) (div_nonneg ?_ (integral_nonneg W))
  refine add_nonneg (mul_nonneg ρ1 (Finset.sum_nonneg fun v _ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (add_nonneg ?_ ?_))) ?_
  · exact mul_nonneg (mul_nonneg (by norm_num) hβ) (integral_nonneg fun w =>
      mul_nonneg (W w) (add_nonneg (P _ _) (P _ _)))
  · exact mul_nonneg (mul_nonneg (by norm_num) hβ) (integral_nonneg fun w => mul_nonneg (W w) (G _ _ _ w))
  · exact mul_nonneg ρ0.le (mul_nonneg hβ (Finset.sum_nonneg fun _ _ => integral_nonneg fun w =>
      mul_nonneg (W w) (add_nonneg (P _ _) (P _ _))))

/-- The entire box payment charges the fast fluctuations per unit of
surviving mass. Its remaining terms are the conditional minima and
the difference of ordered complementary arcs in the held frames. -/
theorem wilson_box_survivor_payment_from_weighted_staple_arcs (hn : 3 ≤ n.val) {β ρ : ℝ}
    (hβ : 0 < β) (ρ0 : 0 < ρ)
    (times : ℕ → Finset (Fin (N+1))) (box : ℕ → Flat a → Finset (Per n)) (k : ℕ)
    (time : ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N)
    (past : ∀ r < k, pinnedContourGrow (pinnedContourGrow (pinnedBoxRegion (times r) (box r))) ⊆
      pinnedBoxRegion (times k) (box k))
    (F : ∀ r, HeldShellForest (pinnedBoxRegion (times r) (box r))) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let cut := pinnedCutInteractions (R k)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
      let members := heldCutCycleMembers (F k)
      let A := fun r => selectedShellLogAction β (R r) (F r).frame
      let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (A r w)|
      let t := ∫ w,W w ∂μ
      ∃ (j : cut → Fin N) (room : ∀ i, (j i).val+1 < N) (e : cut → Tile a n)
        (heldRoom : ∀ v : members, v.1.1.1.val+1 < N),
        (∀ i, ((j i).succ,e i) ∉ R k ∧ ((j i).succ,e i) ∈ pinnedInteractionSupport i.val) ∧
        (0 < t → t*Real.exp (-wilsonBoxArcCost β R F k j room e heldRoom ρ) ≤
          ∫ w,W w*(1-|contourOdds (A k w)|) ∂μ) := by
  intro R cut μ members A W t
  have once (r : ℕ) (hr : r < k) : pinnedContourGrow (R r) ⊆ R k :=
    fun v hv => past r hr (Finset.mem_union_left _ hv)
  obtain ⟨j,room,e,loc,base⟩ := wilson_box_survivor_payment_from_weighted_native_minima hn ρ0 hβ times box k time once F
  obtain ⟨heldRoom,heldBound⟩ := wilson_box_survivor_held_front_charge hn hβ times box k time past F
  refine ⟨j,room,e,heldRoom,loc,?_⟩
  intro t0
  let l := fun i => (plane a 1 (e i).1,(e i).2.val)
  let Y := fun i => firstHistoryMiddleWindow (a := a) (n := n) (j i) (room i)
  let minPair := fun (edge : Edge (Site n)) (Z : PairedHistory N a n → Config SUtwo n) w =>
    ((Orient.through edge).card-‖Orient.sq (Z w) edge‖) +
      ((Orient.through edge).card-‖Orient.sq (Z (swapPairedHistory w)) edge‖)
  let heldLink := fun v : members => (plane a 1 v.1.1.2.1,v.1.1.2.2.val)
  let Z := fun v : members => firstHistoryMiddleWindow (a := a) (n := n) v.1.1.1 (heldRoom v)
  let c := fun v : members => heldCutMemberWeight (R k) v.1 / (Orient.through (heldLink v)).card
  let G := fun v : members => heldLinkStapleArcGap (F k) v.1.1.1 (heldRoom v) v.1.1.2
  let S := ∑ v : members, c v * (6*β*(∫ w,W w*minPair (heldLink v) (Z v) w ∂μ)+
    3*β*(∫ w,W w*G v w ∂μ))
  let exterior := β*(∑ i : cut, ∫ w,W w*minPair (l i) (Y i) w ∂μ)
  let fast := 2*max (2*Radial.K) 2*(ρ*(cut.card:ℝ)+6*(1+ρ⁻¹)*(∑ v : members,c v))
  let H := fun w => let x := ((joinStationaryShell (R k)).symm w).1
    ∑ v ∈ heldCutMembers (R k), heldCutMemberWeight (R k) v *
      (returnChord ((F k).basedLink x v).1 ((F k).basedLink x v).2)^2
  change β*(∫ w,W w*H w ∂μ) ≤ 12*max (2*Radial.K) 2*(∑ v : members,c v)*t+S at heldBound
  have h : ((1+ρ⁻¹)*β)*(∫ w,W w*H w ∂μ)+ρ*exterior ≤
      ((1+ρ⁻¹)*12*max (2*Radial.K) 2*(∑ v : members,c v))*t+((1+ρ⁻¹)*S+ρ*exterior) := by
    have paid := mul_le_mul_of_nonneg_left heldBound (by positivity : (0:ℝ) ≤ 1+ρ⁻¹)
    linarith only [paid]
  have compare : ρ*(2*max (2*Radial.K) 2*(cut.card:ℝ))+
      (((1+ρ⁻¹)*β)*(∫ w,W w*H w ∂μ)+(β*ρ)*(∑ i : cut,∫ w,W w*minPair (l i) (Y i) w ∂μ))/t ≤
      fast+((1+ρ⁻¹)*S+ρ*exterior)/t := by
    have eq : (β*ρ)*(∑ i : cut,∫ w,W w*minPair (l i) (Y i) w ∂μ) = ρ*exterior := by
      unfold exterior
      ring
    rw [eq]
    refine (add_le_add le_rfl (div_le_div_of_nonneg_right h t0.le)).trans_eq ?_
    rw [add_div,mul_div_cancel_right₀ _ t0.ne']
    unfold fast
    ring
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg compare)) t0.le).trans (base t0)

/-- The entire box payment charges the fast fluctuations per unit of
surviving mass. Its remaining terms are the conditional minima and
the difference of ordered complementary arcs in the held frames. -/
theorem wilson_box_survivor_payment_from_staple_arcs (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 < β)
    (times : ℕ → Finset (Fin (N+1))) (box : ℕ → Flat a → Finset (Per n)) (k : ℕ)
    (time : ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N)
    (past : ∀ r < k, pinnedContourGrow (pinnedContourGrow (pinnedBoxRegion (times r) (box r))) ⊆
      pinnedBoxRegion (times k) (box k))
    (F : ∀ r, HeldShellForest (pinnedBoxRegion (times r) (box r))) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let cut := pinnedCutInteractions (R k)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
      let members := heldCutCycleMembers (F k)
      let A := fun r => selectedShellLogAction β (R r) (F r).frame
      let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (A r w)|
      let t := ∫ w,W w ∂μ
      ∃ (j : cut → Fin N) (room : ∀ i, (j i).val+1 < N) (e : cut → Tile a n)
        (heldRoom : ∀ v : members, v.1.1.1.val+1 < N),
        (∀ i, ((j i).succ,e i) ∉ R k ∧ ((j i).succ,e i) ∈ pinnedInteractionSupport i.val) ∧
        (0 < t → t*Real.exp (-wilsonBoxArcCost β R F k j room e heldRoom) ≤
          ∫ w,W w*(1-|contourOdds (A k w)|) ∂μ) := by
  exact wilson_box_survivor_payment_from_weighted_staple_arcs
    (ρ := 1) hn hβ zero_lt_one times box k time past F

set_option maxHeartbeats 1700000 in
/-- The physical covariance uses the sum of payments of the actual
ordered cuts. The receipts and the normalization can vary at every
cut, so a large charge at one stage does not set the other rates. -/
theorem wilson_vacuum_covariance_from_arc_payment_sum (hn : 3 ≤ n.val) {β D : ℝ}
    (hβ : 0 < β) (D0 : 0 ≤ D) (N M : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f) (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (times : ℕ → Finset (Fin (N+N+1))) (box : ℕ → Flat a → Finset (Per n))
    (time : ∀ k < M, ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N+N)
    (past : ∀ r k, r < k → k < M →
      pinnedContourGrow (pinnedContourGrow (pinnedBoxRegion (times r) (box r))) ⊆
        pinnedBoxRegion (times k) (box k))
    (cover : ∀ j < M, ∀ e ∈ S, ((⟨N,by omega⟩ : Fin (N+N+1)),e) ∈ pinnedBoxRegion (times j) (box j))
    (F : ∀ r, HeldShellForest (pinnedBoxRegion (times r) (box r)))
    (weight : Fin M → ℝ) (weight_pos : ∀ k, 0 < weight k) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let cut := fun k : Fin M => pinnedCutInteractions (R k)
    let members := fun k : Fin M => heldCutCycleMembers (F k)
    ∃ (j : ∀ k : Fin M, cut k → Fin (N+N))
      (room : ∀ k i, (j k i).val+1 < N+N) (e : ∀ k : Fin M, cut k → Tile a n)
      (heldRoom : ∀ k (v : members k), v.1.1.1.val+1 < N+N),
      (∀ (k : Fin M) (i : cut k), ((j k i).succ,e k i) ∉ R k ∧ ((j k i).succ,e k i) ∈ pinnedInteractionSupport i.val) ∧
      let cost := fun k : Fin M => wilsonBoxArcCost β R F k (j k) (room k) (e k) (heldRoom k) (weight k)
      let ν := trans n SUtwo a
      let h := top ν (heatR a β)
      let P := ratio ν (heatR a β) h
      |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
        D^2/2*Real.exp (-(∑ k : Fin M, Real.exp (-cost k))) := by
  classical
  intro R cut members
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le (N+N)
  let A := fun r => selectedShellLogAction β (R r) (F r).frame
  let W := fun r w => ∏ s ∈ Finset.range r, |contourOdds (A s w)|
  let t := fun r => ∫ w,W r w ∂μ
  choose j room e heldRoom loc pay using fun k : Fin M =>
    wilson_box_survivor_payment_from_weighted_staple_arcs hn hβ (weight_pos k) times box k (time k k.isLt)
      (fun r hr => past r k hr k.isLt) F
  refine ⟨j,room,e,heldRoom,loc,?_⟩
  intro cost ν h P
  let C (r : ℕ) := if hr : r < M then cost ⟨r,hr⟩ else 0
  have C0 (r : ℕ) (hr : r < M) : 0 ≤ C r := by
    rw [show C r = cost ⟨r,hr⟩ from dif_pos hr]
    exact wilsonBoxArcCost_nonneg hβ.le (weight_pos ⟨r,hr⟩) R F r (j ⟨r,hr⟩) (room ⟨r,hr⟩) (e ⟨r,hr⟩) (heldRoom ⟨r,hr⟩)
  have aB (r) : BM (A r) := selected_shell_log_action_bm hβ.le _ _ (F r).continuous_frame.measurable
  have step (r : ℕ) (hr : r < M) : t r*Real.exp (-C r) ≤ ∫ w,W r w*(1-|contourOdds (A r w)|) ∂μ := by
    by_cases h : 0 < t r
    · rw [show C r = cost ⟨r,hr⟩ from dif_pos hr]
      exact pay ⟨r,hr⟩ h
    · have p : t r*Real.exp (-C r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (Real.exp_pos _).le
      exact p.trans (integral_nonneg fun w => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
        (sub_nonneg.mpr ((abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le))))
  have total := integral_ordered_odds_survival_le_exp_of_paid_mass (μ := μ) A M C C0
    (fun r _ => (aB r).1) step
  have sum : (∑ r ∈ Finset.range M,Real.exp (-C r)) = ∑ r : Fin M,Real.exp (-cost r) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => congrArg (fun x => Real.exp (-x)) (dif_pos r.isLt)
  rw [sum] at total
  have pins (r : ℕ) (hr : r < M) (e : Tile a n) : (0,e) ∉ R r := by
    intro he
    have ht := (time r hr 0 ((Finset.mem_filter.mp he).2.1)).1
    simp at ht
  have nested (r k) (lt : r < k) (hk : k < M) : pinnedContourGrow (R r) ⊆ R k :=
    fun _ hv => past r k lt hk (Finset.mem_union_left _ hv)
  have cov := wilson_vacuum_covariance_le_ordered_exchange_survival hβ.le D0 N M
    f fb osc inv S localRead R pins cover nested (fun k => (F k).frame) (fun k => (F k).continuous_frame.measurable)
  exact cov.trans (mul_le_mul_of_nonneg_left total (by positivity))


set_option maxHeartbeats 1550000 in
/-- The transfer covariance uses the optimized bill of each actual shell.
A cut contributes its surviving-mass payment even when other cuts are
costly, and the fast exterior term only enters through the held bill. -/
theorem wilson_vacuum_covariance_from_held_return_payment_sum (hn : 3 ≤ n.val) {β D : ℝ}
    (hβ : 0 < β) (D0 : 0 ≤ D) (N M : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f) (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (times : ℕ → Finset (Fin (N+N+1))) (box : ℕ → Flat a → Finset (Per n))
    (time : ∀ k < M, ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N+N)
    (past : ∀ r k, r < k → k < M →
      pinnedContourGrow (pinnedBoxRegion (times r) (box r)) ⊆ pinnedBoxRegion (times k) (box k))
    (cover : ∀ j < M, ∀ e ∈ S, ((⟨N,by omega⟩ : Fin (N+N+1)),e) ∈ pinnedBoxRegion (times j) (box j))
    (F : ∀ r, HeldShellForest (pinnedBoxRegion (times r) (box r))) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let cut := fun k : Fin M => pinnedCutInteractions (R k)
    ∃ (j : ∀ k : Fin M, cut k → Fin (N+N))
      (room : ∀ k i, (j k i).val+1 < N+N) (e : ∀ k : Fin M, cut k → Tile a n),
      (∀ (k : Fin M) (i : cut k), ((j k i).succ,e k i) ∉ R k ∧ ((j k i).succ,e k i) ∈ pinnedInteractionSupport i.val) ∧
      let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
      let A := fun r => selectedShellLogAction β (R r) (F r).frame
      let W := fun r w => ∏ s ∈ Finset.range r, |contourOdds (A s w)|
      let t := fun r => ∫ w,W r w ∂μ
      let held (k : Fin M) := β*(∫ w,W k w*(let x := ((joinStationaryShell (R k)).symm w).1
        ∑ v ∈ heldCutMembers (R k), heldCutMemberWeight (R k) v *
          (returnChord ((F k).basedLink x v).1 ((F k).basedLink x v).2)^2) ∂μ)
      let deficit (k : Fin M) (i : cut k) (w : PairedHistory (N+N) a n) :=
        let l : Edge (Site n) := (plane a 1 (e k i).1,(e k i).2.val)
        let Y := firstHistoryMiddleWindow (j k i) (room k i)
        ((Orient.through l).card-‖Orient.sq (Y w) l‖) +
          ((Orient.through l).card-‖Orient.sq (Y (swapPairedHistory w)) l‖)
      let exterior (k : Fin M) := 2*max (2*Radial.K) 2*(cut k).card*t k+
        β*(∑ i : cut k,∫ w,W k w*deficit k i w ∂μ)
      let cost (k : Fin M) := (held k+2*Real.sqrt (held k*exterior k))/t k
      let ν := trans n SUtwo a
      let h := top ν (heatR a β)
      let P := ratio ν (heatR a β) h
      |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
        D^2/2*Real.exp (-(∑ k : Fin M, Real.exp (-cost k))) := by
  classical
  intro R cut
  choose j room e loc pay using fun k : Fin M =>
    wilson_box_survivor_payment_from_held_return hn hβ times box k (time k k.isLt)
      (fun r hr => past r k hr k.isLt) F
  refine ⟨j,room,e,loc,?_⟩
  intro μ A W t held deficit exterior cost ν h P
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le (N+N)
  let C (r : ℕ) : ℝ := if hr : r < M then cost ⟨r,hr⟩ else 0
  have w0 (r : ℕ) (w : PairedHistory (N+N) a n) : 0 ≤ W r w :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  have C0 (r : ℕ) (hr : r < M) : 0 ≤ C r := by
    rw [show C r = cost ⟨r,hr⟩ from dif_pos hr]
    have h0 : 0 ≤ held ⟨r,hr⟩ := mul_nonneg hβ.le (integral_nonneg fun w =>
      mul_nonneg (w0 r w) (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
    exact div_nonneg (add_nonneg h0 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) (integral_nonneg (w0 r))
  have aB (r : ℕ) : BM (A r) :=
    selected_shell_log_action_bm hβ.le _ _ (F r).continuous_frame.measurable
  have step (r : ℕ) (hr : r < M) : t r*Real.exp (-C r) ≤ ∫ w,W r w*(1-|contourOdds (A r w)|) ∂μ := by
    by_cases t0 : 0 < t r
    · rw [show C r = cost ⟨r,hr⟩ from dif_pos hr]
      exact pay ⟨r,hr⟩ t0
    · refine (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt t0) (Real.exp_pos _).le).trans ?_
      exact integral_nonneg fun w => mul_nonneg (w0 r w)
        (sub_nonneg.mpr ((abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)))
  have total := integral_ordered_odds_survival_le_exp_of_paid_mass (μ := μ) A M C C0
    (fun r _ => (aB r).1) step
  have reindex : (∑ r ∈ Finset.range M,Real.exp (-C r)) = ∑ r : Fin M,Real.exp (-cost r) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => congrArg (fun x => Real.exp (-x)) (dif_pos r.isLt)
  rw [reindex] at total
  have pins (r : ℕ) (hr : r < M) (e : Tile a n) : (0,e) ∉ R r := by
    intro he
    have ht := (time r hr 0 ((Finset.mem_filter.mp he).2.1)).1
    simp at ht
  have cov := wilson_vacuum_covariance_le_ordered_exchange_survival hβ.le D0 N M
    f fb osc inv S localRead R pins cover (fun r k hr hk => past r k hr hk)
    (fun k => (F k).frame) (fun k => (F k).continuous_frame.measurable)
  exact cov.trans (mul_le_mul_of_nonneg_left total (by positivity))

set_option maxHeartbeats 1550000 in
/-- The physical covariance uses the separately optimized crossing
bill of each shell. Parent crossings contribute zero at every
stage, with their absence certified on the original Wilson law. -/
theorem wilson_vacuum_covariance_from_crossing_payment_sum (hn : 3 ≤ n.val) {β D : ℝ}
    (hβ : 0 < β) (D0 : 0 ≤ D) (N M : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f) (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (times : ℕ → Finset (Fin (N+N+1))) (box : ℕ → Flat a → Finset (Per n))
    (time : ∀ k < M, ∀ t ∈ times k, 1 < t.val ∧ t.val+1 < N+N)
    (past : ∀ r k, r < k → k < M →
      pinnedContourGrow (pinnedBoxRegion (times r) (box r)) ⊆ pinnedBoxRegion (times k) (box k))
    (cover : ∀ j < M, ∀ e ∈ S, ((⟨N,by omega⟩ : Fin (N+N+1)),e) ∈ pinnedBoxRegion (times j) (box j))
    (F : ∀ r, HeldShellForest (pinnedBoxRegion (times r) (box r))) :
    let R := fun r => pinnedBoxRegion (times r) (box r)
    let cut := fun k : Fin M => pinnedCutInteractions (R k)
    let parent (k : Fin M) : 0 ∉ times k := fun hk => by
      have h := (time k k.isLt 0 hk).1
      simp at h
    let buffer (k : Fin M) : Fin.last (N+N) ∉ times k := fun hk => by
      have h := (time k k.isLt (Fin.last (N+N)) hk).2
      simp at h
    ∃ (j : ∀ k : Fin M, cut k → Fin (N+N))
      (room : ∀ k i, (j k i).val+1 < N+N) (e : ∀ k : Fin M, cut k → Tile a n),
      (∀ (k : Fin M) (i : cut k), ((j k i).succ,e k i) ∉ R k ∧ ((j k i).succ,e k i) ∈ pinnedInteractionSupport i.val) ∧
      let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
      let A := fun r => selectedShellLogAction β (R r) (F r).frame
      let W := fun r w => ∏ s ∈ Finset.range r, |contourOdds (A s w)|
      let t := fun r => ∫ w,W r w ∂μ
      let deficit (k : Fin M) (i : cut k) (w : PairedHistory (N+N) a n) :=
        let l : Edge (Site n) := (plane a 1 (e k i).1,(e k i).2.val)
        let Y := firstHistoryMiddleWindow (j k i) (room k i)
        ((Orient.through l).card-‖Orient.sq (Y w) l‖) +
          ((Orient.through l).card-‖Orient.sq (Y (swapPairedHistory w)) l‖)
      let exterior (k : Fin M) (i : cut k) := 2*max (2*Radial.K) 2*t k+
        β*(∫ w,W k w*deficit k i w ∂μ)
      let cost (k : Fin M) := wilsonBoxCrossingCost β (times k) (box k) (parent k) (buffer k)
        (F k) (W k) (exterior k)
      let ν := trans n SUtwo a
      let h := top ν (heatR a β)
      let P := ratio ν (heatR a β) h
      |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
        D^2/2*Real.exp (-(∑ k : Fin M, Real.exp (-cost k))) := by
  classical
  intro R cut parent buffer
  choose j room e loc pay using fun k : Fin M =>
    wilson_box_survivor_crossing_payment hn hβ times box k (time k k.isLt)
      (fun r hr => past r k hr k.isLt) (parent k) (buffer k) F
  refine ⟨j,room,e,loc,?_⟩
  intro μ A W t deficit exterior cost ν h P
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le (N+N)
  let C (r : ℕ) : ℝ := if hr : r < M then cost ⟨r,hr⟩ else 0
  have w0 (r : ℕ) (w : PairedHistory (N+N) a n) : 0 ≤ W r w :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  have C0 (r : ℕ) (hr : r < M) : 0 ≤ C r := by
    rw [show C r = cost ⟨r,hr⟩ from dif_pos hr]
    exact wilson_box_crossing_cost_nonneg hβ.le (times r) (box r) (parent ⟨r,hr⟩)
      (buffer ⟨r,hr⟩) (F r) (W r) (w0 r) (exterior ⟨r,hr⟩)
  have aB (r : ℕ) : BM (A r) :=
    selected_shell_log_action_bm hβ.le _ _ (F r).continuous_frame.measurable
  have step (r : ℕ) (hr : r < M) : t r*Real.exp (-C r) ≤ ∫ w,W r w*(1-|contourOdds (A r w)|) ∂μ := by
    by_cases t0 : 0 < t r
    · rw [show C r = cost ⟨r,hr⟩ from dif_pos hr]
      exact pay ⟨r,hr⟩ t0
    · refine (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt t0) (Real.exp_pos _).le).trans ?_
      exact integral_nonneg fun w => mul_nonneg (w0 r w)
        (sub_nonneg.mpr ((abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)))
  have total := integral_ordered_odds_survival_le_exp_of_paid_mass (μ := μ) A M C C0
    (fun r _ => (aB r).1) step
  have reindex : (∑ r ∈ Finset.range M,Real.exp (-C r)) = ∑ r : Fin M,Real.exp (-cost r) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => congrArg (fun x => Real.exp (-x)) (dif_pos r.isLt)
  rw [reindex] at total
  have pins (r : ℕ) (hr : r < M) (e : Tile a n) : (0,e) ∉ R r := by
    intro he
    have ht := (time r hr 0 ((Finset.mem_filter.mp he).2.1)).1
    simp at ht
  have cov := wilson_vacuum_covariance_le_ordered_exchange_survival hβ.le D0 N M
    f fb osc inv S localRead R pins cover (fun r k hr hk => past r k hr hk)
    (fun k => (F k).frame) (fun k => (F k).continuous_frame.measurable)
  exact cov.trans (mul_le_mul_of_nonneg_left total (by positivity))

/-- A squared receipt budget controls the conditional exterior bill
using the exact native incidence weights. -/
theorem held_shell_based_return_bill_le_squared_charge
    (hn : 2 ≤ n.val) {β B : ℝ} (β0 : 0 ≤ β) (R : Finset (PinnedLink N a n))
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (F : HeldShellForest R) (x : ShellInteriorField R)
    (pay : β*(∑ v ∈ heldCutMembers R,heldCutMemberWeight R v *
      (returnChord (F.basedLink x v).1 (F.basedLink x v).2)^2) ≤ B) :
    heldShellBasedReturnBill β R F x ≤
      4*Real.sqrt (β*(∑ v ∈ heldCutMembers R,heldCutMemberWeight R v)*B) := by
  classical
  let W := heldCutMemberWeight R
  let d (v : {v // wilsonShellInterior R v}) := returnChord (F.basedLink x v).1 (F.basedLink x v).2
  let S := heldCutMembers R
  have w0 (v) : 0 ≤ W v := Nat.cast_nonneg _
  have d0 (v) : 0 ≤ d v := norm_nonneg _
  have C := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun v => W v*d v) (f := W) (g := fun v => W v*(d v)^2)
    (fun v _ => w0 v) (fun v _ => mul_nonneg (w0 v) (sq_nonneg _))
    (fun v _ => le_of_eq (by ring))
  have W0 : 0 ≤ ∑ v ∈ S,W v := Finset.sum_nonneg fun v _ => w0 v
  have c := mul_le_mul_of_nonneg_left C (sq_nonneg β)
  have z : (β*(∑ v ∈ S,W v*d v))^2 ≤ β*(∑ v ∈ S,W v)*B := by
    rw [mul_pow]
    refine c.trans ?_
    calc
      _ = (β*(∑ v ∈ S,W v))*(β*(∑ v ∈ S,W v*(d v)^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left pay (mul_nonneg β0 W0)
  have p0 : 0 ≤ β*(∑ v ∈ S,W v*d v) :=
    mul_nonneg β0 (Finset.sum_nonneg fun v _ => mul_nonneg (w0 v) (d0 v))
  have bound := Real.le_sqrt_of_sq_le z
  rw [held_shell_based_return_bill_eq_weighted_chords hn β R noParent noVacuum F x]
  change 4*β*(∑ v ∈ S,W v*d v) ≤ 4*Real.sqrt (β*(∑ v ∈ S,W v)*B)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)


/-- The good event can be selected on the held data alone. Its
original stationary marginal has mass at least one half, and
every exterior completion of each retained interior receives
the same explicit common-mass payment. -/
theorem wilson_stencil_held_seed_pays_exterior
    (i : Fin (N+1)) (S : Finset (Tile a n)) (origin : Row a n) (R₀ r : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox origin R₀ e.1)
    (past : r < i.val) (room : i.val+r < N) (thin : 2*(R₀+r+1)+1 < n.val)
    (anchor : Fin N) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) :
    let R := pinnedStencilShell i S r
    let held := fun w : PairedHistory N a n => ((joinStationaryShell R).symm w).1
    ∃ F : HeldShellForest R,
      let B := 1+16*wilsonVacuumLocalThermalConstant a *
        (∑ t,heldReturnReceiptLoad ({()} : Finset Unit) (fun _ => R) (fun _ => F)
          (fun _ => anchor.castSucc) (fun _ => heldCutCycleMembers F)
          (fun _ => heldCutMemberWeight R) t)
      let C := 4*Real.sqrt (β*(∑ v ∈ heldCutMembers R,heldCutMemberWeight R v)*B)
      let good := {x : ShellInteriorField R | heldShellBasedReturnBill β R F x ≤ C}
      MeasurableSet good ∧
      (1/2 : ℝ) ≤ ((wilsonStationaryPairPathLaw β N).map held).real good ∧
      ∀ x ∈ good, ∀ y : WilsonSlicePair a n ×
          ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink),
        Real.exp (-C)*wilsonShellExteriorDensity β R x y ≤
          min (wilsonShellExteriorDensity β R x y)
            (wilsonShellExteriorDensity β R x (exchangeFramedShellExterior R (F.frame x) y)) := by
  classical
  intro R held
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  have n0 : 0 < N := zero_lt_one.trans_le (by omega)
  have noParent (e : Tile a n) : (0,e) ∉ R := by
    intro hm
    have t := (pinned_stencil_shell_time_bound i S r hm).1
    simp only [Fin.val_zero,zero_add] at t
    omega
  have noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R :=
    (pinned_stencil_shell_parent_and_vacuum i S past room (1 : WilsonSlicePair a n)).2
  let cuts : Finset Unit := {()}
  obtain ⟨F,earlier⟩ := wilson_held_stencil_cuts_good_source cuts i S origin R₀ seed
    (fun _ => r) (fun _ => anchor) (fun _ _ => room) (fun _ _ => thin) n0 hn hβ
  dsimp only at earlier
  let B := 1+16*wilsonVacuumLocalThermalConstant a *
    (∑ t,heldReturnReceiptLoad cuts (fun _ => R) F (fun _ => anchor.castSucc)
      (fun j => heldCutCycleMembers (F j)) (fun _ => heldCutMemberWeight R) t)
  let C := 4*Real.sqrt (β*(∑ v ∈ heldCutMembers R,heldCutMemberWeight R v)*B)
  refine ⟨F (),?_⟩
  have family : (fun _ : Unit => F ()) = F := by
    funext j
    cases j
    rfl
  simp only [family]
  let good := {x : ShellInteriorField R | heldShellBasedReturnBill β R (F ()) x ≤ C}
  have bill : Continuous (heldShellBasedReturnBill β R (F ())) := by
    have bd (v : {v // wilsonShellInterior R v}) :
        Continuous (fun x : ShellInteriorField R => (F ()).basedLink x v) := by
      unfold HeldShellForest.basedLink
      exact (((F ()).continuous_transport v.1.2.1).mul (continuous_apply v)).mul
        ((F ()).continuous_transport (forward a v.1.2.1 v.1.2.2)).inv
    have lift : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
      continuous_subtype_val.comp Orient.lift_cont
    have eq : heldShellBasedReturnBill β R (F ()) = fun x =>
        4*β*∑ v ∈ heldCutMembers R,
          heldCutMemberWeight R v*returnChord ((F ()).basedLink x v).1 ((F ()).basedLink x v).2 :=
      funext (held_shell_based_return_bill_eq_weighted_chords hn β R noParent noVacuum (F ()))
    rw [eq]
    exact continuous_const.mul (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (((lift.comp (bd v).fst).sub (lift.comp (bd v).snd)).norm))
  have gm : MeasurableSet good := measurableSet_le bill.measurable measurable_const
  refine ⟨gm,?_ ,?_⟩
  · obtain ⟨E,Em,half,pay⟩ := earlier
    have sub : E ⊆ held ⁻¹' good := by
      intro w hw
      have cost := pay w hw
      simp only [cuts,Finset.sum_singleton] at cost
      exact held_shell_based_return_bill_le_squared_charge hn β0 R noParent noVacuum
        (F ()) (held w) (show β*(∑ v ∈ heldCutMembers R,heldCutMemberWeight R v *
          (returnChord ((F ()).basedLink (held w) v).1 ((F ()).basedLink (held w) v).2)^2) ≤ B from cost)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
    have hm : Measurable held := measurable_fst.comp (joinStationaryShell R).symm.measurable
    have m : μ.real (held ⁻¹' good) = (μ.map held).real good := by
      simp only [Measure.real_def,Measure.map_apply hm gm]
    exact half.trans ((measureReal_mono (μ := μ) sub).trans_eq m)
  · intro x hx y
    have h := held_shell_based_returns_pay_exterior β0 R noParent noVacuum (F ()) x y
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx)) ?_) h
    exact direct_path_nonneg β0 (joinStationaryShell R (x,y)).1 (joinStationaryShell R (x,y)).2

private theorem vacuum_spatial_return_thermal_mean_of_based_receipts (hn : 2 ≤ n.val) {β : ℝ}
    (hβ : 1 ≤ β) (b : Site n) (w : Walk)
    (cells : List (Site n × Step × Step))
    (pay : ∀ U : Links (Per n) SUtwo.El,
      returnChord (travel U b w) 1 ^ 2 ≤
        2*(cells.length : ℝ)*(cells.map (fun c =>
          SUtwo.price (travel U (signedPlaquetteCorner c.1 c.2.1 c.2.2)
            (square c.2.1.dir c.2.2.dir)))).sum) :
    let ν := trans n SUtwo a
    let K := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
    let h := top ν (heatR a β)
    let d := groundTwoSliceDensity ν K (lam ν (heatR a β)) h
    β/4*(∫ p, d p*(returnChord (travel (spatialSliceLinks p.1) b w) 1)^2 ∂ν.prod ν) ≤
      2*(cells.length : ℝ)^2*wilsonVacuumLocalThermalConstant a := by
  intro ν K h d
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let H := Leaf SUtwo a n × Leaf SUtwo a n
  let price := fun (c : Site n × Step × Step) (p : H) =>
    SUtwo.price (travel (spatialSliceLinks p.1) (signedPlaquetteCorner c.1 c.2.1 c.2.2)
      (square c.2.1.dir c.2.2.dir))
  have Kb : BM (Function.uncurry K) := by
    have B := temporal_kernel_bounds (a := a) (n := n) β0
    refine ⟨B.meas.measurable,1,fun p => abs_le.mpr ⟨?_,B.high p.1 p.2⟩⟩
    exact (by norm_num : (-1:ℝ) ≤ 0).trans (B.pos.trans_le (B.low _ _)).le
  have D : BM d := (temporal_kernel_ground (a := a) (n := n) β0).two_slice_density_bm Kb
  have d0 (p : H) : 0 ≤ d p := by
    let G := temporal_kernel_ground (a := a) (n := n) β0
    exact div_nonneg
      (mul_nonneg (mul_nonneg (G.weight.pos _).le (Slice.weight_pos _ _ _ _ _).le) (G.weight.pos _).le)
      (mul_pos G.lam_pos G.sq_int_pos).le
  let C := wilsonVacuumLocalThermalConstant a
  have C0 : 0 ≤ C := by
    unfold C wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  have per (c : Site n × Step × Step) : BM (price c) ∧
      β/4*(∫ p, d p*price c p ∂ν.prod ν) ≤ C := by
    rcases anchored_square_reads_spatial (a := a)
      (signedPlaquetteCorner c.1 c.2.1 c.2.2) c.2.1.dir c.2.2.dir with flat|⟨f,e⟩
    · have z : price c = fun _ => 0 := funext fun p => flat p.1
      rw [z]
      exact ⟨BM.const 0,by simpa using C0⟩
    · have z : price c = fun p => SUtwo.price (smallLoop a p.1 f) := funext fun p => e p.1
      rw [z]
      refine ⟨⟨(SUtwo.continuous_price.comp ((small_con a f).comp continuous_fst)).measurable,
        2,fun p => abs_le.mpr ⟨(by norm_num : (-2:ℝ) ≤ 0).trans (SUtwo.price_range _).1,
          (SUtwo.price_range _).2⟩⟩, wilson_vacuum_spatial_face_uniform_thermal_mean hn hβ f⟩
  let Q := fun p : H => (returnChord (travel (spatialSliceLinks p.1) b w) 1)^2
  have liftC : Continuous (spatialSliceLinks (a := a) (n := n)) := by
    apply continuous_pi
    intro e
    by_cases eq : e.2 = a
    · simpa only [spatialSliceLinks,chain,dif_pos eq,Pi.one_apply] using
        (continuous_const (X := Leaf SUtwo a n) (y := (1:SUtwo.El)))
    · simpa only [spatialSliceLinks,chain,dif_neg eq] using
        (continuous_apply (drop a e.1,(⟨e.2,eq⟩ : Flat a)) :
          Continuous (fun X : Leaf SUtwo a n => X (drop a e.1,⟨e.2,eq⟩)))
  have qc : Continuous Q := by
    have liftQ : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
      continuous_subtype_val.comp Orient.lift_cont
    have tw : Continuous (fun p : H => travel (spatialSliceLinks p.1) b w) :=
      ((continuous_travel (G := SUtwo) w b).comp liftC).comp continuous_fst
    exact ((liftQ.comp tw).sub continuous_const).norm.pow _
  obtain ⟨M,hM⟩ := (isCompact_univ.image qc.abs).bddAbove
  have qb : BM Q := ⟨qc.measurable,M,fun p => hM ⟨p,Set.mem_univ _,rfl⟩⟩
  have pt (p : H) : Q p ≤ 2*(cells.length:ℝ)*(cells.map fun c => price c p).sum := by
    simpa only [Q,price] using pay (spatialSliceLinks p.1)
  have sumInt (l : List (Site n × Step × Step)) :
      Integrable (fun p => d p*(l.map fun c => price c p).sum) (ν.prod ν) ∧
      β/4*(∫ p, d p*(l.map fun c => price c p).sum ∂ν.prod ν) ≤ (l.length:ℝ)*C := by
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      have a := ((D.mul (per c).1).int (μ := ν.prod ν))
      refine ⟨a.add ih.1,?_⟩
      rw [integral_add a ih.1]
      linarith only [(per c).2,ih.2]
  have bnd := integral_mono ((D.mul qb).int (μ := ν.prod ν))
    ((sumInt cells).1.const_mul (2*(cells.length:ℝ))) fun p => by
      change d p*Q p ≤ 2*(cells.length:ℝ)*(d p*(cells.map fun c => price c p).sum)
      calc
        _ ≤ d p*(2*(cells.length:ℝ)*(cells.map fun c => price c p).sum) :=
          mul_le_mul_of_nonneg_left (pt p) (d0 p)
        _ = _ := by ring
  rw [integral_const_mul] at bnd
  have hb := mul_le_mul_of_nonneg_left bnd (div_nonneg β0 (by norm_num : (0:ℝ) ≤ 4))
  change β/4*(∫ p,d p*Q p ∂ν.prod ν) ≤ _
  nlinarith only [hb,mul_le_mul_of_nonneg_left (sumInt cells).2
    (show 0 ≤ 2*(cells.length:ℝ) by positivity)]

private theorem vacuum_spatial_return_thermal_mean_of_receipts (hn : 2 ≤ n.val) {β : ℝ}
    (hβ : 1 ≤ β) (b : Site n) (w : Walk)
    (cells : List (Walk × Step × Step))
    (pay : ∀ (U : Links (Per n) SUtwo.El) (b' : Site n),
      returnChord (travel U b' w) 1 ^ 2 ≤
        2*(cells.length : ℝ)*(cells.map (fun c =>
          SUtwo.price (travel U (signedPlaquetteCorner (stop b' c.1) c.2.1 c.2.2)
            (square c.2.1.dir c.2.2.dir)))).sum) :
    let ν := trans n SUtwo a
    let K := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
    let h := top ν (heatR a β)
    let d := groundTwoSliceDensity ν K (lam ν (heatR a β)) h
    β/4*(∫ p, d p*(returnChord (travel (spatialSliceLinks p.1) b w) 1)^2 ∂ν.prod ν) ≤
      2*(cells.length : ℝ)^2*wilsonVacuumLocalThermalConstant a := by
  let placed := cells.map fun c => (stop b c.1,c.2)
  have bound := vacuum_spatial_return_thermal_mean_of_based_receipts (a := a) hn hβ b w placed
    (fun U => by
      simp only [placed,List.length_map,List.map_map]
      exact pay U b)
  simpa only [placed,List.length_map] using bound


/-- Apply the ordinary Wilson thermal plaquette estimate only to the
unmatched Pisot cuts. The threshold is independent of the torus size
and of the Wilson coupling. -/
theorem vacuum_pisot_exchange_thermal_mean (sigma : PisotSpec.Subst 4)
    {rho : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly rho)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec rho ell) (u v : List Axis) (b : Cover) :
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ m ≥ M, ∀ (n : Side) (_ : 2 ≤ n.val) (β : ℝ), 1 ≤ β →
      let ν := trans n SUtwo a
      let K := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
      let h := top ν (heatR a β)
      let d := groundTwoSliceDensity ν K (lam ν (heatR a β)) h
      let path := refineReturnWalk (substitutionReturnPath sigma m) (exchangedReturnWalk u v)
      let root := exchangeTorusSite n ((sigma.mat^m).mulVec b)
      β/4*(∫ p, d p*(returnChord (travel (spatialSliceLinks p.1) root path) 1)^2 ∂ν.prod ν) ≤
        2*(ε*rho^m)^2*wilsonVacuumLocalThermalConstant a := by
  intro ε ε0
  obtain ⟨M,hM⟩ := pisot_refined_exchange_torus_plaquette_budget sigma pisot irreducible lengths u v b ε ε0
  refine ⟨M,?_⟩
  intro m hm n hn β hβ ν K h d path root
  obtain ⟨cells,cap,pay⟩ := hM m hm n
  have bound := vacuum_spatial_return_thermal_mean_of_based_receipts (a := a) hn hβ root path cells pay
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  exact bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2) (by norm_num)) C0)

/-- A fixed contractible word on a vacuum slice has squared holonomy
discrepancy of order β⁻¹, uniformly in the spatial cutoff. The length
factor is the square of the bound on the number of filling receipts. -/
theorem vacuum_contractible_spatial_return_thermal_mean (hn : 2 ≤ n.val) {β : ℝ}
    (hβ : 1 ≤ β) (b : Site n) (w : Walk)
    (contractible : ∀ d, signedAxisDisplacement w d = 0) :
    let ν := trans n SUtwo a
    let K := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
    let h := top ν (heatR a β)
    let d := groundTwoSliceDensity ν K (lam ν (heatR a β)) h
    β/4*(∫ p, d p*(returnChord (travel (spatialSliceLinks p.1) b w) 1)^2 ∂ν.prod ν) ≤
      2*(w.length : ℝ)^4*wilsonVacuumLocalThermalConstant a := by
  intro ν K h d
  obtain ⟨cells,len,pay⟩ := signed_return_filling_squared_budget (R := Per n) w
  have word := signed_return_normal_word_empty_of_zero_displacement w contractible
  simp only [word,travel] at pay
  have bound := vacuum_spatial_return_thermal_mean_of_receipts (a := a) hn hβ b w cells pay
  refine bound.trans ?_
  have l : (cells.length : ℝ) ≤ (w.length : ℝ)^2 := by exact_mod_cast len
  have l2 := pow_le_pow_left₀ (Nat.cast_nonneg _) l 2
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  rw [← pow_mul] at l2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l2 (by norm_num)) C0

/-- The Wilson counterpart of the common-source closure pays by
the rectangle of crosses between the source and return segments.
The expectation is in the native stationary Wilson law. -/
theorem vacuum_swapped_spatial_return_thermal_mean (hn : 2 ≤ n.val) {β : ℝ}
    (hβ : 1 ≤ β) (b : Site n) (P Q : Walk) :
    let ν := trans n SUtwo a
    let K := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
    let h := top ν (heatR a β)
    let d := groundTwoSliceDensity ν K (lam ν (heatR a β)) h
    β/4*(∫ p, d p*(returnChord (travel (spatialSliceLinks p.1) b (signedSwapClosure P Q)) 1)^2
      ∂ν.prod ν) ≤
      2*((P.length : ℝ)*(Q.length : ℝ))^2*wilsonVacuumLocalThermalConstant a := by
  intro ν K h d
  obtain ⟨cells,len,pay⟩ := signed_swap_closure_plaquette_budget (n := n) P Q
  have bound := vacuum_spatial_return_thermal_mean_of_receipts (a := a) hn hβ b (signedSwapClosure P Q) cells pay
  refine bound.trans ?_
  have l : (cells.length : ℝ) ≤ (P.length : ℝ)*(Q.length : ℝ) := by exact_mod_cast len
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) l 2) (by norm_num)) C0

set_option maxHeartbeats 950000 in
/-- A stationary thermal budget gives a finite family of return
names. Across enough samples, the same name occurs twice on a
set of mass at least one half. Only the individual second moments
are used, so the samples can be reads of the same history. -/
theorem thermal_return_recurrence_from_second_moments
    (E : Type*) [NormedAddCommGroup E] [ProperSpace E]
    (B ε : ℝ) (B0 : 0 ≤ B) (ε0 : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {H : Type*} [MeasurableSpace H] (μ : Measure H) [IsProbabilityMeasure μ]
        (read : Fin M → H → E) [MeasurableSpace E] [BorelSpace E],
      (∀ j, Measurable (read j)) →
      (∀ j, Integrable (fun h => ‖read j h‖^2) μ) →
      (∀ j, (∫ h, ‖read j h‖^2 ∂μ) ≤ B) →
      (1/2:ℝ) ≤ μ.real {h | ∃ i j : Fin M, i < j ∧ dist (read i h) (read j h) < ε} := by
  classical
  let R := 2*Real.sqrt (B+1)
  have R0 : 0 ≤ R := by positivity
  have R2 : R^2 = 4*(B+1) := by
    dsimp [R]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨C,_,finite,cover⟩ := (isCompact_closedBall (0 : E) R).finite_cover_balls
    (show 0 < ε/2 by positivity)
  let centers := finite.toFinset
  let K := centers.card
  let M := 2*K+1
  refine ⟨M,by simp [M],?_⟩
  intro H _ μ _ read _ _ _ integ mean
  let energy := fun h => ∑ j, ‖read j h‖^2
  let U := 2*(M:ℝ)*(B+1)
  let good := {h | energy h ≤ U}
  have Ei : Integrable energy μ := integrable_finsetSum _ (fun j _ => integ j)
  have E0 (h) : 0 ≤ energy h := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have Em : (∫ h,energy h ∂μ) ≤ M*B := by
    unfold energy
    rw [integral_finsetSum _ (fun j _ => integ j)]
    exact (Finset.sum_le_sum (fun j _ => mean j)).trans_eq (by simp)
  have U0 : 0 < U := by
    dsimp [U]
    exact mul_pos (mul_pos (by norm_num) (by exact_mod_cast (show 0 < M by simp [M])))
      (by linarith)
  have measurableEnergy : Measurable energy :=
    Finset.measurable_sum _ (fun j _ => ((‹∀ j, Measurable (read j)› j).norm.pow_const 2))
  have gm : MeasurableSet good := measurableSet_le measurableEnergy measurable_const
  have badMass : μ.real goodᶜ ≤ 1/2 := by
    have mark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Eventually.of_forall E0) Ei U
    have sub : goodᶜ ⊆ {h | U ≤ energy h} := by
      intro h hh
      change ¬ energy h ≤ U at hh
      exact (lt_of_not_ge hh).le
    have cap := (mul_le_mul_of_nonneg_left (measureReal_mono sub) U0.le).trans (mark.trans Em)
    apply le_of_mul_le_mul_left _ U0
    have ueq : U*(1/2) = (M:ℝ)*(B+1) := by dsimp [U]; ring
    rw [ueq]
    exact cap.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M))
  have goodMass : (1/2:ℝ) ≤ μ.real good := by
    rw [measureReal_compl gm,probReal_univ] at badMass
    linarith only [badMass]
  apply goodMass.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro h hh
  let S : Finset (Fin M) := Finset.univ.filter (fun j => ‖read j h‖ ≤ R)
  let D : Finset (Fin M) := Finset.univ.filter (fun j => ¬ ‖read j h‖ ≤ R)
  have counts : S.card + D.card = M := by
    simpa only [S,D,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (p := fun j => ‖read j h‖ ≤ R))
  have charge : (D.card:ℝ)*R^2 ≤ energy h := by
    calc
      _ = ∑ _j ∈ D,R^2 := by simp
      _ ≤ ∑ j ∈ D, ‖read j h‖^2 := by
        apply Finset.sum_le_sum
        intro j hj
        apply pow_le_pow_left₀ R0
        exact (lt_of_not_ge (Finset.mem_filter.mp hj).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
        (fun j _ _ => sq_nonneg _)
  have many : K < S.card := by
    by_contra! few
    have hd : (M:ℝ) ≤ 2*(D.card:ℝ) := by
      exact_mod_cast (show M ≤ 2*D.card by dsimp [M] at counts ⊢; omega)
    have pos : 0 < B+1 := by linarith
    have sm : (M:ℝ) < 2*(D.card:ℝ) := by
      exact_mod_cast (show M < 2*D.card by dsimp [M] at counts ⊢; omega)
    have upper : energy h ≤ U := hh
    rw [R2] at charge
    dsimp [U] at upper
    nlinarith only [charge,upper,mul_lt_mul_of_pos_right sm pos]
  have center (j : S) : ∃ c : centers, dist (read j h) c < ε/2 := by
    have jb : read j h ∈ Metric.closedBall (0:E) R := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using (Finset.mem_filter.mp j.2).2
    obtain ⟨c,hc,near⟩ := Set.mem_iUnion₂.mp (cover jb)
    exact ⟨⟨c,by simpa [centers] using hc⟩,near⟩
  choose tag near using center
  have notinj : ¬ Function.Injective tag := by
    intro inj
    have le := Fintype.card_le_of_injective tag inj
    rw [Fintype.card_coe,Fintype.card_coe] at le
    exact (not_le_of_gt many) le
  obtain ⟨i,j,same,different⟩ := Function.not_injective_iff.mp notinj
  have dij : dist (read i h) (read j h) < ε := by
    have tri := dist_triangle (read i h) (tag i : E) (read j h)
    have a := near i
    have b := near j
    rw [← same,dist_comm] at b
    linarith only [tri,a,b]
  have ne : (i : Fin M) ≠ (j : Fin M) := fun he => different (Subtype.ext he)
  rcases lt_or_gt_of_ne ne with hlt|hlt
  · exact ⟨i,j,hlt,dij⟩
  · exact ⟨j,i,hlt,by simpa only [dist_comm (read j h) (read i h)] using dij⟩


/-- A finite family of oriented return reads on one physical slice. -/
def scaledClosedReturnRead {J : Type*}
    (β : ℝ) (base : J → Site n) (W : J → Walk)
    (X : Leaf SUtwo a n) : J → ℍ[ℝ] :=
  fun j => Real.sqrt β •
    ((Orient.lift (travel (spatialSliceLinks X) (base j) (W j)) : ℍ[ℝ])-1)

abbrev scaledSwapReturnRead {J : Type*}
    (β : ℝ) (base : J → Site n) (P Q : J → Walk) (X : Leaf SUtwo a n) : J → ℍ[ℝ] :=
  scaledClosedReturnRead β base (fun j => signedSwapClosure (P j) (Q j)) X

private theorem scaled_closed_return_read_continuous {J : Type*}
    (β : ℝ) (base : J → Site n) (W : J → Walk) :
    Continuous (scaledClosedReturnRead (a := a) β base W) := by
  have liftC : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
    continuous_subtype_val.comp Orient.lift_cont
  have chainC : Continuous (spatialSliceLinks (a := a) (n := n)) := by
    apply continuous_pi
    intro e
    by_cases eq : e.2 = a
    · simpa only [spatialSliceLinks,chain,dif_pos eq,Pi.one_apply] using
        (continuous_const (X := Leaf SUtwo a n) (y := (1:SUtwo.El)))
    · simpa only [spatialSliceLinks,chain,dif_neg eq] using
        (continuous_apply (drop a e.1,(⟨e.2,eq⟩ : Flat a)) :
          Continuous (fun X : Leaf SUtwo a n => X (drop a e.1,⟨e.2,eq⟩)))
  apply continuous_pi
  intro j
  exact ((liftC.comp ((continuous_travel (G := SUtwo) _ _).comp chainC)).sub
    continuous_const).const_smul (Real.sqrt β)

set_option maxHeartbeats 1200000 in
private theorem wilson_thermal_spatial_read_family_recurrence {J : Type*} [Fintype J]
    {B : ℝ} (B0 : 0 ≤ B) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {n : Side} {β : ℝ} (_hβ : 1 ≤ β)
        (base : J → Site n) (W : J → Walk)
        (_thermal : let ν := trans n SUtwo a
          let K := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
          let h := top ν (heatR a β)
          let d := groundTwoSliceDensity ν K (lam ν (heatR a β)) h
          ∀ j, β*(∫ p,d p*(returnChord (travel (spatialSliceLinks p.1) (base j) (W j)) 1)^2
            ∂ν.prod ν) ≤ B)
        {N : ℕ} (cuts : Fin M → Fin N),
      let read := fun i (w : PairedHistory N a n) =>
        let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
        scaledClosedReturnRead β base W ((node (cuts i).castSucc).1)
      (1/2:ℝ) ≤ (wilsonStationaryPairPathLaw β N).real
        {w | ∃ i j : Fin M, i < j ∧ dist (read i w) (read j w) < ε} := by
  obtain ⟨M,M0,recurrence⟩ := thermal_return_recurrence_from_second_moments (J → ℍ[ℝ])
    ((Fintype.card J:ℝ)*B) ε (mul_nonneg (Nat.cast_nonneg _) B0) ε0
  refine ⟨M,M0,?_⟩
  intro n β hβ base W thermal N cuts read
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  let T := fun (v : Fin (N+1)) (w : PairedHistory N a n) =>
    (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 v).1
  have Tc (v : Fin (N+1)) : Continuous (T v) := by
    induction v using Fin.cases with
    | zero => exact continuous_fst.fst
    | succ j => exact ((continuous_apply j).comp continuous_snd).fst
  have Sc := scaled_closed_return_read_continuous (a := a) β base W
  have rc (i : Fin M) : Continuous (read i) := Sc.comp (Tc _)
  change (1/2:ℝ) ≤ μ.real {w | ∃ i j : Fin M, i < j ∧ dist (read i w) (read j w) < ε}
  apply recurrence μ read (fun i => (rc i).measurable)
    (fun i => ((rc i).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  intro i
  let D := fun j (X : Leaf SUtwo a n) =>
    returnChord (travel (spatialSliceLinks X) (base j) (W j)) 1 ^ 2
  have Dcont (j) : Continuous (D j) := by
    have h (X) : ‖scaledClosedReturnRead (a := a) β base W X j‖^2 = β*D j X := by
      unfold scaledClosedReturnRead D returnChord
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
        Real.sq_sqrt (zero_le_one.trans hβ),Orient.lift_one]
    have βp : 0 < β := zero_lt_one.trans_le hβ
    have eq : D j = fun X => ‖scaledClosedReturnRead (a := a) β base W X j‖^2/β := by
      funext X
      rw [h,mul_div_cancel_left₀ _ βp.ne']
    rw [eq]
    exact (((continuous_apply j).comp Sc).norm.pow 2).div_const _
  have term (j : J) :
      (∫ w, ‖read i w j‖^2 ∂μ) ≤ B := by
    have point (w) : ‖read i w j‖^2 = β*D j (T (cuts i).castSucc w) := by
      change ‖scaledClosedReturnRead (a := a) β base W (T (cuts i).castSucc w) j‖^2 = _
      unfold scaledClosedReturnRead D returnChord
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
        Real.sq_sqrt (zero_le_one.trans hβ),Orient.lift_one]
    let f := fun z : Leaf SUtwo a n × Leaf SUtwo a n => D j z.1
    have fb : BM f := by
      have h : Continuous f := (Dcont j).comp continuous_fst
      obtain ⟨K,hK⟩ := (isCompact_univ.image h.abs).bddAbove
      exact ⟨h.measurable,K,fun z => hK ⟨z,Set.mem_univ _,rfl⟩⟩
    have integral := wilson_stationary_pair_path_adjacent_first_mean (zero_le_one.trans hβ) (cuts i) fb
    have avg := thermal j
    simp_rw [point,integral_const_mul]
    change (∫ w,D j (T (cuts i).castSucc w) ∂μ) = _ at integral
    rw [integral]
    exact avg
  calc
    _ ≤ ∫ w,∑ j, ‖read i w j‖^2 ∂μ := by
      have int (j : J) : Integrable (fun w => ‖read i w j‖^2) μ :=
        (((continuous_apply j).comp (rc i)).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      apply integral_mono (((rc i).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_finsetSum _ (fun j _ => int j))
      intro w
      have nn : 0 ≤ ∑ j, ‖read i w j‖^2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have le : ‖read i w‖ ≤ Real.sqrt (∑ j, ‖read i w j‖^2) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun j =>
          (Real.le_sqrt (norm_nonneg _) nn).mpr
            (Finset.single_le_sum (f := fun j => ‖read i w j‖^2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)))
      exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (Real.sq_sqrt nn)
    _ ≤ _ := by
      have int (j : J) : Integrable (fun w => ‖read i w j‖^2) μ :=
        (((continuous_apply j).comp (rc i)).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ (fun j _ => int j)]
      exact (Finset.sum_le_sum fun j _ => term j).trans_eq (by simp)


set_option maxHeartbeats 1350000 in
/-- Common-source closed returns recur in the actual stationary
Wilson history. The number of samples depends on the size and
length of the read family and the tolerance, uniformly in the
lattice side length, coupling and gaps between selected cuts. -/
theorem wilson_closed_return_family_recurrence {J : Type*} [Fintype J]
    (L : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {n : Side} (_hn : 2 ≤ n.val) {β : ℝ} (_hβ : 1 ≤ β)
        (base : J → Site n) (P Q : J → Walk)
        (_lenP : ∀ j, (P j).length ≤ L) (_lenQ : ∀ j, (Q j).length ≤ L)
        {N : ℕ} (cuts : Fin M → Fin N),
      let read := fun i (w : PairedHistory N a n) =>
        let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
        scaledSwapReturnRead β base P Q ((node (cuts i).castSucc).1)
      (1/2:ℝ) ≤ (wilsonStationaryPairPathLaw β N).real
        {w | ∃ i j : Fin M, i < j ∧ dist (read i w) (read j w) < ε} := by
  let C := wilsonVacuumLocalThermalConstant a
  have C0 : 0 ≤ C := by
    unfold C wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  let B := 8*(L:ℝ)^4*C
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨M,M0,recurrence⟩ := wilson_thermal_spatial_read_family_recurrence (a := a) (J := J) B0 ε0
  refine ⟨M,M0,?_⟩
  intro n hn β hβ base P Q lenP lenQ N cuts
  apply recurrence hβ base (fun j => signedSwapClosure (P j) (Q j)) _ cuts
  intro ν K h d j
  have avg := vacuum_swapped_spatial_return_thermal_mean (a := a) hn hβ (base j) (P j) (Q j)
  have lP : ((P j).length:ℝ) ≤ L := by exact_mod_cast lenP j
  have lQ : ((Q j).length:ℝ) ≤ L := by exact_mod_cast lenQ j
  have sq := pow_le_pow_left₀ (by positivity)
    (mul_le_mul lP lQ (Nat.cast_nonneg _) (Nat.cast_nonneg L)) 2
  dsimp [B,C] at avg ⊢
  nlinarith only [avg,mul_le_mul_of_nonneg_right sq C0]

/-- Each actual closed walk with zero lifted displacement supplies
a return name on the stationary Wilson source. The whole read
family uses one sample count independent of the native cutoff. -/
theorem wilson_contractible_return_family_recurrence {J : Type*} [Fintype J]
    (L : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {n : Side} (_hn : 2 ≤ n.val) {β : ℝ} (_hβ : 1 ≤ β)
        (base : J → Site n) (W : J → Walk)
        (_len : ∀ j, (W j).length ≤ L)
        (_closed : ∀ j d, signedAxisDisplacement (W j) d = 0)
        {N : ℕ} (cuts : Fin M → Fin N),
      let read := fun i (w : PairedHistory N a n) =>
        let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
        scaledClosedReturnRead β base W ((node (cuts i).castSucc).1)
      (1/2:ℝ) ≤ (wilsonStationaryPairPathLaw β N).real
        {w | ∃ i j : Fin M, i < j ∧ dist (read i w) (read j w) < ε} := by
  let C := wilsonVacuumLocalThermalConstant a
  have C0 : 0 ≤ C := by
    unfold C wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num)))
  let B := 8*(L:ℝ)^4*C
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨M,M0,recurrence⟩ := wilson_thermal_spatial_read_family_recurrence (a := a) (J := J) B0 ε0
  refine ⟨M,M0,?_⟩
  intro n hn β hβ base W len closed N cuts
  apply recurrence hβ base W _ cuts
  intro ν K h d j
  have avg := vacuum_contractible_spatial_return_thermal_mean (a := a) hn hβ (base j) (W j) (closed j)
  have l : ((W j).length:ℝ) ≤ L := by exact_mod_cast len j
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) l 4) C0
  dsimp [B,C] at avg ⊢
  nlinarith only [avg,h]

/-- A finite return cover supplies a fixed pair of cuts on a positive
part of the law. The cuts can be chosen before reading that part. -/
theorem fixed_occurrence_pair_of_return_mass {H E : Type*} [MeasurableSpace H]
    [PseudoMetricSpace E] (μ : Measure H) [IsFiniteMeasure μ] {M : ℕ} (M0 : 0 < M)
    (read : Fin M → H → E) (ε : ℝ)
    (mass : (1/2:ℝ) ≤ μ.real {h | ∃ i j : Fin M, i < j ∧ dist (read i h) (read j h) < ε}) :
    ∃ i j : Fin M, i < j ∧
      1/(2*(M:ℝ)^2) ≤ μ.real {h | dist (read i h) (read j h) < ε} := by
  classical
  let Event := fun (p : Fin M × Fin M) =>
    if p.1 < p.2 then {h | dist (read p.1 h) (read p.2 h) < ε} else ∅
  have total : {h | ∃ i j : Fin M, i < j ∧ dist (read i h) (read j h) < ε} =
      ⋃ p, Event p := by
    ext h
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i,j,lt,h⟩
      exact ⟨(i,j),by simpa [Event,lt] using h⟩
    · rintro ⟨⟨i,j⟩,h⟩
      by_cases lt : i < j
      · exact ⟨i,j,lt,by simpa [Event,lt] using h⟩
      · simp [Event,lt] at h
  have cap := (total ▸ mass).trans (measureReal_iUnion_fintype_le (μ := μ) Event)
  let t : ℝ := 1/(2*(M:ℝ)^2)
  have tp : 0 < t := by
    dsimp [t]
    exact one_div_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos (by exact_mod_cast M0)))
  by_contra! no
  have small (p : Fin M × Fin M) : μ.real (Event p) < t := by
    by_cases lt : p.1 < p.2
    · simpa only [Event,if_pos lt,t] using no p.1 p.2 lt
    · simpa only [Event,if_neg lt,measureReal_empty] using tp
  let _ : Nonempty (Fin M) := ⟨⟨0,M0⟩⟩
  have sumlt : (∑ p, μ.real (Event p)) < ∑ _ : Fin M × Fin M,t :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => small p)
  have norm : (∑ _ : Fin M × Fin M,t) = 1/2 := by
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,t]
    field_simp [show (M:ℝ) ≠ 0 by exact_mod_cast M0.ne']
  linarith only [sumlt,cap,norm]


/-- A closed comparison shorter than one period has zero lifted
displacement. Closure here excludes winding by the actual word
length, without choosing an orientation of a periodic seam. -/
theorem short_closed_return_zero_displacement (b : Site n) (w : Walk)
    (closed : stop b w = b) (short : w.length < n.val) :
    ∀ d, signedAxisDisplacement w d = 0 := by
  intro d
  have hw := signed_return_closed_winding b w closed d
  have hP : (w.count (posDir d):ℤ) ≤ (w.length:ℤ) := by
    exact_mod_cast (List.count_le_length (a := posDir d) (l := w))
  have hQ : (w.count (negDir d):ℤ) ≤ (w.length:ℤ) := by
    exact_mod_cast (List.count_le_length (a := negDir d) (l := w))
  have hlen : (w.length:ℤ) < (n.val:ℤ) := by exact_mod_cast short
  have hi : signedAxisDisplacement w d < (n.val:ℤ) := by
    unfold signedAxisDisplacement
    omega
  have lo : -signedAxisDisplacement w d < (n.val:ℤ) := by
    unfold signedAxisDisplacement
    omega
  by_cases nonneg : 0 ≤ signedAxisDisplacement w d
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt nonneg hi hw
  · have h := Int.eq_zero_of_dvd_of_nonneg_of_lt
      (neg_nonneg.mpr (le_of_lt (lt_of_not_ge nonneg))) lo (Int.dvd_neg.mpr hw)
    omega

/-- Put the seam at an omitted coordinate of each box axis. Every
held link then has an integer successor in the same chart. -/
private theorem pinned_box_held_collar_has_integer_chart
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (proper : ∀ d, ∃ x : Per n, x ∉ box d) :
    ∃ b : Row a n, ∀ l : WilsonFreeHistoryLink N a n,
      (l.1.succ,l.2) ∈ pinnedHeldCollar (pinnedBoxRegion times box) →
      (l.2.1 l.2.2-b l.2.2).val+1 < n.val := by
  classical
  choose hole missing using proper
  let b : Row a n := fun d => hole d+1
  refine ⟨b,fun l hl => ?_⟩
  let d := l.2.2
  let x := l.2.1 d
  have hx : x ∈ box d := (Finset.mem_filter.mp (Finset.mem_inter.mp hl).2).2.2.1 d
  let y : Per n := x-b d
  change y.val+1 < n.val
  by_contra! beyond
  have eq : y.val+1 = n.val := by have := ZMod.val_lt y; omega
  have z : ((y.val+1 : ℕ) : Per n) = 0 := by rw [eq,ZMod.natCast_self]
  rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at z
  have back : x-hole d = y+1 := by dsimp [y,b]; abel
  exact missing d ((sub_eq_zero.mp (back.trans z)) ▸ hx)

set_option maxHeartbeats 1200000 in
/-- Pisot's geometric receipt bound applies to the actual one-sheet
conditional minima after ordered Wilson pullback. The same six-link
returns occur in the slow charge of a buffered box. -/
theorem pisot_refined_wilson_incident_minimum (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ k C : ℕ, 0 < k ∧ ∀ (m : ℕ) (n : Side), 6 < n.val →
      ∀ (l : Edge (Site n)) (U : Config SUtwo n),
        let Y := substitutionTorusReturnField sigma m U
        let d := ((Orient.through l).card : ℝ)
        ((d-‖Orient.sq Y l‖)/d)/beta^m ≤ 2*(C:ℝ)*(1/2)^(m/k) := by
  classical
  obtain ⟨k,C,k0,pay⟩ := pisot_torus_return_price_normalized sigma pisot irreducible lengths 6
  refine ⟨k,C,k0,?_⟩
  intro m n short l U Y d
  let P := Orient.through l
  let w := fun p q => Orient.complementaryFaceArc p (Orient.pos l p) ++
    reverse (Orient.complementaryFaceArc q (Orient.pos l q))
  let base : Cover := fun i => (l.1 i).val
  have base_eq : exchangeTorusSite n base = l.1 := by
    funext i
    simp [exchangeTorusSite,base]
  let rate := 2*(C:ℝ)*(1/2)^(m/k)
  have price (p : Face (Per n)) (hp : p ∈ P) (q : Face (Per n)) (hq : q ∈ P) :
      SUtwo.price (travel Y l.1 (w p q))/beta^m ≤ rate := by
    have len : (w p q).length = 6 := by simp [w,reverse]
    have closed : stop l.1 (w p q) = l.1 := (Orient.complementary_faces_closed_return Y l p q hp hq).1
    have lift : stop base (w p q) = base := by
      funext i
      have short' : (w p q).length < n.val := by simpa only [len] using short
      rw [cover_signed_stop,short_closed_return_zero_displacement l.1 (w p q) closed short' i,add_zero]
    rw [← base_eq]
    exact pay base (w p q) len lift m n U
  let total := ∑ p ∈ P, ∑ q ∈ P, SUtwo.price (travel Y l.1 (w p q))
  have budget : total/beta^m ≤ d^2*rate := by
    unfold total
    simp_rw [Finset.sum_div]
    calc
      _ ≤ ∑ p ∈ P,∑ q ∈ P,rate :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => price p hp q hq
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,d,P,pow_two,mul_assoc]
  have minimum : d-‖Orient.sq Y l‖ = total/(d+‖Orient.sq Y l‖) :=
    wilson_incident_minimum_eq_complementary_returns l Y
  have d0 : 0 < d := by
    dsimp [d]
    exact_mod_cast (Orient.through_nonempty l).card_pos
  have h0 : 0 < d+‖Orient.sq Y l‖ := d0.trans_le (le_add_of_nonneg_right (norm_nonneg _))
  have b0 := pow_pos (zero_lt_one.trans pisot.2.1) m
  calc
    _ = (total/beta^m)/((d+‖Orient.sq Y l‖)*d) := by
      rw [minimum]
      field_simp [b0.ne',d0.ne',h0.ne']
    _ ≤ (d^2*rate)/((d+‖Orient.sq Y l‖)*d) :=
      div_le_div_of_nonneg_right budget (mul_nonneg h0.le d0.le)
    _ ≤ rate := by
      apply (div_le_iff₀ (mul_pos h0 d0)).mpr
      have hd : d^2 ≤ (d+‖Orient.sq Y l‖)*d := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) d0.le
      simpa only [mul_comm rate] using mul_le_mul_of_nonneg_right hd (show 0 ≤ rate by positivity)

private def nativeHeldCoverBase (F : HeldShellForest R) (v : {l // wilsonShellInterior R l}) : Cover :=
  fun d => (plane a 0 (F.rootVertex v.1.2.1) d).val

private def nativeHeldCycleBill (F : HeldShellForest R) (z : PairedHistory N a n) : ℝ :=
  ∑ v ∈ heldCutCycleMembers F,
    let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2)
      (exchangeTorusSite n (nativeHeldCoverBase F v)) (F.nativeCycle v.1)
    (heldCutMemberWeight R v : ℝ)*(returnChord u.1 u.2)^2

private def refinedHeldCycleBill (sigma : PisotSpec.Subst 4) (F : HeldShellForest R)
    (m : ℕ) (t : Cover) {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf) : ℝ :=
  ∑ v ∈ heldCutCycleMembers F,
    let root := exchangeTorusSite nf (t+(sigma.mat^m).mulVec (nativeHeldCoverBase F v))
    let w := refineReturnWalk (substitutionReturnPath sigma m) (F.nativeCycle v.1)
    let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) root w
    (heldCutMemberWeight R v : ℝ)*(returnChord u.1 u.2)^2

/-- The Pisot-refined bill is indexed by exactly the source crossings
that carry the native likelihood charge. When two crossings have the
same held link, its refined return is paid at both occurrences. -/
theorem refined_held_cycle_bill_eq_crossings (sigma : PisotSpec.Subst 4)
    (hn : 2 ≤ n.val) (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (parent : 0 ∉ times) (buffer : Fin.last N ∉ times)
    (F : HeldShellForest (pinnedBoxRegion times box)) (m : ℕ) (t : Cover)
    {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf) :
    let R := pinnedBoxRegion times box
    let hold := wilsonBoxHeldOccurrence times box parent buffer
    refinedHeldCycleBill sigma F m t z =
      ∑ i ∈ (Finset.univ : Finset (pinnedCutInteractions R)).filter
        (fun i => (hold i).1 ∉ F.parentOccurrences),
        let v := hold i
        let root := exchangeTorusSite nf (t+(sigma.mat^m).mulVec (nativeHeldCoverBase F v))
        let w := refineReturnWalk (substitutionReturnPath sigma m) (F.nativeCycle v.1)
        let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) root w
        (returnChord u.1 u.2)^2 := by
  intro R hold
  symm
  exact wilson_box_held_cycle_occurrence_sum hn times box parent buffer F (fun v =>
    let root := exchangeTorusSite nf (t+(sigma.mat^m).mulVec (nativeHeldCoverBase F v))
    let w := refineReturnWalk (substitutionReturnPath sigma m) (F.nativeCycle v.1)
    let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) root w
    (returnChord u.1 u.2)^2)

private theorem refine_return_at_zero (sigma : PisotSpec.Subst 4) (w : Walk) :
    refineReturnWalk (substitutionReturnPath sigma 0) w = w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have base : refineReturnWalk (substitutionReturnPath sigma 0) [d] = [d] := by
      rcases d with ⟨axis,neg|neg⟩ <;> rfl
    change refineReturnWalk (substitutionReturnPath sigma 0) ([d] ++ w) = [d] ++ w
    rw [refine_return_append,base,ih]

/-- At depth zero there is exact equality with the unrefined native
bill, with the same root, recorded field and crossing multiplicity. -/
theorem refined_held_cycle_bill_at_zero (sigma : PisotSpec.Subst 4)
    (F : HeldShellForest R) (z : PairedHistory N a n) :
    refinedHeldCycleBill sigma F 0 0 z = nativeHeldCycleBill F z := by
  unfold refinedHeldCycleBill nativeHeldCycleBill
  simp only [pow_zero, Matrix.one_mulVec, zero_add, refine_return_at_zero]

/-- The sum of squared two-history readings of a finite family of
refined cover returns, with its original incidence weights. -/
def refinedReturnFamilyBill {J : Type} [Fintype J] (sigma : PisotSpec.Subst 4)
    (b : J → Cover) (path : J → Walk) (weight : J → ℝ) (m : ℕ) (t : Cover)
    {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf) : ℝ :=
  ∑ v : J,
    let root := exchangeTorusSite nf (t+(sigma.mat^m).mulVec (b v))
    let w := refineReturnWalk (substitutionReturnPath sigma m) (path v)
    let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) root w
    weight v*(returnChord u.1 u.2)^2

set_option maxHeartbeats 1200000 in
/-- A finite family of closed returns uses one refinement rate and
one recorded time translation, also after weighting by survival. -/
theorem pisot_stationary_weighted_return_family_thermal (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) :
    ∃ k : ℕ, 0 < k ∧ ∀ {J : Type} [Fintype J] (b : J → Cover) (path : J → Walk),
      (∀ i, stop (b i) (path i) = b i) → ∀ (weight : J → ℝ), (∀ i, 0 ≤ weight i) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ∃ (t : Cover) (M : ℕ),
        ∀ (nf : Side) (Nf : ℕ), M < nf.val → M ≤ Nf →
          ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory Nf a nf → ℝ), BM W →
            (∀ z, 0 ≤ W z) → (∀ z, W z ≤ 1) →
              (β*(∫ z,W z*refinedReturnFamilyBill sigma b path weight m t z
                ∂wilsonStationaryPairPathLaw β Nf)/lambda^(2*m) ≤
                B*((1/2)^(m/k))^2) ∧
              ∀ v : J, let root := exchangeTorusSite nf (t+(sigma.mat^m).mulVec (b v))
                let w := refineReturnWalk (substitutionReturnPath sigma m) (path v)
                ∀ e ∈ returnReadLinks root w, (e.1 a).val < Nf := by
  classical
  obtain ⟨k,k0,estimate⟩ := pisot_stationary_wilson_return_family_thermal sigma pisot irreducible lengths a
  refine ⟨k,k0,?_⟩
  intro members _ b path closed weight weight0
  obtain ⟨C,bound⟩ := estimate b path closed
  let B := 32*wilsonVacuumLocalThermalConstant a * ∑ v : members, weight v*(C v:ℝ)^2
  have nonneg : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  refine ⟨B,mul_nonneg (mul_nonneg (by norm_num) nonneg)
    (Finset.sum_nonneg fun i _ => mul_nonneg (weight0 i) (sq_nonneg _)),fun m => ?_⟩
  obtain ⟨t,M,h⟩ := bound m
  refine ⟨t,M,fun nf Nf hnf hNf β hβ W wb W0 W1 => ?_⟩
  refine ⟨?_,fun v => (h nf Nf hnf hNf hβ W wb W1 v).1⟩
  let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) Nf
  let T (v : members) (z : Leaf SUtwo a nf × (Fin Nf → Leaf SUtwo a nf)) :=
    travel (stationaryHistoryTorusField z.1 z.2) (exchangeTorusSite nf (t+(sigma.mat^m).mulVec (b v)))
      (refineReturnWalk (substitutionReturnPath sigma m) (path v))
  let P (v : members) (z : PairedHistory Nf a nf) :=
    SUtwo.price (T v (pairedHistoryFirst z)) + SUtwo.price (T v (pairedHistorySecond z))
  let G (v : members) (z : PairedHistory Nf a nf) :=
    (returnChord (T v (pairedHistoryFirst z)) (T v (pairedHistorySecond z)))^2
  have tc (v : members) : Continuous (T v) :=
    (continuous_travel _ _).comp continuous_stationary_history_torus_field
  have first : Continuous (pairedHistoryFirst (a := a) (n := nf) (N := Nf)) :=
    continuous_fst.fst.prodMk
      (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).fst)
  have second : Continuous (pairedHistorySecond (a := a) (n := nf) (N := Nf)) :=
    continuous_fst.snd.prodMk
      (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).snd)
  have pc (v : members) : Continuous (P v) :=
    ((SUtwo.continuous_price.comp (tc v)).comp first).add
      ((SUtwo.continuous_price.comp (tc v)).comp second)
  have gc (v : members) : Continuous (G v) := by
    let L : SUtwo.El → ℍ[ℝ] := fun u => (Orient.lift u : ℍ[ℝ])
    have Lc : Continuous L := continuous_subtype_val.comp Orient.lift_cont
    exact (((Lc.comp (tc v)).comp first).sub ((Lc.comp (tc v)).comp second)).norm.pow 2
  have bounded {f : PairedHistory Nf a nf → ℝ} (fc : Continuous f) : BM f := by
    obtain ⟨B,hB⟩ := (isCompact_univ.image fc.abs).bddAbove
    exact ⟨fc.measurable,B,fun z => hB ⟨z,Set.mem_univ _,rfl⟩⟩
  have pt (v : members) (z : PairedHistory Nf a nf) : G v z ≤ 4*P v z := by
    let u := T v (pairedHistoryFirst z)
    let w := T v (pairedHistorySecond z)
    have tri := returnChord_triangle u 1 w
    rw [returnChord_symm 1 w] at tri
    have sq := pow_le_pow_left₀ (show 0 ≤ returnChord u w from norm_nonneg _) tri 2
    change (returnChord u w)^2 ≤ 4*(SUtwo.price u+SUtwo.price w)
    nlinarith only [sq,return_chord_identity_sq u,return_chord_identity_sq w,
      sq_nonneg (returnChord u 1-returnChord w 1)]
  have each (v : members) : β*(∫ z,W z*G v z ∂μ)/lambda^(2*m) ≤
      32*wilsonVacuumLocalThermalConstant a*((C v:ℝ)*(1/2)^(m/k))^2 := by
    have est := (h nf Nf hnf hNf hβ W wb W1 v).2
    change β*(∫ z,W z*P v z ∂μ)/lambda^(2*m) ≤ _ at est
    have g := (wb.mul (bounded (gc v))).int (μ := μ)
    have p := (wb.mul (bounded (pc v))).int (μ := μ)
    have comp := integral_mono g (p.const_mul 4) fun z =>
      (mul_le_mul_of_nonneg_left (pt v z) (W0 z)).trans_eq (by ring)
    rw [integral_const_mul] at comp
    have den := pow_nonneg (zero_lt_one.trans pisot.2.1).le (2*m)
    have mono := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left comp (zero_le_one.trans hβ)) den
    exact mono.trans ((le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left est (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)))
  have sum_bound : β*(∫ z,W z*refinedReturnFamilyBill sigma b path weight m t z ∂μ)/lambda^(2*m) ≤
      ∑ v : members, weight v*(32*wilsonVacuumLocalThermalConstant a*((C v:ℝ)*(1/2)^(m/k))^2) := by
    simp_rw [refinedReturnFamilyBill, Finset.mul_sum, ← mul_assoc]
    -- The two components are the original reads on the two fine histories.
    simp_rw [HeldShellForest.travel_pair_projections]
    change
      β*(∫ z, ∑ v : members, (W z*weight v)*G v z ∂μ)/lambda^(2*m) ≤ _
    have int (v : members) : Integrable (fun z => (W z*weight v)*G v z) μ :=
      ((wb.mul (BM.const (weight v))).mul (bounded (gc v))).int
    rw [integral_finsetSum Finset.univ (fun v _ => int v),Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro v _
    simp_rw [show ∀ z, (W z*weight v)*G v z = (weight v)*(W z*G v z) by intro; ring]
    rw [integral_const_mul]
    calc
      _ = weight v*(β*(∫ z,W z*G v z ∂μ)/lambda^(2*m)) := by ring
      _ ≤ weight v*(32*wilsonVacuumLocalThermalConstant a*((C v:ℝ)*(1/2)^(m/k))^2) :=
        mul_le_mul_of_nonneg_left (each v) (weight0 v)
      _ = _ := by ring
  refine sum_bound.trans_eq ?_
  unfold B
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  ring


set_option maxHeartbeats 1200000 in
/-- The entire held bill of a proper native box has a single simultaneous
Pisot refinement estimate. The base family is the exact spacetime return
of each non-tree member, with the original crossing-plaquette incidence
weight. -/
theorem wilson_box_pisot_held_family_thermal (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (hn : 2 ≤ n.val) (hN : 0 < N) (noWrapTime : N < n.val)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (proper : ∀ d, ∃ x : Per n, x ∉ box d) :
    let R := pinnedBoxRegion times box
    ∃ F : HeldShellForest R,
      (∀ z : PairedHistory N a n,
        let x := ((joinStationaryShell R).symm z).1
        (∑ v ∈ heldCutMembers R, heldCutMemberWeight R v *
          (returnChord (F.basedLink x v).1 (F.basedLink x v).2)^2) = nativeHeldCycleBill F z) ∧
      ∃ k : ℕ, 0 < k ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ∃ (t : Cover) (M : ℕ),
        ∀ (nf : Side) (Nf : ℕ), M < nf.val → M ≤ Nf →
          ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory Nf a nf → ℝ), BM W →
            (∀ z, 0 ≤ W z) → (∀ z, W z ≤ 1) →
              β*(∫ z,W z*refinedHeldCycleBill sigma F m t z ∂wilsonStationaryPairPathLaw β Nf)/lambda^(2*m) ≤
                B*((1/2)^(m/k))^2 := by
  classical
  intro R
  obtain ⟨F,parent,root⟩ := held_shell_forest_exists R hN
  obtain ⟨origin,chart⟩ := pinned_box_held_collar_has_integer_chart times box proper
  refine ⟨F,?_⟩
  let members := heldCutCycleMembers F
  let b (v : members) := nativeHeldCoverBase F v.1
  let path (v : members) := F.nativeCycle v.1
  let weight (v : members) : ℝ := heldCutMemberWeight R v.1
  have collar (v : members) : (v.1.1.1.succ,v.1.1.2) ∈ pinnedHeldCollar R :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).2
  have rootAt (v : members) :
      F.rootVertex v.1.1.2.1 = F.rootVertex (forward a v.1.1.2.1 v.1.1.2.2) :=
    root v.1.1 (collar v)
  refine ⟨?_,?_⟩
  · intro z x
    have coord (v : members) : exchangeTorusSite n (b v) = plane a 0 (F.rootVertex v.1.1.2.1) := by
      funext d
      simp only [b,nativeHeldCoverBase,exchangeTorusSite,Int.cast_natCast,ZMod.natCast_zmod_val]
    have xRead : x = fun l : {v // wilsonShellInterior R v} =>
        pinnedHistoryLink z.1 z.2 (l.1.1.succ,l.1.2) := rfl
    rw [← held_cut_chord_off_parents F x]
    unfold nativeHeldCycleBill
    apply Finset.sum_congr rfl
    intro v hv
    let j : members := ⟨v,hv⟩
    have eq := (F.native_cycle_reads_based_link z.1 z.2 noWrapTime v (rootAt j)).2
    rw [← xRead] at eq
    change _ = (heldCutMemberWeight R v : ℝ)*(returnChord
      (travel (HeldShellForest.nativeHistoryLinks z.1 z.2) (exchangeTorusSite n (b j)) (F.nativeCycle v.1)).1
      (travel (HeldShellForest.nativeHistoryLinks z.1 z.2) (exchangeTorusSite n (b j)) (F.nativeCycle v.1)).2)^2
    rw [coord,eq]
  have closed (v : members) : stop (b v) (path v) = b v := by
    change stop (b v) (F.nativeCycle v.1) = b v
    rw [F.native_cycle_cover_stop]
    funext d
    rw [cover_signed_stop, F.spatial_cycle_zero_displacement_of_chart origin hn
      (fun u hu => chart (F.link u) (parent u hu)) v.1.1 (rootAt v) (chart v.1.1 (collar v)) d,add_zero]
  obtain ⟨k,k0,estimate⟩ := pisot_stationary_weighted_return_family_thermal sigma pisot irreducible lengths a
  obtain ⟨B,B0,bound⟩ := estimate b path closed weight (fun _ => Nat.cast_nonneg _)
  refine ⟨k,k0,B,B0,fun m => ?_⟩
  obtain ⟨t,M,h⟩ := bound m
  refine ⟨t,M,fun nf Nf hnf hNf β hβ W wb W0 W1 => ?_⟩
  have eq (z : PairedHistory Nf a nf) :
      refinedReturnFamilyBill sigma b path weight m t z = refinedHeldCycleBill sigma F m t z := by
    let pay (v : {l // wilsonShellInterior R l}) : ℝ :=
      let root := exchangeTorusSite nf (t+(sigma.mat^m).mulVec (nativeHeldCoverBase F v))
      let path := refineReturnWalk (substitutionReturnPath sigma m) (F.nativeCycle v.1)
      let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) root path
      heldCutMemberWeight R v*(returnChord u.1 u.2)^2
    change (∑ v : members, pay v.1) = ∑ v ∈ heldCutCycleMembers F,pay v
    exact Finset.sum_coe_sort (heldCutCycleMembers F) pay
  simpa only [eq] using (h nf Nf hnf hNf hβ W wb W0 W1).1

/-- Recutting the fine history through a fixed integer chart is
continuous in the original recorded fine links. -/
theorem continuous_refined_wilson_history (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} :
    Continuous (refinedWilsonHistory (N := N) (nf := nf) (Nf := Nf) sigma m t b) := by
  have first : Continuous (pairedHistoryFirst (a := a) (n := nf) (N := Nf)) :=
    continuous_fst.fst.prodMk
      (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).fst)
  have second : Continuous (pairedHistorySecond (a := a) (n := nf) (N := Nf)) :=
    continuous_fst.snd.prodMk
      (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).snd)
  have read (s : ℕ) (e : Tile a n) :
      Continuous (fun z : PairedHistory Nf a nf => chartedHistoryRead a
        (refinedWilsonCoverLinks sigma m t z) (heldIntegerRow b e.1) s e.2.val) := by
    let x := heldIntegerRow b e.1
    let route := (HeldShellForest.timeRise a s ++ [posDir e.2.val]) ++ reverse (HeldShellForest.timeRise a s)
    let w := refineReturnWalk (substitutionReturnPath sigma m) route
    let root := exchangeTorusSite nf (t+(sigma.mat^m).mulVec x)
    let T (z : Leaf SUtwo a nf × (Fin Nf → Leaf SUtwo a nf)) :=
      travel (stationaryHistoryTorusField z.1 z.2) root w
    have tc : Continuous T :=
      (continuous_travel _ _).comp continuous_stationary_history_torus_field
    change Continuous (fun z => travel (refinedWilsonCoverLinks sigma m t z) x route)
    have eq (z : PairedHistory Nf a nf) :
        travel (refinedWilsonCoverLinks sigma m t z) x route =
          (T (pairedHistoryFirst z),T (pairedHistorySecond z)) := by
      rw [refined_wilson_cover_travel,HeldShellForest.travel_pair_projections]
      rfl
    simp_rw [eq]
    exact (tc.comp first).prodMk (tc.comp second)
  exact ((continuous_pi fun e => (read 0 e).fst).prodMk
    (continuous_pi fun e => (read 0 e).snd)).prodMk
      (continuous_pi fun j => (continuous_pi fun e => (read (j.val+1) e).fst).prodMk
        (continuous_pi fun e => (read (j.val+1) e).snd))

/-- Swapping the fine sheets swaps the recut histories. All transports
keep their original chronology and their order of multiplication. -/
theorem refined_wilson_history_swap (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf) :
    refinedWilsonHistory (N := N) sigma m t b (swapPairedHistory z) =
      swapPairedHistory (refinedWilsonHistory sigma m t b z) := by
  have read (s : ℕ) (e : Tile a n) :
      chartedHistoryRead a (refinedWilsonCoverLinks sigma m t (swapPairedHistory z))
        (heldIntegerRow b e.1) s e.2.val =
      (chartedHistoryRead a (refinedWilsonCoverLinks sigma m t z)
        (heldIntegerRow b e.1) s e.2.val).swap := by
    unfold chartedHistoryRead
    rw [refined_wilson_cover_travel,refined_wilson_cover_travel,
      HeldShellForest.travel_pair_projections,HeldShellForest.travel_pair_projections]
    rfl
  apply Prod.ext
  · change _ = (Prod.swap _)
    apply Prod.ext
    · funext e
      exact congrArg Prod.fst (read 0 e)
    · funext e
      exact congrArg Prod.snd (read 0 e)
  · funext j
    apply Prod.ext
    · funext e
      exact congrArg Prod.fst (read (j.val+1) e)
    · funext e
      exact congrArg Prod.snd (read (j.val+1) e)

private theorem pinned_pair_crossing_price_le_four (w : PairedHistory N a n)
    (i : PinnedInteraction N a n) : pinnedPairPlaquettePrice w.1 w.2 i ≤ 4 := by
  rcases i with u | ⟨j,e|f|f⟩
  · simp [pinnedPairPlaquettePrice]
  all_goals
    change SUtwo.price _ + SUtwo.price _ ≤ 4
    exact (add_le_add (SUtwo.price_range _).2 (SUtwo.price_range _).2).trans_eq (by norm_num)

set_option maxHeartbeats 1000000 in
/-- A bound on the normalized held crossings controls the normalized
signed box action. The exterior estimate counts only the crossings
that survived the forest cancellation. -/
theorem wilson_box_crossing_action_normalized {β : ℝ} (hβ : 0 ≤ β)
    (μ : Measure (PairedHistory N a n)) [IsProbabilityMeasure μ]
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (parent : 0 ∉ times) (buffer : Fin.last N ∉ times)
    (scale : ℝ) (scale_pos : 0 < scale) (B : ℝ) (B0 : 0 ≤ B) :
    let R := pinnedBoxRegion times box
    let cut := pinnedCutInteractions R
    ∀ (F : HeldShellForest R) (W : PairedHistory N a n → ℝ), BM W → (∀ w, 0 ≤ W w) →
      let hold := wilsonBoxHeldOccurrence times box parent buffer
      let active := (Finset.univ : Finset cut).filter (fun i => (hold i).1 ∉ F.parentOccurrences)
      β*(∫ w,W w*(∑ i ∈ active, heldBasedChordSq F (hold i) w) ∂μ)/scale ≤ B →
        (∫ w,W w*|selectedShellLogAction β R F.frame w| ∂μ)/scale ≤
          B+2*Real.sqrt (B*(4*β*(active.card:ℝ)*(∫ w,W w ∂μ)/scale)) := by
  classical
  intro R cut F W wb W0 hold active held
  let H (i : cut) := β*(∫ w,W w*heldBasedChordSq F (hold i) w ∂μ)
  let P (i : cut) := β*(∫ w,W w*pinnedPairPlaquettePrice w.1 w.2 i.1 ∂μ)
  let Hp := ∑ i ∈ active,H i
  let Pp := ∑ i ∈ active,P i
  let exterior := 4*β*(active.card:ℝ)*(∫ w,W w ∂μ)
  have h0 (i : cut) : 0 ≤ H i :=
    mul_nonneg hβ (integral_nonneg fun w => mul_nonneg (W0 w) (sq_nonneg _))
  have p0 (i : cut) : 0 ≤ P i := by
    apply mul_nonneg hβ
    apply integral_nonneg
    intro w
    change 0 ≤ W w*pinnedPairPlaquettePrice w.1 w.2 i.1
    rw [pinned_pair_plaquette_price_eq_receipt]
    exact mul_nonneg (W0 w) (held_return_receipt_price_nonneg w.1 w.2 _)
  have sumH0 : 0 ≤ Hp := Finset.sum_nonneg fun i _ => h0 i
  have sumP0 : 0 ≤ Pp := Finset.sum_nonneg fun i _ => p0 i
  have scaledH : Hp/scale ≤ B := by
    have hi (i : cut) : Integrable (fun w => W w*heldBasedChordSq F (hold i) w) μ :=
      (wb.mul (held_based_chord_sq_bm F (hold i))).int
    simp_rw [Finset.mul_sum] at held
    rw [integral_finsetSum active (fun i _ => hi i),Finset.mul_sum] at held
    exact held
  have upperP : Pp ≤ exterior := by
    have single (i : cut) : P i ≤ 4*β*(∫ w,W w ∂μ) := by
      have px : BM (fun w : PairedHistory N a n => pinnedPairPlaquettePrice w.1 w.2 i.1) := by
        simp_rw [pinned_pair_plaquette_price_eq_receipt]
        exact held_return_receipt_price_bm (pinnedInteractionReceipt i.1)
      have b := integral_mono (μ := μ) (wb.mul px).int (wb.int.const_mul (4:ℝ)) fun w =>
        (mul_le_mul_of_nonneg_left (pinned_pair_crossing_price_le_four w i.1) (W0 w)).trans_eq (mul_comm _ _)
      rw [integral_const_mul] at b
      exact (mul_le_mul_of_nonneg_left b hβ).trans_eq (by ring)
    unfold Pp exterior
    refine (Finset.sum_le_sum fun i _ => single i).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    ring
  have scaledP := div_le_div_of_nonneg_right upperP scale_pos.le
  have cs : (∑ i ∈ active,Real.sqrt (H i*P i)) ≤ Real.sqrt (Hp*Pp) := by
    have b := Finset.sum_mul_sq_le_sq_mul_sq active (fun i => Real.sqrt (H i)) (fun i => Real.sqrt (P i))
    simp_rw [Real.sq_sqrt (h0 _),Real.sq_sqrt (p0 _),← Real.sqrt_mul (h0 _)] at b
    exact Real.le_sqrt_of_sq_le b
  have action := wilson_box_crossing_action_mean_of_measure hβ μ times box parent buffer F W wb W0
  change (∫ w,W w*|selectedShellLogAction β R F.frame w| ∂μ) ≤
    ∑ i ∈ active, (H i+2*Real.sqrt (H i*P i)) at action
  rw [Finset.sum_add_distrib] at action
  change _ ≤ Hp + _ at action
  have bound : (∑ i ∈ active,2*Real.sqrt (H i*P i)) ≤ 2*Real.sqrt (Hp*Pp) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left cs (by norm_num)
  have normalized := div_le_div_of_nonneg_right
    (action.trans (add_le_add le_rfl bound)) scale_pos.le
  refine normalized.trans ?_
  have align : (Hp+2*Real.sqrt (Hp*Pp))/scale =
      Hp/scale+2*Real.sqrt ((Hp/scale)*(Pp/scale)) := by
    rw [add_div,mul_div_assoc,div_mul_div_comm,Real.sqrt_div (mul_nonneg sumH0 sumP0),
      ← pow_two,Real.sqrt_sq scale_pos.le]
  rw [align]
  exact add_le_add scaledH (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul scaledH scaledP (div_nonneg sumP0 scale_pos.le) B0)) (by norm_num))

/-- The exact fine root and ordered path read by one coarse
history address, including its temporal frame. -/
def refinedWilsonReadRoute (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (nf : Side) (v : PinnedLink N a n) : Site nf × Walk :=
  (exchangeTorusSite nf (t+(sigma.mat^m).mulVec (heldIntegerRow b v.2.1)),
    refineReturnWalk (substitutionReturnPath sigma m) (chartedHistoryRoute a v.1.val v.2.2.val))

/-- Both endpoints of every edge of the integer chart. -/
def coverChartVertices (C : Finset (Edge Cover)) : Finset Cover :=
  C.image Prod.fst ∪ C.image (fun e => e.1+(step e.2 : Cover))

private theorem cover_project_step (nf : Side) (t x : Cover) (s : Step) :
    exchangeTorusSite nf (t+(x+s.vec)) = exchangeTorusSite nf (t+x)+s.vec := by
  funext i
  rcases s with ⟨j,b|b⟩ <;> by_cases h : i = j <;>
    simp [exchangeTorusSite,Step.vec,step_apply,h,add_assoc]

/-- If projection is injective on the chart vertices, any signed
physical walk on the projected edges lifts to the same ordered walk on
the integer chart. Its endpoint stays in the chart. -/
theorem physical_walk_lifts_to_cover_chart (nf : Side) (t : Cover) (C : Finset (Edge Cover))
    (injective : Set.InjOn (fun x => exchangeTorusSite nf (t+x)) ↑(coverChartVertices C))
    (x : Cover) (hx : x ∈ coverChartVertices C) (p : Walk)
    (covered : ∀ e ∈ returnReadLinks (exchangeTorusSite nf (t+x)) p,
      ∃ l ∈ C, e = (exchangeTorusSite nf (t+l.1),l.2)) :
    (∀ e ∈ coverReturnReadLinks x p, e ∈ C) ∧ stop x p ∈ coverChartVertices C := by
  induction p generalizing x with
  | nil => exact ⟨by simp [coverReturnReadLinks],hx⟩
  | cons s p ih =>
    let project (v : Cover) := exchangeTorusSite nf (t+v)
    obtain ⟨l,hl,eq⟩ := covered (s.used (project x)) (List.mem_cons_self ..)
    have source : l.1 ∈ coverChartVertices C :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩)
    have target : l.1+(step l.2 : Cover) ∈ coverChartVertices C :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩)
    have physical : s.used x = l ∧ x+s.vec ∈ coverChartVertices C := by
      rcases s with ⟨i,b|b⟩
      · change (project x,i) = (project l.1,l.2) at eq
        have tail : i = l.2 := congrArg Prod.snd eq
        have head := injective hx source (congrArg Prod.fst eq)
        change (x,i) = l ∧ x+step i ∈ coverChartVertices C
        rw [head,tail]
        exact ⟨Prod.eta _,target⟩
      · change (project x-step i,i) = (project l.1,l.2) at eq
        have tail : i = l.2 := congrArg Prod.snd eq
        have beginning : project x-step i = project l.1 := congrArg Prod.fst eq
        have endEq : project x = project (l.1+step l.2) := by
          rw [show project (l.1+step l.2) = project l.1+step l.2 from cover_project_step nf t l.1 (posDir l.2),
            ← tail,← beginning,sub_add_cancel]
        have head := injective hx target endEq
        change (x-step i,i) = l ∧ x+ -step i ∈ coverChartVertices C
        simp only [tail,head,← sub_eq_add_neg,add_sub_cancel_right]
        exact ⟨trivial,source⟩
    have tail := ih (x+s.vec) physical.2 (fun e he => covered e (List.mem_cons_of_mem _ (by
      rw [← cover_project_step nf t x s]
      exact he)))
    refine ⟨fun e he => ?_,tail.2⟩
    rcases List.mem_cons.mp he with rfl|rest
    · rw [physical.1]
      exact hl
    · exact tail.1 e rest

private theorem cover_project_stop (nf : Side) (t x : Cover) (p : Walk) :
    exchangeTorusSite nf (t+stop x p) = stop (exchangeTorusSite nf (t+x)) p := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => rw [stop,stop,ih,cover_project_step]

/-- Closing on the recorded physical chart also closes on the integer
cover when its vertices project injectively. -/
theorem physical_closed_walk_lifts_to_cover_chart (nf : Side) (t : Cover) (C : Finset (Edge Cover))
    (injective : Set.InjOn (fun x => exchangeTorusSite nf (t+x)) ↑(coverChartVertices C))
    (x : Cover) (hx : x ∈ coverChartVertices C) (p : Walk)
    (covered : ∀ e ∈ returnReadLinks (exchangeTorusSite nf (t+x)) p,
      ∃ l ∈ C, e = (exchangeTorusSite nf (t+l.1),l.2))
    (closed : stop (exchangeTorusSite nf (t+x)) p = exchangeTorusSite nf (t+x)) :
    (∀ e ∈ coverReturnReadLinks x p, e ∈ C) ∧ stop x p = x := by
  have lift := physical_walk_lifts_to_cover_chart nf t C injective x hx p covered
  exact ⟨lift.1,injective lift.2 hx ((cover_project_stop nf t x p).trans closed)⟩

private theorem cover_read_links_project (nf : Side) (t b : Cover) (p : Walk) :
    returnReadLinks (exchangeTorusSite nf (t+b)) p =
      (coverReturnReadLinks b p).map fun e => (exchangeTorusSite nf (t+e.1),e.2) := by
  induction p generalizing b with
  | nil => rfl
  | cons d p ih =>
    have advance : exchangeTorusSite nf (t+(b+d.vec)) =
        exchangeTorusSite nf (t+b)+d.vec := by
      funext i
      rcases d with ⟨j,s|s⟩ <;> by_cases h : i = j <;>
        simp [exchangeTorusSite,Step.vec,step_apply,h,add_assoc]
    have address : d.used (exchangeTorusSite nf (t+b)) =
        (exchangeTorusSite nf (t+(d.used b).1),(d.used b).2) := by
      rcases d with ⟨j,s|s⟩
      · rfl
      · exact Prod.ext (by
          simpa [Step.used,Step.vec,sub_eq_add_neg] using advance.symm) rfl
    simp only [returnReadLinks,coverReturnReadLinks,List.map_cons,address,← advance,ih]

/-- The singleton layer also separates the projected physical chart.
A route between opposite sides must read the projected edge, even if
it uses intersections or backwards steps. -/
theorem physical_chart_singleton_layer_separates (nf : Side) (t c : Cover)
    (C : Finset (Edge Cover)) (e : Edge Cover)
    (unique : ∀ d ∈ C, coverStripLayer c d.1 = coverStripLayer c e.1 → d = e)
    (injective : Set.InjOn (fun x => exchangeTorusSite nf (t+x)) ↑(coverChartVertices C))
    (x y : Cover) (hx : x ∈ coverChartVertices C) (hy : y ∈ coverChartVertices C) (p : Walk)
    (endp : stop (exchangeTorusSite nf (t+x)) p = exchangeTorusSite nf (t+y))
    (covered : ∀ d ∈ returnReadLinks (exchangeTorusSite nf (t+x)) p,
      ∃ l ∈ C, d = (exchangeTorusSite nf (t+l.1),l.2))
    (left : coverStripLayer c x ≤ coverStripLayer c e.1)
    (right : coverStripLayer c e.1 < coverStripLayer c y) :
    (exchangeTorusSite nf (t+e.1),e.2) ∈ returnReadLinks (exchangeTorusSite nf (t+x)) p := by
  have lift := physical_walk_lifts_to_cover_chart nf t C injective x hx p covered
  have actual := injective lift.2 hy ((cover_project_stop nf t x p).trans endp)
  have reads := cover_chart_singleton_layer_separates c C e unique x p lift.1 left
    (by rw [actual]; exact right)
  rw [cover_read_links_project]
  exact List.mem_map_of_mem reads


/-- Lift a singleton crossing back to an ordered occurrence in the
physical history. On a rising leg followed by a return down to the
far side, the ordered prefix and suffix cannot reread the pivot. -/
theorem physical_chart_rise_return_pivot (nf : Side) (t c : Cover)
    (C : Finset (Edge Cover)) (e : Edge Cover) (he : e ∈ C)
    (unique : ∀ d ∈ C, coverStripLayer c d.1 = coverStripLayer c e.1 → d = e)
    (injective : Set.InjOn (fun x => exchangeTorusSite nf (t+x)) ↑(coverChartVertices C))
    (x y : Cover) (u v : List Axis)
    (peak : stop x (positiveWalk u) = stop y (positiveWalk v))
    (covered : ∀ d ∈ coverReturnReadLinks x (positiveWalk u++reverse (positiveWalk v)), d ∈ C)
    (left : coverStripLayer c x ≤ coverStripLayer c e.1)
    (right : coverStripLayer c e.1 < coverStripLayer c y) :
    ∃ r : OrderedReturnOccurrence nf,
      r.base = exchangeTorusSite nf (t+x) ∧
      r.word = positiveWalk u++reverse (positiveWalk v) ∧
      r.pivot = (exchangeTorusSite nf (t+e.1),e.2) ∧ r.step.neg = false ∧
      r.pivot ∉ returnReadLinks r.base r.lead ∧
      r.pivot ∉ returnReadLinks (stop r.base r.lead+r.step.vec) r.trail := by
  obtain ⟨lead,trail,word,root,first,last⟩ :=
    cover_chart_rise_return_pivot c C e unique x y u v peak covered left right
  let r : OrderedReturnOccurrence nf := ⟨exchangeTorusSite nf (t+x),lead,posDir e.2,trail⟩
  have rootProjected : stop r.base r.lead = exchangeTorusSite nf (t+e.1) := by
    change stop (exchangeTorusSite nf (t+x)) lead = _
    rw [← cover_project_stop,root]
  have pivotAddress : r.pivot = (exchangeTorusSite nf (t+e.1),e.2) := by
    unfold OrderedReturnOccurrence.pivot
    rw [rootProjected]
    rfl
  have ending : stop r.base r.lead+r.step.vec = exchangeTorusSite nf (t+(e.1+step e.2)) := by
    rw [rootProjected]
    exact (cover_project_step nf t e.1 (posDir e.2)).symm
  have onSplit (d : Edge Cover) (hd : d ∈ coverReturnReadLinks x lead ∨
      d ∈ coverReturnReadLinks (e.1+step e.2) trail) : d ∈ C := by
    apply covered
    rw [word,cover_return_read_links_append,root]
    rcases hd with h|h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have absent (b : Cover) (p : Walk) (free : e ∉ coverReturnReadLinks b p)
      (hp : ∀ d ∈ coverReturnReadLinks b p, d ∈ C) :
      (exchangeTorusSite nf (t+e.1),e.2) ∉ returnReadLinks (exchangeTorusSite nf (t+b)) p := by
    rw [cover_read_links_project]
    intro h
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp h
    have source (f : Edge Cover) (hf : f ∈ C) : f.1 ∈ coverChartVertices C :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f,hf,rfl⟩)
    have axis : d.2 = e.2 := congrArg (fun l : Edge (Site nf) => l.2) eq
    have baseEq : exchangeTorusSite nf (t+d.1) = exchangeTorusSite nf (t+e.1) :=
      congrArg (fun l : Edge (Site nf) => l.1) eq
    have same : d = e := Prod.ext
      (injective (source d (hp d hd)) (source e he) baseEq) axis
    exact free (same ▸ hd)
  refine ⟨r,rfl,word.symm,pivotAddress,rfl,?_,?_⟩
  · rw [pivotAddress]
    exact absent x lead first (fun d hd => onSplit d (Or.inl hd))
  · rw [pivotAddress,ending]
    exact absent _ trail last (fun d hd => onSplit d (Or.inr hd))

/-- The integer chart of the actual coarse history reads, including
the complete time legs at both ends of each recorded spatial read. -/
def wilsonRefinedChartEdges (b : Row a n) (S : Finset (PinnedLink N a n)) : Finset (Edge Cover) :=
  S.biUnion fun v => (coverReturnReadLinks (heldIntegerRow b v.2.1)
    (chartedHistoryRoute a v.1.val v.2.2.val)).toFinset

/-- Every physical link read after refinement is the projection of an
actual refined chart address. The witness keeps the temporal axis and
the occurrence's original signed route. -/
theorem refined_wilson_chart_read_has_cover_address
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) (nf : Side) (S : Finset (PinnedLink N a n))
    (v : PinnedLink N a n) (hv : v ∈ S) (e : Edge (Site nf)) :
    let route := refinedWilsonReadRoute sigma m t b nf v
    e ∈ returnReadLinks route.1 route.2 →
      ∃ l ∈ pisotRefinedCoverEdges sigma m (wilsonRefinedChartEdges b S),
        e = (exchangeTorusSite nf (t+l.1),l.2) := by
  intro route he
  let x := heldIntegerRow b v.2.1
  let p := chartedHistoryRoute a v.1.val v.2.2.val
  change e ∈ returnReadLinks (exchangeTorusSite nf (t+(sigma.mat^m).mulVec x))
    (refineReturnWalk (substitutionReturnPath sigma m) p) at he
  rw [cover_read_links_project] at he
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp he
  refine ⟨l,?_,eq.symm⟩
  refine cover_refined_reads_in_chart sigma m (wilsonRefinedChartEdges b S) x p (fun d hd => ?_) l hl
  exact Finset.mem_biUnion.mpr ⟨v,hv,List.mem_toFinset.mpr hd⟩


private theorem cover_read_time_rise (x : Cover) (a : Axis) (s i : ℕ) (hi : i < s) :
    (x+(i:ℤ) • (step a : Cover),a) ∈
      coverReturnReadLinks x (List.replicate s (posDir a)) := by
  induction s generalizing x i with
  | zero => omega
  | succ s ih =>
    cases i with
    | zero => simp [coverReturnReadLinks,List.replicate_succ,Step.used,posDir]
    | succ i =>
      have read := ih (x+step a) i (by omega)
      have eq : x+((i+1 : ℕ):ℤ) • (step a : Cover) = (x+step a)+(i:ℤ) • step a := by
        rw [Nat.cast_succ,add_zsmul,one_zsmul]
        abel
      rw [eq,List.replicate_succ,coverReturnReadLinks]
      exact List.mem_cons_of_mem _ read

/-- A late recorded read contains a literal temporal rail in the
integer chart, including a family of buffered coarse time cuts. -/
theorem wilson_refined_chart_has_time_rail (b : Row a n) (S : Finset (PinnedLink N a n))
    (v : PinnedLink N a n) (hv : v ∈ S) (M : ℕ) (long : 3*M ≤ v.1.val) :
    ∃ x : Cover, ∀ i : Fin M, spacedCoverTimeEdge a x i ∈ wilsonRefinedChartEdges b S := by
  let x := heldIntegerRow b v.2.1
  refine ⟨x,fun i => ?_⟩
  have h := cover_read_time_rise x a v.1.val (3*i.val) (by have := i.isLt; omega)
  have addr : spacedCoverTimeEdge a x i =
      (x+((3*i.val : ℕ):ℤ) • (step a : Cover),a) := by
    simp [spacedCoverTimeEdge,Nat.cast_mul]
  apply Finset.mem_biUnion.mpr
  refine ⟨v,hv,List.mem_toFinset.mpr ?_⟩
  change spacedCoverTimeEdge a x i ∈ coverReturnReadLinks x (chartedHistoryRoute a v.1.val v.2.2.val)
  rw [addr,chartedHistoryRoute,cover_return_read_links_append,cover_return_read_links_append]
  exact List.mem_append_left _ (List.mem_append_left _ h)

set_option maxHeartbeats 1200000 in
/-- One time translation records the entire refined chart and its
receipts. A fine circuit anywhere in that chart is paid on the original
stationary law, with the same sub-Perron budget at that depth. -/
theorem pisot_refined_wilson_chart_thermal
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (b : Row a n) (S : Finset (PinnedLink N a n)) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let C := pisotRefinedCoverEdges sigma m (wilsonRefinedChartEdges b S)
      let vertices := coverChartVertices C
      ∃ (R : Edge Cover → List (Cover × Axis × Axis)) (t : Cover) (M : ℕ),
        ∀ (nf : Side) (Nf : ℕ), M < nf.val → M ≤ Nf →
          Set.InjOn (fun x => exchangeTorusSite nf (t+x)) ↑vertices ∧
          (∀ x ∈ vertices, ∀ y ∈ vertices,
            ((exchangeTorusSite nf (t+y) a).val : ℤ)-((exchangeTorusSite nf (t+x) a).val : ℤ) = y a-x a) ∧
          (∀ l ∈ C, 0 < (exchangeTorusSite nf (t+l.1) a).val ∧
            (exchangeTorusSite nf (t+l.1) a).val < Nf) ∧
          (∀ v ∈ S, let route := refinedWilsonReadRoute sigma m t b nf v
            ∀ e ∈ returnReadLinks route.1 route.2, 0 < (e.1 a).val ∧ (e.1 a).val < Nf) ∧
          ∀ (x : Cover) (p : Walk), x ∈ vertices →
            stop (exchangeTorusSite nf (t+x)) p = exchangeTorusSite nf (t+x) →
            (∀ e ∈ returnReadLinks (exchangeTorusSite nf (t+x)) p,
              ∃ l ∈ C, e = (exchangeTorusSite nf (t+l.1),l.2)) →
            ((coverReturnReadLinks x p).filter fun e => !(R e).isEmpty).Nodup →
            ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory Nf a nf → ℝ), BM W → (∀ z, W z ≤ 1) →
              let root := exchangeTorusSite nf (t+x)
              let F (z : Leaf SUtwo a nf × (Fin Nf → Leaf SUtwo a nf)) :=
                stationaryHistoryTorusField z.1 z.2
              β*(∫ z,W z*(SUtwo.price (travel (F (pairedHistoryFirst z)) root p) +
                SUtwo.price (travel (F (pairedHistorySecond z)) root p)) ∂wilsonStationaryPairPathLaw β Nf) ≤
                8*(ε*lambda^m)^2*wilsonVacuumLocalThermalConstant a := by
  classical
  intro ε ε0
  obtain ⟨K,levels⟩ := pisot_refined_chart_covered_walk_receipts sigma pisot irreducible lengths
    (wilsonRefinedChartEdges b S) ε ε0
  refine ⟨K,fun m hm => ?_⟩
  intro C vertices
  obtain ⟨R,cap,pay⟩ := levels m hm
  let places := vertices ∪ C.biUnion (fun e => ((R e).map Prod.fst).toFinset)
  let size := places.sup (fun x => (Finset.univ : Finset Axis).sup (fun d => (x d).natAbs))
  let t : Cover := fun _ => (size : ℤ)+1
  refine ⟨R,t,2*size+2,fun nf Nf hn hN => ?_⟩
  have bound (x : Cover) (hx : x ∈ places) (d : Axis) : (x d).natAbs ≤ size := by
    exact (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ d)).trans
      (Finset.le_sup (f := fun x => (Finset.univ : Finset Axis).sup (fun i => (x i).natAbs)) hx)
  have coordinate (x : Cover) (hx : x ∈ places) (d : Axis) :
      (exchangeTorusSite nf (t+x) d).val = ((size:ℤ)+1+x d).toNat := by
    let key : ℤ := (size:ℤ)+1+x d
    have h := bound x hx d
    have lo : 0 < key := by dsimp [key]; omega
    have hi : key.toNat ≤ 2*size+1 := by dsimp [key]; omega
    have same : exchangeTorusSite nf (t+x) d = (key.toNat : Per nf) := by
      change (key : Per nf) = _
      rw [← Int.cast_natCast,Int.toNat_of_nonneg lo.le]
    rw [same,ZMod.val_natCast_of_lt (by omega)]
  have stamp (x : Cover) (hx : x ∈ places) :
      0 < (exchangeTorusSite nf (t+x) a).val ∧ (exchangeTorusSite nf (t+x) a).val < Nf ∧
        (exchangeTorusSite nf (t+x) a).val+1 < nf.val := by
    have h := bound x hx a
    rw [coordinate x hx a]
    omega
  have injective : Set.InjOn (fun x => exchangeTorusSite nf (t+x)) ↑vertices := by
    intro x hx y hy same
    funext d
    have xm : x ∈ places := Finset.mem_union_left _ hx
    have ym : y ∈ places := Finset.mem_union_left _ hy
    have h := congrArg (fun v : Site nf => (v d).val) same
    rw [coordinate x xm d,coordinate y ym d] at h
    have hx := bound x xm d
    have hy := bound y ym d
    omega
  have recordedEdge (l : Edge Cover) (hl : l ∈ C) :
      0 < (exchangeTorusSite nf (t+l.1) a).val ∧ (exchangeTorusSite nf (t+l.1) a).val < Nf := by
    have place : l.1 ∈ places := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩))
    have h := stamp l.1 place
    exact ⟨h.1,h.2.1⟩
  have timeDiff (x : Cover) (hx : x ∈ vertices) (y : Cover) (hy : y ∈ vertices) :
      ((exchangeTorusSite nf (t+y) a).val : ℤ)-((exchangeTorusSite nf (t+x) a).val : ℤ) = y a-x a := by
    have xm : x ∈ places := Finset.mem_union_left _ hx
    have ym : y ∈ places := Finset.mem_union_left _ hy
    have bx := bound x xm a
    have by' := bound y ym a
    have nx : (0:ℤ) ≤ (size:ℤ)+1+x a := by omega
    have ny : (0:ℤ) ≤ (size:ℤ)+1+y a := by omega
    rw [coordinate x xm a,coordinate y ym a,Int.toNat_of_nonneg nx,Int.toNat_of_nonneg ny]
    ring
  refine ⟨injective,timeDiff,recordedEdge,?_,?_⟩
  · intro v hv route e he
    obtain ⟨l,hl,eq⟩ := refined_wilson_chart_read_has_cover_address sigma m t b nf S v hv e he
    rw [eq]
    exact recordedEdge l hl
  · intro x p hx physicalClosed physicalCovered distinct β hβ W wb W1 root F
    have ⟨covered,closed⟩ := physical_closed_walk_lifts_to_cover_chart nf t C injective
      x hx p physicalCovered physicalClosed
    let E := coverReturnReadLinks x p
    let cells := E.flatMap R
    let mapCell (r : Cover × Axis × Axis) := (exchangeTorusSite nf (t+r.1),r.2.1,r.2.2)
    have recorded (r : Site nf × Axis × Axis) (hr : r ∈ cells.map mapCell) :
        (r.1 a).val < Nf ∧ (r.1 a).val+1 < nf.val := by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
      obtain ⟨e,he,hde⟩ := List.mem_flatMap.mp hd
      have place : d.1 ∈ places := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e,covered e he,List.mem_toFinset.mpr (List.mem_map_of_mem hde)⟩)
      exact (stamp d.1 place).2
    have charged (U : Config SUtwo nf) : SUtwo.price (travel U root p) ≤
        ((cells.map mapCell).length : ℝ)*
          ((cells.map mapCell).map fun r => SUtwo.price (travel U r.1 (square r.2.1 r.2.2))).sum := by
      apply wilson_return_price_le_square_receipts
      let V : CoverConfig SUtwo := fun e => U (exchangeTorusSite nf e.1,e.2)
      have h := pay x p closed covered (fun e => V (t+e.1,e.2))
      simp only [cover_travel_shift] at h
      simpa only [root,E,cells,mapCell,V,List.map_map,Function.comp_def,exchange_torus_travel] using h
    have thermal := wilson_stationary_return_thermal_of_receipts (a := a) (N := Nf)
      (by omega : 2 ≤ nf.val) hβ root p W wb W1 (cells.map mapCell) recorded charged
    have bound : ((cells.map mapCell).length : ℝ) ≤ ε*lambda^m := by
      simpa only [List.length_map,cells] using cap E distinct
    have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
      unfold wilsonVacuumLocalThermalConstant
      exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by norm_num)))
    exact thermal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) bound 2) (by norm_num)) C0)

theorem refined_wilson_history_link_read (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (z : PairedHistory Nf a nf)
    (v : PinnedLink N a n) :
    let π := refinedWilsonHistory (N := N) sigma m t b z
    let route := refinedWilsonReadRoute sigma m t b nf v
    pinnedHistoryLink π.1 π.2 v = travel (HeldShellForest.nativeHistoryLinks z.1 z.2) route.1 route.2 := by
  intro π route
  obtain ⟨s,e⟩ := v
  have read : pinnedHistoryLink π.1 π.2 (s,e) =
      chartedHistoryRead a (refinedWilsonCoverLinks sigma m t z) (heldIntegerRow b e.1) s.val e.2.val := by
    induction s using Fin.cases <;> rfl
  rw [read,chartedHistoryRead,refined_wilson_cover_travel]
  rfl

private theorem projected_cover_stop (nf : Side) (x : Cover) (w : Walk) :
    stop (exchangeTorusSite nf x) w = exchangeTorusSite nf (stop x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    have add : exchangeTorusSite nf (x+d.vec) = exchangeTorusSite nf x+d.vec := by
      funext i
      rcases d with ⟨c,h|h⟩ <;> by_cases e : i=c <;>
        simp [exchangeTorusSite,Step.vec,step_apply,e]
    change stop (exchangeTorusSite nf x+d.vec) w = exchangeTorusSite nf (stop (x+d.vec) w)
    rw [← add,ih]

/-- The two temporal legs of a recut spatial link terminate on the
two row prefixes of the same recorded slice. The nonwrapping
chart witness fixes the spatial endpoint on the integer cover. -/
theorem refined_wilson_read_temporal_endpoints (sigma : PisotSpec.Subst 4)
    (m : ℕ) (t : Cover) (b : Row a n) (nf : Side) (v : PinnedLink N a n)
    (hn : 2 ≤ n.val) (nowrap : (v.2.1 v.2.2-b v.2.2).val+1 < n.val) :
    let x := (refinedWilsonReadRoute sigma m t b nf v).1
    let y := (refinedWilsonReadRoute sigma m t b nf
      (v.1,(forward a v.2.1 v.2.2,v.2.2))).1
    let rise := refineReturnWalk (substitutionReturnPath sigma m) (List.replicate v.1.val (posDir a))
    let core := substitutionReturnPath sigma m v.2.2.val
    stop (stop x rise) core = stop y rise ∧
      stop (stop (stop x rise) core) (reverse rise) = y := by
  intro x y rise core
  let E (q : Cover) := exchangeTorusSite nf (t+(sigma.mat^m).mulVec q)
  let q := heldIntegerRow b v.2.1
  let r := heldIntegerRow b (forward a v.2.1 v.2.2)
  let time : Walk := List.replicate v.1.val (posDir a)
  have here : stop (stop q time) [posDir v.2.2.val] = stop r time := by
    change stop q time + step v.2.2.val = stop (heldIntegerRow b (forward a v.2.1 v.2.2)) time
    rw [heldIntegerRow_forward b v.2.1 v.2.2 hn nowrap,HeldShellForest.cover_stop_shift_right]
  have endpoint (p : Cover) (d : Axis) : stop (E p) (substitutionReturnPath sigma m d) = E (p+step d) := by
    unfold E
    rw [projected_cover_stop,add_comm t ((sigma.mat^m).mulVec p),
      HeldShellForest.cover_stop_shift_right,substitution_cover_endpoint,add_comm _ t]
  have rise_at (p : Cover) :
      stop (E p) rise = E (stop p time) :=
    refine_return_stop E (substitutionReturnPath sigma m) endpoint p time
  have arrive : stop (stop x rise) core = stop y rise := by
    change stop (stop (E q) rise) (substitutionReturnPath sigma m v.2.2.val) = stop (E r) rise
    rw [rise_at,rise_at,endpoint]
    exact congrArg E here
  exact ⟨arrive,by rw [arrive,reverse_stop]⟩

/-- Every link used by the recut chart, including exterior
reads and temporal transports, is in the fine history window. -/
def refinedWilsonHistoryRecorded (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (origin : Row a n) (N : ℕ) (nf : Side) (Nf : ℕ) : Prop :=
  ∀ (s : Fin (N+1)) (e : Tile a n),
    let root := exchangeTorusSite nf (t+(sigma.mat^m).mulVec (heldIntegerRow origin e.1))
    let path := refineReturnWalk (substitutionReturnPath sigma m) (chartedHistoryRoute a s.val e.2.val)
    ∀ l ∈ returnReadLinks root path, (l.1 a).val < Nf

private theorem return_read_links_prefix (b : Site n) (p q : Walk) :
    ∀ e ∈ returnReadLinks b p, e ∈ returnReadLinks b (p++q) := by
  induction p generalizing b with
  | nil => simp [returnReadLinks]
  | cons d p ih =>
    intro e he
    simp only [List.cons_append,returnReadLinks,List.mem_cons] at he ⊢
    exact he.imp id (ih _ e)

set_option maxHeartbeats 1350000 in
/-- Pisot receipt decay for the native held-crossing bill read on the
charted history. Expectation uses the pushforward of the original
stationary fine Wilson law. -/
theorem wilson_box_pisot_recut_crossing_thermal (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (hn : 2 ≤ n.val) (hN : 0 < N)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (noParent : 0 ∉ times) (buffer : Fin.last N ∉ times)
    (proper : ∀ d, ∃ x : Per n, x ∉ box d) :
    let R := pinnedBoxRegion times box
    let hold := wilsonBoxHeldOccurrence times box noParent buffer
    ∃ (F : HeldShellForest R) (origin : Row a n) (k : ℕ) (B : ℝ), 0 < k ∧ 0 ≤ B ∧
      ∀ m : ℕ, ∃ (t : Cover) (M : ℕ), ∀ (nf : Side) (Nf : ℕ), M < nf.val → M ≤ Nf →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory N a n → ℝ), BM W →
          (∀ z, 0 ≤ W z) → (∀ z, W z ≤ 1) →
          let π := refinedWilsonHistory (N := N) (nf := nf) (Nf := Nf) sigma m t origin
          let μ := (wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf).map π
          let active := (Finset.univ : Finset (pinnedCutInteractions R)).filter
            (fun i => (hold i).1 ∉ F.parentOccurrences)
          let rate := B*((1/2)^(m/k))^2
          refinedWilsonHistoryRecorded sigma m t origin N nf Nf ∧
          (β*(∫ z,W z*(∑ i ∈ active, heldBasedChordSq F (hold i) z) ∂μ)/lambda^(2*m) ≤ rate) ∧
            (∫ z,W z*|selectedShellLogAction β R F.frame z| ∂μ)/lambda^(2*m) ≤
              rate+2*Real.sqrt (rate*(4*β*(active.card:ℝ)*(∫ z,W z ∂μ)/lambda^(2*m))) := by
  classical
  intro R hold
  obtain ⟨F,parent,root⟩ := held_shell_forest_exists R hN
  obtain ⟨origin,chart⟩ := pinned_box_held_collar_has_integer_chart times box proper
  let members := heldCutCycleMembers F
  let b (v : members) : Cover := heldIntegerRow origin (F.rootVertex v.1.1.2.1)
  let path (v : members) := F.nativeCycle v.1
  let weight (v : members) : ℝ := heldCutMemberWeight R v.1
  have collar (v : members) : (v.1.1.1.succ,v.1.1.2) ∈ pinnedHeldCollar R :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).2
  have rootAt (v : members) :
      F.rootVertex v.1.1.2.1 = F.rootVertex (forward a v.1.1.2.1 v.1.1.2.2) :=
    root v.1.1 (collar v)
  have parents (x : Row a n) (h : F.depth x ≠ 0) :
      ((F.link x).2.1 (F.link x).2.2-origin (F.link x).2.2).val+1 < n.val :=
    chart (F.link x) (parent x h)
  have closed (v : members) : stop (b v) (path v) = b v := by
    change stop (b v) (F.nativeCycle v.1) = b v
    rw [F.native_cycle_cover_stop]
    funext d
    rw [cover_signed_stop,F.spatial_cycle_zero_displacement_of_chart origin hn parents
      v.1.1 (rootAt v) (chart _ (collar v)) d,add_zero]
  obtain ⟨k,k0,estimate⟩ := pisot_stationary_weighted_return_family_thermal sigma pisot irreducible lengths a
  -- Include each full history read with zero weight, so the same
  -- time translation records the exterior and the held returns.
  let records := Fin (N+1) × Tile a n
  let route (r : records) := chartedHistoryRoute a r.1.val r.2.2.val
  let bases : members ⊕ records → Cover :=
    Sum.elim b (fun r => heldIntegerRow origin r.2.1)
  let paths : members ⊕ records → Walk :=
    Sum.elim path (fun r => route r ++ reverse (route r))
  let weights : members ⊕ records → ℝ := Sum.elim weight (fun _ => 0)
  have closed' (v : members ⊕ records) : stop (bases v) (paths v) = bases v := by
    rcases v with v|r
    · exact closed v
    · simp only [bases,paths,Sum.elim_inr,stop_append,reverse_stop]
  have weights0 (v : members ⊕ records) : 0 ≤ weights v := by
    rcases v with v|r
    · exact Nat.cast_nonneg _
    · exact le_rfl
  obtain ⟨B,B0,bound⟩ := estimate bases paths closed' weights weights0
  refine ⟨F,origin,k,B,k0,B0,fun m => ?_⟩
  obtain ⟨t,M,h⟩ := bound m
  refine ⟨t,M,fun nf Nf hnf hNf β hβ W wb W0 W1 => ?_⟩
  intro π μ active rate
  let ν := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
  have πm : Measurable π := (continuous_refined_wilson_history sigma m t origin).measurable
  have Wb : BM (W ∘ π) := Replica.bm_comp wb πm
  have fit := h nf Nf hnf hNf hβ (W ∘ π) Wb (fun z => W0 (π z)) (fun z => W1 (π z))
  have placed : refinedWilsonHistoryRecorded sigma m t origin N nf Nf := by
    intro s e root' path' l hl
    let r : records := (s,e)
    have h := fit.2 (Sum.inr r)
    apply h l
    change l ∈ returnReadLinks root' (refineReturnWalk (substitutionReturnPath sigma m)
      (route r ++ reverse (route r)))
    rw [refine_return_append]
    exact return_read_links_prefix root' path' _ l hl
  have dropAux (z : PairedHistory Nf a nf) :
      refinedReturnFamilyBill sigma bases paths weights m t z =
        refinedReturnFamilyBill sigma b path weight m t z := by
    unfold refinedReturnFamilyBill
    rw [Fintype.sum_sum_type]
    simp only [bases,paths,weights,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero]
  have eq (z : PairedHistory Nf a nf) :
      (∑ i ∈ active, heldBasedChordSq F (hold i) (π z)) =
        refinedReturnFamilyBill sigma b path weight m t z := by
    have counted := wilson_box_held_cycle_occurrence_sum hn times box noParent buffer
      F (fun v => heldBasedChordSq F v (π z))
    change _ = ∑ v ∈ heldCutCycleMembers F,heldCutMemberWeight R v*heldBasedChordSq F v (π z) at counted
    rw [counted,← Finset.sum_coe_sort]
    unfold refinedReturnFamilyBill
    apply Finset.sum_congr rfl
    intro v _
    rw [held_based_chord_sq_refined_history sigma m t F origin hn parents v.1
      (chart _ (collar v)) (rootAt v)]
  have bill : Measurable (fun z : PairedHistory N a n => ∑ i ∈ active, heldBasedChordSq F (hold i) z) :=
    Finset.measurable_sum _ (fun i _ => (held_based_chord_sq_bm F (hold i)).1)
  have base := integral_map (μ := ν) πm.aemeasurable (wb.1.mul bill).aestronglyMeasurable
  change (∫ z,W z*(∑ i ∈ active, heldBasedChordSq F (hold i) z) ∂μ) =
    ∫ z,(W ∘ π) z*(∑ i ∈ active, heldBasedChordSq F (hold i) (π z)) ∂ν at base
  have paid : β*(∫ z,W z*(∑ i ∈ active, heldBasedChordSq F (hold i) z) ∂μ)/lambda^(2*m) ≤ rate := by
    rw [base]
    simpa only [eq,dropAux] using fit.1
  refine ⟨placed,paid,?_⟩
  let _ : IsProbabilityMeasure ν := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) Nf
  let _ : IsProbabilityMeasure μ := ⟨by
    change (ν.map π) Set.univ = 1
    rw [Measure.map_apply πm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  exact wilson_box_crossing_action_normalized (zero_le_one.trans hβ) μ times box noParent buffer _
    (pow_pos (zero_lt_one.trans pisot.2.1) _) rate (mul_nonneg B0 (sq_nonneg _)) F W wb W0 paid

set_option maxHeartbeats 1700000 in
/-- The genuine box exchange pays a positive fraction on any retained
part of the stationary path law. The bound uses the held return receipts
and cut incidences and has no explicit dependence on the inverse temperature. -/
theorem wilson_box_retained_common_fraction (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (times : Finset (Fin (N+1))) (box : Flat a → Finset (Per n))
    (noParent : 0 ∉ times) (buffer : Fin.last N ∉ times) (anchor : Fin N)
    (proper : ∀ d, ∃ x : Per n, x ∉ box d) :
    let R := pinnedBoxRegion times box
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    ∃ F : HeldShellForest R,
      let load := heldReturnReceiptLoad ({()} : Finset Unit) (fun _ => R) (fun _ => F)
        (fun _ => anchor.castSucc) (fun _ => heldCutMembers R) (fun _ => heldCutMemberWeight R)
      let C := 8*wilsonVacuumLocalThermalConstant a *
        (2*(∑ r, load r)+(pinnedCutInteractions R).card)
      let A := selectedShellLogAction β R F.frame
      ∀ W : PairedHistory N a n → ℝ, BM W → (∀ w, 0 ≤ W w) → (∀ w, W w ≤ 1) →
        let t := ∫ w,W w ∂μ
        0 < t →
        (t*Real.exp (-(C/t)) ≤ ∫ w,W w * min 1 (Real.exp (-A w)) ∂μ) ∧
        (t*Real.exp (-(C/t)) ≤ ∫ w,W w * (1-|contourOdds (A w)|) ∂μ) := by
  classical
  intro R μ
  have b0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability b0 N
  obtain ⟨F,parent,root⟩ := held_shell_forest_exists R (Nat.zero_lt_of_lt anchor.isLt)
  obtain ⟨b,chart⟩ := pinned_box_held_collar_has_integer_chart times box proper
  refine ⟨F,?_⟩
  intro load C A W wb W0 W1 t t0
  let members := heldCutMembers R
  let weight := heldCutMemberWeight R
  have rootOn (v : {v // wilsonShellInterior R v}) (hm : v ∈ members) :
      F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2) :=
    root v.1 (Finset.mem_filter.mp hm).2
  have winding (v : {v // wilsonShellInterior R v}) (hm : v ∈ members) :
      ∀ d, signedAxisDisplacement (F.spatialCycle v.1) d = 0 := by
    exact F.spatial_cycle_zero_displacement_of_chart b hn
      (fun u hu => chart (F.link u) (parent u hu)) v.1 (rootOn v hm)
      (chart v.1 (Finset.mem_filter.mp hm).2)
  let E := fun w : PairedHistory N a n => β * ∑ r, load r * heldReturnReceiptPrice w.1 w.2 r
  let P := fun w : PairedHistory N a n => β * ∑ k ∈ pinnedCutInteractions R,pinnedPairPlaquettePrice w.1 w.2 k
  obtain ⟨eB,_,_,eMean⟩ := held_receipt_load_thermal_energy ({()} : Finset Unit)
    (fun _ => R) (fun _ => F) (fun _ => anchor) (fun _ => members) (fun _ => weight)
    (fun _ _ _ _ => Nat.cast_nonneg _) hn hβ
  have pI : Integrable P μ := by
    unfold P
    simp_rw [pinned_pair_plaquette_price_eq_receipt]
    exact (integrable_finsetSum _ (fun k _ =>
      (held_return_receipt_price_bm (pinnedInteractionReceipt k)).int)).const_mul β
  have pMean := wilson_box_cut_curvature_thermal_mean hn hβ times box buffer
  have point (w : PairedHistory N a n) : |A w| ≤ 2*E w+P w := by
    have H := wilson_box_selected_action_le_based_squares_and_curvature hn b0 times box noParent buffer w F
    let x := ((joinStationaryShell R).symm w).1
    have hL := held_return_family_excess_le_receipt_load ({()} : Finset Unit)
      (fun _ => R) (fun _ => F) (fun _ => anchor.castSucc) (fun _ => members) (fun _ => weight)
      (fun _ _ _ _ => Nat.cast_nonneg _) (fun _ _ v hv => rootOn v hv) w.1 w.2
    simp only [Finset.sum_singleton] at hL
    have matchRead (v : {v // wilsonShellInterior R v}) (hv : v ∈ members) :
        F.returnExcess w.1 w.2 anchor.castSucc v =
          returnChord (F.basedLink x v).1 (F.basedLink x v).2 :=
      F.returnExcess_eq_chord_of_zero_displacement _ _ _ v (winding v hv)
    have h : β*(∑ v ∈ members, weight v * (returnChord (F.basedLink x v).1 (F.basedLink x v).2)^2) ≤ E w := by
      apply mul_le_mul_of_nonneg_left _ b0
      refine le_trans (le_of_eq ?_) hL
      exact Finset.sum_congr rfl fun v hv => by rw [matchRead v hv]
    change |A w| ≤ 2*β*(∑ v ∈ members, weight v * (returnChord (F.basedLink x v).1
      (F.basedLink x v).2)^2) + P w at H
    exact H.trans (add_le_add ((mul_assoc 2 β _).trans_le
      (mul_le_mul_of_nonneg_left h (by norm_num))) le_rfl)
  have aB : BM A := selected_shell_log_action_bm b0 R F.frame F.continuous_frame.measurable
  have absB : BM (fun w => |A w|) := by
    obtain ⟨K,hK⟩ := aB.2
    exact ⟨aB.1.abs,K,fun w => by simpa only [abs_abs] using hK w⟩
  have mean : (∫ w,W w*|A w| ∂μ) ≤ C := by
    have eI : Integrable E μ := eB.int
    refine (integral_mono (μ := μ) (wb.mul absB).int (eI.const_mul (2:ℝ) |>.add pI)
      (fun w => ((mul_le_mul_of_nonneg_right (W1 w) (abs_nonneg _)).trans_eq (one_mul _)).trans
        (point w))).trans ?_
    change (∫ w,2*E w+P w ∂μ) ≤ C
    rw [integral_add (eI.const_mul (2:ℝ)) pI,integral_const_mul]
    change (∫ w,E w ∂μ) ≤ _ at eMean
    change (∫ w,P w ∂μ) ≤ _ at pMean
    refine (add_le_add (mul_le_mul_of_nonneg_left eMean (by norm_num : (0:ℝ) ≤ 2)) pMean).trans_eq ?_
    dsimp [C]
    ring
  have J := contour_paid_mass_from_mean (μ := μ) wb absB W0
    (C := C/t) (mean.trans_eq (div_mul_cancel₀ _ t0.ne').symm)
  have fB : BM (fun w => min 1 (Real.exp (-A w))) := by
    refine ⟨measurable_const.min aB.1.neg.exp,1,fun w => ?_⟩
    rw [abs_of_nonneg (le_min zero_le_one (Real.exp_pos _).le)]
    exact min_le_left _ _
  have gB : BM (fun w => Real.exp (-|A w|)) := by
    refine ⟨aB.1.abs.neg.exp,1,fun w => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have lower := integral_mono (μ := μ) (wb.mul gB).int (wb.mul fB).int (fun w =>
    mul_le_mul_of_nonneg_left (le_min
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
      (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _)))) (W0 w))
  have ob : BM (fun w => 1-|contourOdds (A w)|) := by
    have bound (w) : |contourOdds (A w)| ≤ 1 :=
      (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)
    refine ⟨measurable_const.sub (continuous_contourOdds.measurable.comp aB.1).abs,1,fun w => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (bound w))]
    exact sub_le_self _ (abs_nonneg _)
  have odds := integral_mono (μ := μ) (wb.mul gB).int (wb.mul ob).int (fun w =>
    mul_le_mul_of_nonneg_left (by linarith only [abs_contourOdds_le (A w)]) (W0 w))
  have paid : t*Real.exp (-(C/t)) ≤ ∫ w,W w*Real.exp (-|A w|) ∂μ := by
    rw [mul_comm]
    exact J
  exact ⟨paid.trans lower,paid.trans odds⟩

set_option maxHeartbeats 1700000 in
/-- The original odds of successive box exchanges pay the surviving
mass down to a prescribed floor. Above the floor this is the same
geometric iteration as the Pisot unmatched-length estimate. -/
theorem wilson_box_sequence_survival_to_floor (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (times : ℕ → Finset (Fin (N+1))) (box : ℕ → Flat a → Finset (Per n))
    (noParent : ∀ j, 0 ∉ times j) (buffer : ∀ j, Fin.last N ∉ times j)
    (anchor : ℕ → Fin N)
    (proper : ∀ j d, ∃ x : Per n, x ∉ box j d) :
    let R := fun j => pinnedBoxRegion (times j) (box j)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    ∃ F : ∀ j, HeldShellForest (R j),
      let load := fun j => heldReturnReceiptLoad ({()} : Finset Unit) (fun _ => R j) (fun _ => F j)
        (fun _ => (anchor j).castSucc) (fun _ => heldCutMembers (R j)) (fun _ => heldCutMemberWeight (R j))
      let cost := fun j => 8*wilsonVacuumLocalThermalConstant a *
        (2*(∑ r, load j r)+(pinnedCutInteractions (R j)).card)
      let A := fun j => selectedShellLogAction β (R j) (F j).frame
      ∀ (M : ℕ) (C η : ℝ), 0 ≤ C → 0 < η → (∀ j < M, cost j ≤ C) →
        (∫ w, ∏ j ∈ Finset.range M, |contourOdds (A j w)| ∂μ) ≤
          max η ((1-Real.exp (-(C/η)))^M) := by
  classical
  intro R μ
  have b0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability b0 N
  choose F pay using fun j => wilson_box_retained_common_fraction hn hβ
    (times j) (box j) (noParent j) (buffer j) (anchor j) (proper j)
  refine ⟨F,?_⟩
  intro load cost A M C η C0 η0 cap
  let Q := fun j (w : PairedHistory N a n) => |contourOdds (A j w)|
  let W := fun j w => ∏ k ∈ Finset.range j,Q k w
  let t := fun j => ∫ w,W j w ∂μ
  let δ := Real.exp (-(C/η))
  have δ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg C0 η0.le))
  have q0 (j w) : 0 ≤ Q j w := abs_nonneg _
  have q1 (j w) : Q j w ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)
  have qm (j) : Measurable (Q j) :=
    (continuous_contourOdds.measurable.comp
      (selected_shell_log_action_bm b0 (R j) (F j).frame (F j).continuous_frame.measurable).1).abs
  have w0 (j w) : 0 ≤ W j w := Finset.prod_nonneg fun k _ => q0 k w
  have w1 (j w) : W j w ≤ 1 := Finset.prod_le_one (fun k _ => q0 k w) (fun k _ => q1 k w)
  have wb (j) : BM (W j) := by
    refine ⟨Finset.measurable_prod _ (fun k _ => qm k),1,fun w => ?_⟩
    rw [abs_of_nonneg (w0 j w)]
    exact w1 j w
  have recut (j w) : W (j+1) w = W j w*Q j w := by
    unfold W
    rw [Finset.prod_range_succ]
  have down : Antitone t := by
    apply antitone_nat_of_succ_le
    intro j
    exact integral_mono (wb (j+1)).int (wb j).int fun w =>
      (recut j w).le.trans (mul_le_of_le_one_right (w0 j w) (q1 j w))
  change t M ≤ max η ((1-δ)^M)
  by_cases floor : t M ≤ η
  · exact floor.trans (le_max_left _ _)
  have active (j : ℕ) (jM : j ≤ M) : η < t j := (lt_of_not_ge floor).trans_le (down jM)
  have each (j : ℕ) (hj : j < M) : t (j+1) ≤ (1-δ)*t j := by
    have t0 : 0 < t j := η0.trans (active j hj.le)
    have c : cost j / t j ≤ C/η :=
      (div_le_div_of_nonneg_right (cap j hj) t0.le).trans
        (div_le_div_of_nonneg_left C0 η0 (active j hj.le).le)
    have h := (pay j (W j) (wb j) (w0 j) (w1 j) t0).2
    change t j * Real.exp (-(cost j/t j)) ≤ ∫ w,W j w*(1-Q j w) ∂μ at h
    have amount := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg c)) t0.le).trans h
    have e (w) : W j w*(1-Q j w) = W j w-W (j+1) w := by rw [recut, mul_sub,mul_one]
    simp_rw [e] at amount
    rw [integral_sub (wb j).int (wb (j+1)).int] at amount
    change t j*δ ≤ t j-t (j+1) at amount
    linarith only [amount]
  have byDepth (j : ℕ) (jM : j ≤ M) : t j ≤ (1-δ)^j := by
    induction j with
    | zero => simp [t,W]
    | succ j ih =>
      rw [pow_succ']
      exact (each j jM).trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le jM)) (sub_nonneg.mpr δ1))
  exact (byDepth M le_rfl).trans (le_max_right _ _)

/-- The bounded-receipt box comparisons now bound the actual Wilson
vacuum covariance. The geometric requirements preserve the observed
stencil and the cut data of every earlier exchange. -/
theorem wilson_vacuum_covariance_from_box_sequence (hn : 2 ≤ n.val) {β D : ℝ}
    (hβ : 1 ≤ β) (D0 : 0 ≤ D) (N M : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f) (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (times : ℕ → Finset (Fin (N+N+1))) (box : ℕ → Flat a → Finset (Per n))
    (noParent : ∀ j, 0 ∉ times j) (buffer : ∀ j, Fin.last (N+N) ∉ times j)
    (anchor : ℕ → Fin (N+N))
    (proper : ∀ j d, ∃ x : Per n, x ∉ box j d)
    (cover : ∀ j < M, ∀ e ∈ S,
      ((⟨N,by omega⟩ : Fin (N+N+1)),e) ∈ pinnedBoxRegion (times j) (box j))
    (timeGrow : ∀ j, j+1 < M → ∀ t ∈ times j, ∀ u : Fin (N+N+1),
      u.val ≤ t.val+1 → t.val ≤ u.val+1 → u ∈ times (j+1))
    (spaceGrow : ∀ j, j+1 < M → ∀ d x, x ∈ box j d → ∀ z : ℤ,
      |z| ≤ 2 → x+(z : Per n) ∈ box (j+1) d) :
    let R := fun j => pinnedBoxRegion (times j) (box j)
    ∃ F : ∀ j, HeldShellForest (R j),
      let load := fun j => heldReturnReceiptLoad ({()} : Finset Unit) (fun _ => R j) (fun _ => F j)
        (fun _ => (anchor j).castSucc) (fun _ => heldCutMembers (R j)) (fun _ => heldCutMemberWeight (R j))
      let cost := fun j => 8*wilsonVacuumLocalThermalConstant a *
        (2*(∑ r, load j r)+(pinnedCutInteractions (R j)).card)
      ∀ (C η : ℝ), 0 ≤ C → 0 < η → (∀ j < M, cost j ≤ C) →
        let ν := trans n SUtwo a
        let h := top ν (heatR a β)
        let P := ratio ν (heatR a β) h
        |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
          D^2/2 * max η ((1-Real.exp (-(C/η)))^M) := by
  intro R
  obtain ⟨F,h⟩ := wilson_box_sequence_survival_to_floor hn hβ times box noParent buffer anchor proper
  refine ⟨F,?_⟩
  intro load cost C η C0 η0 cap ν g P
  have pins (j : ℕ) (_ : j < M) (e : Tile a n) : (0,e) ∉ R j :=
    fun h => noParent j (Finset.mem_filter.mp h).2.1
  have next (j : ℕ) (hj : j+1 < M) : pinnedContourGrow (R j) ⊆ R (j+1) :=
    pinned_box_growth_subset (times j) (times (j+1)) (box j) (box (j+1)) (buffer j)
      (timeGrow j hj) (spaceGrow j hj)
  have inside (k : ℕ) (hk : k < M) (j : ℕ) (hjk : j ≤ k) : R j ⊆ R k := by
    induction k with
    | zero => simp [Nat.eq_zero_of_le_zero hjk]
    | succ k ih =>
      by_cases eq : j = k+1
      · simp [eq]
      · intro v hv
        have earlier := ih (by omega : k < M) (by omega : j ≤ k) hv
        exact next k hk (Finset.mem_union_left _ earlier)
  have nested (j k) (lt : j < k) (hk : k < M) : pinnedContourGrow (R j) ⊆ R k :=
    (next j (by omega)).trans (inside k hk (j+1) lt)
  have cov := wilson_vacuum_covariance_le_ordered_exchange_survival (zero_le_one.trans hβ) D0
    N M f fb osc inv S localRead R pins cover nested (fun j => (F j).frame)
    (fun j => (F j).continuous_frame.measurable)
  exact cov.trans (mul_le_mul_of_nonneg_left (h M C η C0 η0 cap) (by positivity))

set_option maxHeartbeats 1050000 in
/-- A family of actual held collar members supplies two fixed
recurring cuts when the common rooted comparisons lie within
bounded charts below one lattice period. These are the based
returns of the held forest, with their actual member labels. -/
theorem held_collar_based_return_family_recurrence {J : Type*} [Fintype J]
    (L : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {n : Side} {N : ℕ} (_hn : 2 ≤ n.val) (_short : L < n.val)
        {β : ℝ} (_hβ : 1 ≤ β)
        (R : Finset (PinnedLink N a n)) (F : HeldShellForest R)
        (member : J → {v // wilsonShellInterior R v})
        (_root : ∀ j, F.rootVertex (member j).1.2.1 =
          F.rootVertex (forward a (member j).1.2.1 (member j).1.2.2))
        (_len : ∀ j, (F.spatialCycle (member j).1).length ≤ L)
        (cuts : Fin M → Fin N),
      let read := fun i (w : PairedHistory N a n) j =>
        let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
        Real.sqrt β • ((Orient.lift
          (F.basedLink (HeldShellForest.atSlice (node (cuts i).castSucc)) (member j)).1 : ℍ[ℝ])-1)
      ∃ i j : Fin M, i < j ∧
        1/(2*(M:ℝ)^2) ≤ (wilsonStationaryPairPathLaw β N).real
          {w | dist (read i w) (read j w) < ε} := by
  obtain ⟨M,M0,recur⟩ := wilson_contractible_return_family_recurrence (a := a) (J := J) L ε0
  refine ⟨M,M0,?_⟩
  intro n N hn short β hβ R F member root len cuts read
  let base := fun j => plane a 0 (F.rootVertex (member j).1.2.1)
  let word := fun j => F.spatialCycle (member j).1
  have closed (j) : ∀ d, signedAxisDisplacement (word j) d = 0 :=
    short_closed_return_zero_displacement (base j) (word j)
      (F.spatial_cycle_reads_based_link (1,1) 0 (member j) (root j)).1
      ((len j).trans_lt short)
  have mass := recur hn hβ base word len closed cuts
  have eq (i : Fin M) (w : PairedHistory N a n) :
      read i w = scaledClosedReturnRead β base word
        ((Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 (cuts i).castSucc).1) := by
    funext j
    let P := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 (cuts i).castSucc
    have h := (F.spatial_cycle_reads_based_link P 0 (member j) (root j)).2
    rw [HeldShellForest.travel_pair_projections] at h
    have h' := congrArg Prod.fst h
    change travel (spatialSliceLinks P.1) (base j) (word j) =
      (F.basedLink (HeldShellForest.atSlice P) (member j)).1 at h'
    change Real.sqrt β • ((Orient.lift (F.basedLink (HeldShellForest.atSlice P) (member j)).1 : ℍ[ℝ])-1) =
      Real.sqrt β • ((Orient.lift (travel (spatialSliceLinks P.1) (base j) (word j)) : ℍ[ℝ])-1)
    rw [h']
  have hmass : (1/2:ℝ) ≤ (wilsonStationaryPairPathLaw β N).real
      {w | ∃ i j : Fin M, i < j ∧ dist (read i w) (read j w) < ε} := by
    simp_rw [eq]
    exact mass
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  exact fixed_occurrence_pair_of_return_mass μ M0 read ε hmass


set_option maxHeartbeats 1700000 in
/-- A bounded actual held collar supplies one finite return family
for all of its members. The forest, the coordinates and the pair
of recurring cuts are chosen before evaluating the returns. -/
theorem wilson_held_collar_all_returns_recur
    (K : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {n : Side} {N : ℕ} (_hn : 2 ≤ n.val) (_short : 2*K+1 < n.val)
        (_hN : 0 < N) {β : ℝ} (_hβ : 1 ≤ β)
        (R : Finset (PinnedLink N a n))
        (_cap : (pinnedHeldCollar R).card ≤ K)
        (cuts : Fin M → Fin N),
      ∃ F : HeldShellForest R,
        (∀ l : WilsonFreeHistoryLink N a n, (l.1.succ,l.2) ∈ pinnedHeldCollar R →
          F.rootVertex l.2.1 = F.rootVertex (forward a l.2.1 l.2.2)) ∧
        ∃ i j : Fin M, i < j ∧
        let read := fun (k : Fin M) (w : PairedHistory N a n)
          (v : {l : WilsonFreeHistoryLink N a n // wilsonShellInterior R l}) =>
          let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
          Real.sqrt β • ((Orient.lift
            (F.basedLink (HeldShellForest.atSlice (node (cuts k).castSucc)) v).1 : ℍ[ℝ])-1)
        1/(2*(M:ℝ)^2) ≤ (wilsonStationaryPairPathLaw β N).real
          {w | ∀ (l : WilsonFreeHistoryLink N a n)
            (hm : (l.1.succ,l.2) ∈ pinnedHeldCollar R),
            let v : {l : WilsonFreeHistoryLink N a n // wilsonShellInterior R l} :=
              ⟨l,(Finset.mem_inter.mp hm).2⟩
            dist (read i w v) (read j w v) < ε} := by
  classical
  obtain ⟨M,M0,recur⟩ := wilson_contractible_return_family_recurrence (a := a)
    (J := Fin K) (2*K+1) ε0
  refine ⟨M,M0,?_⟩
  intro n N hn short hN β hβ R cap cuts
  obtain ⟨F,tree,root,depth⟩ := held_shell_forest_exists_with_depth_bound R hN
  let A : Finset (WilsonFreeHistoryLink N a n) := Finset.univ.filter
    (fun l => (l.1.succ,l.2) ∈ pinnedHeldCollar R)
  have mem (v : A) : (v.1.1.succ,v.1.2) ∈ pinnedHeldCollar R :=
    (Finset.mem_filter.mp v.2).2
  have cardA : A.card ≤ K := by
    refine (Finset.card_le_card_of_injOn (fun l => (l.1.succ,l.2)) ?_ ?_).trans cap
    · intro l h
      exact (Finset.mem_filter.mp h).2
    · intro u _ v _ h
      exact Prod.ext (Fin.succ_inj.mp (congrArg (fun v : PinnedLink N a n => v.1) h))
        (congrArg (fun v : PinnedLink N a n => v.2) h)
  let enum := A.equivFinOfCardEq (rfl : A.card = A.card)
  let entry (v : A) : Site n × Walk :=
    (plane a 0 (F.rootVertex v.1.2.1), F.spatialCycle v.1)
  let chart (j : Fin K) : Site n × Walk :=
    if h : j.val < A.card then entry (enum.symm ⟨j.val,h⟩) else (0,[])
  let base := fun j => (chart j).1
  let word := fun j => (chart j).2
  have entry_len (v : A) : (entry v).2.length ≤ 2*K+1 := by
    change (F.spatialCycle v.1).length ≤ _
    have p := (F.spatial_path_length_le_depth v.1.2.1).trans
      ((depth _).trans cap)
    have q := (F.spatial_path_length_le_depth (forward a v.1.2.1 v.1.2.2)).trans
      ((depth _).trans cap)
    simp only [HeldShellForest.spatialCycle,List.length_append,List.length_singleton]
    have len : (reverse (F.spatialPath (forward a v.1.2.1 v.1.2.2))).length =
        (F.spatialPath (forward a v.1.2.1 v.1.2.2)).length := by simp [reverse]
    omega
  have entry_closed (v : A) : ∀ d, signedAxisDisplacement (entry v).2 d = 0 := by
    let x : {l : WilsonFreeHistoryLink N a n // wilsonShellInterior R l} :=
      ⟨v.1,(Finset.mem_inter.mp (mem v)).2⟩
    exact short_closed_return_zero_displacement (entry v).1 (entry v).2
      (F.spatial_cycle_reads_based_link (1,1) 0 x (root _ (mem v))).1
      ((entry_len v).trans_lt short)
  have len (j : Fin K) : (word j).length ≤ 2*K+1 := by
    dsimp [word,chart]
    split
    · exact entry_len _
    · simp
  have closed (j : Fin K) : ∀ d, signedAxisDisplacement (word j) d = 0 := by
    intro d
    dsimp [word,chart]
    split
    · exact entry_closed _ d
    · simp [signedAxisDisplacement]
  let read := fun i (w : PairedHistory N a n) =>
    let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
    scaledClosedReturnRead β base word ((node (cuts i).castSucc).1)
  have hmass : (1/2:ℝ) ≤ (wilsonStationaryPairPathLaw β N).real
      {w | ∃ i j : Fin M, i < j ∧ dist (read i w) (read j w) < ε} :=
    recur hn hβ base word len closed cuts
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  obtain ⟨i,j,lt,amount⟩ := fixed_occurrence_pair_of_return_mass μ M0 read ε hmass
  refine ⟨F,root,i,j,lt,?_⟩
  refine amount.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro w hw l hm
  let v : A := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
  let index := (enum v).castLE cardA
  have chosen : chart index = entry v := by
    change (if h : (enum v).val < A.card then entry (enum.symm ⟨(enum v).val,h⟩)
      else (0,[])) = _
    rw [dif_pos (enum v).isLt]
    exact congrArg entry (enum.symm_apply_apply v)
  let x : {l : WilsonFreeHistoryLink N a n // wilsonShellInterior R l} :=
    ⟨l,(Finset.mem_inter.mp hm).2⟩
  let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
  have one (k : Fin M) : read k w index =
      Real.sqrt β • ((Orient.lift
        (F.basedLink (HeldShellForest.atSlice (node (cuts k).castSucc)) x).1 : ℍ[ℝ])-1) := by
    let P := node (cuts k).castSucc
    have h := (F.spatial_cycle_reads_based_link P 0 x (root _ hm)).2
    rw [HeldShellForest.travel_pair_projections] at h
    have h' := congrArg Prod.fst h
    change travel (spatialSliceLinks P.1) (entry v).1 (entry v).2 =
      (F.basedLink (HeldShellForest.atSlice P) x).1 at h'
    change Real.sqrt β • ((Orient.lift (travel (spatialSliceLinks P.1)
      (chart index).1 (chart index).2) : ℍ[ℝ])-1) = _
    rw [chosen,h']
  have point : dist (read i w index) (read j w index) < ε := by
    have h : dist (read i w index) (read j w index) ≤ dist (read i w) (read j w) := by
      simp only [dist_eq_norm]
      exact norm_le_pi_norm (read i w - read j w) index
    exact h.trans_lt hw
  simpa only [one] using point


/-- Read an actual closed held path on one physical sheet at a cut. -/
def HeldShellForest.scaledReadAt (F : HeldShellForest R) (β : ℝ)
    (t : Fin (N+1)) (v : WilsonFreeHistoryLink N a n)
    (w : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) : ℍ[ℝ] :=
  Real.sqrt β • ((Orient.lift (travel
    (spatialSliceLinks (Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2 t))
    (plane a 0 (F.rootVertex v.2.1)) (F.spatialCycle v)) : ℍ[ℝ])-1)

private theorem held_scaled_read_at_continuous (F : HeldShellForest R) (β : ℝ)
    (t : Fin (N+1)) (v : WilsonFreeHistoryLink N a n) :
    Continuous (F.scaledReadAt β t v) := by
  let r : Leaf SUtwo a n → Unit → ℍ[ℝ] := scaledClosedReturnRead β
    (fun _ => plane a 0 (F.rootVertex v.2.1)) (fun _ => F.spatialCycle v)
  have rc : Continuous r := scaled_closed_return_read_continuous _ _ _
  have tc : Continuous (fun w : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) =>
      Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2 t) := by
    induction t using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd
  exact ((continuous_apply ()).comp rc).comp tc

set_option maxHeartbeats 1300000 in
/-- Every actual held member of the bounded collar recurs at the
same fixed cuts on both physical sheets. Independence of the
original pair gives a positive mass squared, with no independence
assumption between the two cuts. -/
theorem wilson_held_collar_both_returns_recur
    (K : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {n : Side} {N : ℕ} (_hn : 2 ≤ n.val) (_short : 2*K+1 < n.val)
        (_hN : 0 < N) {β : ℝ} (_hβ : 1 ≤ β)
        (R : Finset (PinnedLink N a n)) (_cap : (pinnedHeldCollar R).card ≤ K)
        (cuts : Fin M → Fin N),
      ∃ (F : HeldShellForest R) (i j : Fin M), i < j ∧
        let S := {h : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) |
          ∀ v : WilsonFreeHistoryLink N a n, (v.1.succ,v.2) ∈ pinnedHeldCollar R →
            dist (F.scaledReadAt β (cuts i).castSucc v h)
              (F.scaledReadAt β (cuts j).castSucc v h) < ε}
        (1/(2*(M:ℝ)^2))^2 ≤ (wilsonStationaryPairPathLaw β N).real
          {w | pairedHistoryFirst w ∈ S ∧ pairedHistorySecond w ∈ S} := by
  classical
  obtain ⟨M,M0,recur⟩ := wilson_held_collar_all_returns_recur (a := a) K ε0
  refine ⟨M,M0,?_⟩
  intro n N hn short hN β hβ R cap cuts
  obtain ⟨F,root,i,j,lt,weight⟩ := recur hn short hN hβ R cap cuts
  refine ⟨F,i,j,lt,?_⟩
  let H := Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)
  let S := {h : H | ∀ v : WilsonFreeHistoryLink N a n, (v.1.succ,v.2) ∈ pinnedHeldCollar R →
    dist (F.scaledReadAt β (cuts i).castSucc v h) (F.scaledReadAt β (cuts j).castSucc v h) < ε}
  have Sm : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro v
    by_cases hv : (v.1.succ,v.2) ∈ pinnedHeldCollar R
    · simp only [hv,true_implies]
      exact measurableSet_lt
        ((held_scaled_read_at_continuous F β _ v).measurable.dist
          (held_scaled_read_at_continuous F β _ v).measurable)
        measurable_const
    · simp [hv]
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  have first : 1/(2*(M:ℝ)^2) ≤ μ.real {w | pairedHistoryFirst w ∈ S} := by
    refine weight.trans (measureReal_mono ?_ (measure_ne_top _ _))
    intro w hw v hv
    let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
    let x : {l // wilsonShellInterior R l} := ⟨v,(Finset.mem_inter.mp hv).2⟩
    have read (t : Fin (N+1)) :
        F.scaledReadAt β t v (pairedHistoryFirst w) =
          Real.sqrt β • ((Orient.lift
            (F.basedLink (HeldShellForest.atSlice (node t)) x).1 : ℍ[ℝ])-1) := by
      have h := (F.spatial_cycle_reads_based_link (node t) 0 x (root v hv)).2
      rw [HeldShellForest.travel_pair_projections] at h
      have h' := congrArg Prod.fst h
      have e : (Fin.cons (α := fun _ => Leaf SUtwo a n) (pairedHistoryFirst w).1
          (pairedHistoryFirst w).2 t) = (node t).1 := by
        induction t using Fin.cases <;> rfl
      unfold HeldShellForest.scaledReadAt
      rw [e]
      change travel (spatialSliceLinks (node t).1) (plane a 0 (F.rootVertex v.2.1))
        (F.spatialCycle v) = (F.basedLink (HeldShellForest.atSlice (node t)) x).1 at h'
      rw [h']
    rw [read,read]
    exact hw v hv
  change (1/(2*(M:ℝ)^2))^2 ≤ μ.real {w | pairedHistoryFirst w ∈ S ∧ pairedHistorySecond w ∈ S}
  rw [wilson_stationary_pair_same_event_mass_sq (zero_le_one.trans hβ) S Sm]
  exact pow_le_pow_left₀ (by positivity) first 2


/-- The canonical integer address of a coarse row in the placed chart. -/
abbrev wilsonChartIntegerRow (b v : Row a n) : Cover := heldIntegerRow b v

/-- The two sheet reads of a paired transport are the transports of its two projections. -/
theorem HeldShellForest.travel_pair_components (U : Links (Per n) WilsonPairedLink)
    (b : Site n) (w : Walk) :
    travel U b w = (travel (fun e => (U e).1) b w,travel (fun e => (U e).2) b w) :=
  HeldShellForest.travel_pair_projections U b w

/-- Endpoint calculation commutes with projection from the integer chart. -/
theorem wilson_cover_project_stop (nf : Side) (t x : Cover) (p : Walk) :
    exchangeTorusSite nf (t+stop x p) = stop (exchangeTorusSite nf (t+x)) p :=
  cover_project_stop nf t x p

/-- The recorded occurrence list is the projection of the integer occurrence list. -/
theorem wilson_cover_read_links_project (nf : Side) (t b : Cover) (p : Walk) :
    returnReadLinks (exchangeTorusSite nf (t+b)) p =
      (coverReturnReadLinks b p).map (fun e => (exchangeTorusSite nf (t+e.1),e.2)) :=
  cover_read_links_project nf t b p

end
end Foundations.Substitutions.WilsonTick
