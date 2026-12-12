import Foundations.Substitutions.WilsonTick.FieldContinuumStapleRebuild
import Foundations.Substitutions.WilsonTick.FieldContinuumSparseRailEnds

/-! Each conditional staple is read by a finite roster of actual
closed Wilson walks in the frame of the retained forest. Their
signed quaternion sum is compared before any norm or thermal sum. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators Quaternion Topology symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- Close the complementary plaquette path by the two ordered
anchor routes to its endpoints. -/
def stapleClosingWalk (l : Edge (Site n)) (P Q : Walk) (p : Face (Per n)) : Walk :=
  (P++Orient.complementaryFaceArc p (Orient.pos l p))++reverse Q

theorem staple_closing_walk_closes (b : Site n) (l : Edge (Site n))
    (P Q : Walk) (start : stop b P = l.1) (last : stop b Q = l.1+step l.2)
    (p : Face (Per n)) (hp : p ∈ Orient.through l) :
    stop b (stapleClosingWalk l P Q p) = b := by
  have arc := (Orient.complementary_face_arc_read p (Orient.pos l p) (1 : Config SUtwo n)).1
  rw [Orient.pos_spec l p hp] at arc
  rw [stapleClosingWalk,stop_append,stop_append,start,arc,← last,reverse_stop]

/-- The signed sum of the actual closed reads is the transported
grouped staple. The same finite incident roster appears on each
sheet, with the original oriented plaquette slots. -/
theorem staple_closing_sum_eq_transported_staple (W : Config SUtwo n) (b : Site n)
    (l : Edge (Site n)) (P Q : Walk)
    (start : stop b P = l.1) (last : stop b Q = l.1+step l.2) :
    (∑ p ∈ Orient.through l, (Orient.lift (travel W b (stapleClosingWalk l P Q p)) : ℍ[ℝ])) =
      (Orient.lift (travel W b P) : ℍ[ℝ])*star (Orient.sq W l)*
        star (Orient.lift (travel W b Q) : ℍ[ℝ]) := by
  have read (p : Face (Per n)) (hp : p ∈ Orient.through l) :
      (Orient.lift (travel W b (stapleClosingWalk l P Q p)) : ℍ[ℝ]) =
      (Orient.lift (travel W b P) : ℍ[ℝ])*star (Orient.squat W p (Orient.pos l p))*
        star (Orient.lift (travel W b Q) : ℍ[ℝ]) := by
    have arc := Orient.complementary_face_arc_read p (Orient.pos l p) W
    dsimp only at arc
    rw [Orient.pos_spec l p hp] at arc
    rw [stapleClosingWalk,travel_append,stop_append,start,arc.1,← last,travel_reverse,
      travel_append,start,Orient.lift_mul,Orient.lift_mul,Orient.lift_inv,arc.2]
  rw [show star (Orient.sq W l) =
      ∑ p ∈ Orient.through l, star (Orient.squat W p (Orient.pos l p)) by
      simp [Orient.sq,star_sum],Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl read

/-- The closing phase is paid by the norm of a signed sum of return
reads. Coincident contributions can cancel inside the norm. -/
theorem staple_center_difference_le_closing_sum
    (W V : Config SUtwo n) (b : Site n) (l : Edge (Site n)) (P Q : Walk)
    (start : stop b P = l.1) (last : stop b Q = l.1+step l.2) :
    let c := fun U : Config SUtwo n => (Orient.lift (travel U b P) : ℍ[ℝ]) *
      wilsonConditionalStapleCenter U l * star (Orient.lift (travel U b Q) : ℍ[ℝ])
    min ‖Orient.sq W l‖ ‖Orient.sq V l‖ * ‖c W-c V‖ ≤
      2*‖∑ p ∈ Orient.through l,
        ((Orient.lift (travel W b (stapleClosingWalk l P Q p)) : ℍ[ℝ]) -
          (Orient.lift (travel V b (stapleClosingWalk l P Q p)) : ℍ[ℝ]))‖ := by
  intro c
  rw [Finset.sum_sub_distrib,staple_closing_sum_eq_transported_staple W b l P Q start last,
    staple_closing_sum_eq_transported_staple V b l P Q start last]
  exact transported_staple_centers_le_staple_sums W V l (travel W b P) (travel W b Q)
    (travel V b P) (travel V b Q)


private def stapleAnchorRise (a : Axis) (t : ℕ) : Walk :=
  List.replicate t (posDir a)

private theorem staple_anchor_rise_native (w : PairedHistory N a n)
    (s : Per n) (x : Row a n) (t : ℕ) :
    stop (plane a s x) (stapleAnchorRise a t) = plane a (s+(t:Per n)) x ∧
      travel (HeldShellForest.nativeHistoryLinks w.1 w.2) (plane a s x) (stapleAnchorRise a t) = 1 := by
  induction t generalizing s with
  | zero => simp [stapleAnchorRise,stop,travel]
  | succ t ih =>
    have h := ih (s+1)
    have read := fine_history_time_read w (plane a s x)
    constructor
    · rw [stapleAnchorRise,List.replicate_succ,stop,Step.vec_pos,lift_time]
      change stop (plane a (s+1) x) (stapleAnchorRise a t) = _
      rw [h.1,Nat.cast_succ,add_assoc,add_comm (1:Per n)]
    · rw [stapleAnchorRise,List.replicate_succ,travel,Step.pos_read,Step.vec_pos,lift_time]
      change HeldShellForest.nativeHistoryLinks w.1 w.2 (plane a s x,a) *
        travel (HeldShellForest.nativeHistoryLinks w.1 w.2) (plane a (s+1) x) (stapleAnchorRise a t) = 1
      rw [h.2,read,mul_one]

/-- The anchor for a staple is the original ordered forest path
followed by the axial ride to the recorded slice. The ride has
identity transport on the actual stationary history. -/
def HeldShellForest.nativeStapleAnchor {S : Finset (PinnedLink N a n)}
    (F : HeldShellForest S) (t : ℕ) (x : Row a n) : Walk :=
  F.nativePath x ++ stapleAnchorRise a t

theorem HeldShellForest.native_staple_anchor_reads {S : Finset (PinnedLink N a n)}
    (F : HeldShellForest S) (inside : N < n.val) (w : PairedHistory N a n)
    (t : ℕ) (x : Row a n) :
    let b := plane a 0 (F.rootVertex x)
    stop b (F.nativeStapleAnchor t x) = plane a (t:Per n) x ∧
    travel (HeldShellForest.nativeHistoryLinks w.1 w.2) b (F.nativeStapleAnchor t x) =
      F.transport ((joinStationaryShell S).symm w).1 x := by
  intro b
  have h := F.native_path_transport w.1 w.2 inside x
  dsimp only at h
  have rise := staple_anchor_rise_native w 0 x t
  have record : (fun l : {v // wilsonShellInterior S v} => pinnedHistoryLink w.1 w.2 (l.1.1.succ,l.1.2)) =
      ((joinStationaryShell S).symm w).1 :=
    funext (fun v => (shell_coordinate_read S w v).symm)
  change stop b (F.nativePath x) = plane a 0 x ∧
    travel (HeldShellForest.nativeHistoryLinks w.1 w.2) b (F.nativePath x) = _ at h
  rw [record] at h
  unfold HeldShellForest.nativeStapleAnchor
  constructor
  · rw [stop_append,h.1,rise.1,zero_add]
  · rw [travel_append,h.1,h.2,rise.2,mul_one]

/-- This is the closed native word paid at an off-forest staple,
in the actual spacetime placement. Each incident arc has its own
word and the two anchor paths are exactly the forest paths. -/
def HeldShellForest.nativeStapleClosingWalk {S : Finset (PinnedLink N a n)}
    (F : HeldShellForest S) (t : ℕ) (e : Tile a n) (p : Face (Per n)) : Walk :=
  stapleClosingWalk (plane a (t:Per n) e.1,e.2.val)
    (F.nativeStapleAnchor t e.1) (F.nativeStapleAnchor t (forward a e.1 e.2)) p

/-- Transport the signed sum through the original native replay.
The phase bound is on the same paired path law's conditional
staples, with every complementary arc closing at the old root. -/
theorem HeldShellForest.native_staple_closing_sum {S : Finset (PinnedLink N a n)}
    (F : HeldShellForest S) (inside : N < n.val)
    (w : PairedHistory N a n) (t : ℕ) (e : Tile a n)
    (same : F.rootVertex e.1 = F.rootVertex (forward a e.1 e.2)) :
    let l : Edge (Site n) := (plane a (t:Per n) e.1,e.2.val)
    let b := plane a 0 (F.rootVertex e.1)
    let W := stationaryHistoryTorusField w.1.1 (fun j => (w.2 j).1)
    let V := stationaryHistoryTorusField w.1.2 (fun j => (w.2 j).2)
    let x := ((joinStationaryShell S).symm w).1
    let g := F.transport x e.1
    let h := F.transport x (forward a e.1 e.2)
    (∀ p ∈ Orient.through l, stop b (F.nativeStapleClosingWalk t e p) = b) ∧
    min ‖Orient.sq W l‖ ‖Orient.sq V l‖ *
      ‖(Orient.lift g.1 : ℍ[ℝ])*wilsonConditionalStapleCenter W l*star (Orient.lift h.1 : ℍ[ℝ]) -
        (Orient.lift g.2 : ℍ[ℝ])*wilsonConditionalStapleCenter V l*star (Orient.lift h.2 : ℍ[ℝ])‖ ≤
      2*‖∑ p ∈ Orient.through l,
        ((Orient.lift (travel W b (F.nativeStapleClosingWalk t e p)) : ℍ[ℝ]) -
          (Orient.lift (travel V b (F.nativeStapleClosingWalk t e p)) : ℍ[ℝ]))‖ := by
  intro l b W V x g h
  let P := F.nativeStapleAnchor t e.1
  let Q := F.nativeStapleAnchor t (forward a e.1 e.2)
  have s := F.native_staple_anchor_reads inside w t e.1
  have q := F.native_staple_anchor_reads inside w t (forward a e.1 e.2)
  dsimp only at s q
  rw [← same] at q
  have start : stop b P = l.1 := s.1
  have last : stop b Q = l.1+step l.2 := q.1.trans (Slice.shift a (t:Per n) e.1 (p := e.2)).symm
  have reads (T : Walk) (j : WilsonPairedLink)
      (eq : travel (HeldShellForest.nativeHistoryLinks w.1 w.2) b T = j) :
      travel W b T = j.1 ∧ travel V b T = j.2 := by
    rw [HeldShellForest.travel_pair_components] at eq
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  obtain ⟨gW,gV⟩ := reads P g s.2
  obtain ⟨hW,hV⟩ := reads Q h q.2
  refine ⟨fun p hp => staple_closing_walk_closes b l P Q start last p hp,?_⟩
  have bound := staple_center_difference_le_closing_sum W V b l P Q start last
  dsimp only at bound
  rw [gW,gV,hW,hV] at bound
  exact bound


private def edgeTranslate (t : Site n) (e : Edge (Site n)) : Edge (Site n) := (e.1+t,e.2)

private def faceTranslate (t : Site n) (p : Face (Per n)) : Face (Per n) := (p.1+t,p.2)

private theorem edge_translate_injective (t : Site n) : Function.Injective (edgeTranslate t) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  change (x+t,i) = (y+t,j) at h
  obtain ⟨hx,hi⟩ := Prod.mk.inj h
  exact Prod.ext (add_right_cancel hx) hi

private def faceTranslateEmbedding (t : Site n) : Face (Per n) ↪ Face (Per n) :=
  ⟨faceTranslate t,by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    change (x+t,i) = (y+t,j) at h
    obtain ⟨hx,hi⟩ := Prod.mk.inj h
    exact Prod.ext (add_right_cancel hx) hi⟩

private theorem translated_face_flink (t : Site n) (p : Face (Per n)) (k : Fin 4) :
    Orient.flink (faceTranslate t p) k = edgeTranslate t (Orient.flink p k) := by
  obtain ⟨p0,p1,p2,p3⟩ := Orient.flink_vals p
  obtain ⟨q0,q1,q2,q3⟩ := Orient.flink_vals (faceTranslate t p)
  fin_cases k
  · change Orient.flink (faceTranslate t p) 0 = edgeTranslate t (Orient.flink p 0)
    rw [q0,p0]
    rfl
  · change Orient.flink (faceTranslate t p) 1 = edgeTranslate t (Orient.flink p 1)
    rw [q1,p1]
    dsimp [faceTranslate,edgeTranslate]
    congr 1
    abel
  · change Orient.flink (faceTranslate t p) 2 = edgeTranslate t (Orient.flink p 2)
    rw [q2,p2]
    dsimp [faceTranslate,edgeTranslate]
    congr 1
    abel
  · change Orient.flink (faceTranslate t p) 3 = edgeTranslate t (Orient.flink p 3)
    rw [q3,p3]
    rfl

private theorem translated_through (t : Site n) (l : Edge (Site n)) :
    (Orient.through l).map (faceTranslateEmbedding t) = Orient.through (edgeTranslate t l) := by
  classical
  ext f
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨_,k,hk⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,(translated_face_flink t p k).trans
      (congrArg (edgeTranslate t) hk)⟩
  · intro h
    obtain ⟨_,k,hk⟩ := Finset.mem_filter.mp h
    let p := faceTranslate (-t) f
    have eq : faceTranslateEmbedding t p = f := by
      rcases f with ⟨x,d⟩
      change ((x+ -t)+t,d) = (x,d)
      rw [neg_add_cancel_right]
    refine Finset.mem_map.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,?_⟩,eq⟩
    apply edge_translate_injective t
    rw [← translated_face_flink]
    exact (congrArg (fun q => Orient.flink q k) eq).trans hk

private theorem qread_translate (t : Site n) (W : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    Orient.qread (Lattice.translate t W) p k = Orient.qread W (faceTranslate t p) k := by
  unfold Orient.qread
  rw [translated_face_flink]
  rfl

/-- Translation preserves all incident slots and their orientation. -/
theorem native_staple_translate (hn : 2 ≤ n.val) (t : Site n)
    (W : Config SUtwo n) (l : Edge (Site n)) :
    Orient.sq (Lattice.translate t W) l = Orient.sq W (edgeTranslate t l) := by
  classical
  unfold Orient.sq
  rw [← translated_through,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p hp
  let k := Orient.pos l p
  have mem : faceTranslate t p ∈ Orient.through (edgeTranslate t l) := by
    rw [← translated_through]
    exact Finset.mem_map.mpr ⟨p,hp,rfl⟩
  have idx : Orient.pos (edgeTranslate t l) (faceTranslate t p) = k := by
    apply Orient.flink_inj hn (faceTranslate t p)
    rw [Orient.pos_spec _ _ mem,translated_face_flink,show Orient.flink p k = l from Orient.pos_spec _ _ hp]
  change Orient.squat (Lattice.translate t W) p k =
    Orient.squat W (faceTranslate t p) (Orient.pos (edgeTranslate t l) (faceTranslate t p))
  rw [idx]
  unfold Orient.squat
  simp only [qread_translate]
  rfl

private def nativeWindowShift (a : Axis) (j : ℕ) : Site n :=
  Pi.single a (j:Per n)

private theorem window_spatial_read_translate (inside : N < n.val)
    (j : Fin N) (room : j.val+1 < N) (w : PairedHistory N a n)
    (l : Edge (Site n)) (clock : l.1 a = 0 ∨ l.1 a = 1 ∨ l.1 a = 2) :
    firstHistoryMiddleWindow j room w l =
      Lattice.translate (nativeWindowShift a j.val)
        (stationaryHistoryTorusField w.1.1 (fun i => (w.2 i).1)) l := by
  let p := w.1.1
  let q := fun i => (w.2 i).1
  let t := nativeWindowShift (n := n) a j.val
  let W := stationaryHistoryTorusField p q
  by_cases hd : l.2 = a
  · simp only [firstHistoryMiddleWindow,wilsonMiddleWindow,chain,dif_pos hd,Lattice.translate,
      stationaryHistoryTorusField]
    rfl
  let e : Tile a n := (drop a l.1,⟨l.2,hd⟩)
  have pos : l.1+t = plane a (l.1 a+(j.val:Per n)) e.1 := by
    funext i
    by_cases h : i = a
    · subst i
      rw [plane_pos]
      simp [t,nativeWindowShift]
    · let i' : Flat a := ⟨i,h⟩
      change (l.1+t) i' = plane a (l.1 a+(j.val:Per n)) e.1 i'
      rw [plane_row]
      simp [e,drop,t,nativeWindowShift,h,i']
  have read (d : ℕ) (eq : l.1 a = (d:Per n)) (cap : j.val+d ≤ N) :
      W (edgeTranslate t l) =
        Fin.cons (α := fun _ => Leaf SUtwo a n) p q ⟨j.val+d,by omega⟩ e := by
    have cap' : j.val+d < n.val := cap.trans_lt inside
    change W (l.1+t,l.2) = _
    rw [pos,eq,← Nat.cast_add,show d+j.val = j.val+d from Nat.add_comm _ _]
    change W (plane a ((j.val+d:ℕ):Per n) e.1,e.2.val) = _
    unfold W stationaryHistoryTorusField
    rw [chain_space,ZMod.val_natCast_of_lt cap',dif_pos (by omega : j.val+d < N+1)]
  have eq : (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 j.castSucc).1 =
      Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc := by
    generalize j.castSucc = i
    induction i using Fin.cases <;> rfl
  change firstHistoryMiddleWindow j room w l = W (edgeTranslate t l)
  rcases clock with z|o|tw
  · rw [read 0 (by simpa only [Nat.cast_zero] using z) (by omega)]
    have ij : (⟨j.val+0,by omega⟩ : Fin (N+1)) = j.castSucc := Fin.ext (by simp)
    rw [ij]
    simp only [firstHistoryMiddleWindow,wilsonMiddleWindow,chain,dif_neg hd,z,if_true,eq,p,q,e]
  · rw [read 1 (by simpa only [Nat.cast_one] using o) (by omega)]
    have ij : (⟨j.val+1,by omega⟩ : Fin (N+1)) = j.succ := Fin.ext rfl
    have nz : (1:Per n) ≠ 0 := by
      intro h
      have h' := congrArg ZMod.val h
      simp [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1 < n.val by omega)] at h'
    rw [ij]
    simp only [firstHistoryMiddleWindow,wilsonMiddleWindow,chain,dif_neg hd,o,if_neg nz,if_true,
      Fin.cons_succ,p,q,e]
  · rw [read 2 tw (by omega)]
    have ij : (⟨j.val+2,by omega⟩ : Fin (N+1)) = (nextHistoryRow j room).succ :=
      Fin.ext rfl
    have v₂ : (2:Per n).val = 2 := ZMod.val_natCast_of_lt (by omega : 2 < n.val)
    have v₁ : (1:Per n).val = 1 := by
      simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt (by omega : 1 < n.val))
    have nz : (2:Per n) ≠ 0 := fun h => by have := congrArg ZMod.val h; simp [v₂] at this
    have no : (2:Per n) ≠ 1 := fun h => by have := congrArg ZMod.val h; simp [v₂,v₁] at this
    rw [ij]
    simp only [firstHistoryMiddleWindow,wilsonMiddleWindow,chain,dif_neg hd,tw,if_neg nz,if_neg no,
      if_true,Fin.cons_succ,p,q,e]

private theorem middle_incident_read_clock (e : Tile a n)
    (f : Face (Per n)) (hf : f ∈ Orient.through (plane a 1 e.1,e.2.val)) (k : Fin 4) :
    (Orient.flink f k).1 a = 0 ∨ (Orient.flink f k).1 a = 1 ∨ (Orient.flink f k).1 a = 2 := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  obtain ⟨i,far,addr⟩ := Orient.wilson_through_address l f hf
  have clock : f.1 a = 1 ∨ f.1 a = 0 := by
    rw [← addr]
    cases far <;> by_cases ia : i.val = a
    all_goals first | (solve | simp [l,step_apply,ia]) | (solve | simp [l,step_apply,Ne.symm ia])
  obtain ⟨h0,h1,h2,h3⟩ := Orient.flink_vals f
  have plus (d : Axis) : (f.1+(step d : Site n)) a = 0 ∨
      (f.1+(step d : Site n)) a = 1 ∨ (f.1+(step d : Site n)) a = 2 := by
    by_cases eq : a=d
    · subst d
      rcases clock with h|h <;> simp [Pi.add_apply,h,step_apply,one_add_one_eq_two]
    · rcases clock with h|h <;> simp [Pi.add_apply,h,step_apply,eq]
  let WClock (x : Per n) := x = 0 ∨ x = 1 ∨ x = 2
  have c (t : Fin 4) : WClock ((Orient.flink f t).1 a) := by
    cases t using Fin.cases
    · unfold WClock
      rw [h0]
      exact clock.elim (fun h => Or.inr (.inl h)) Or.inl
    case succ t =>
      fin_cases t
      · change WClock ((Orient.flink f 1).1 a)
        rw [h1]
        exact plus _
      · change WClock ((Orient.flink f 2).1 a)
        rw [h2]
        exact plus _
      · change WClock ((Orient.flink f 3).1 a)
        rw [h3]
        exact clock.elim (fun h => Or.inr (.inl h)) Or.inl
  exact c k

/-- The grouped staple in the actual pivot action is the grouped
staple in the native global chart. Every original position of the
incident three-slice reads is preserved under translation. -/
theorem native_staple_eq_middle_window (inside : N < n.val)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) :
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let W := stationaryHistoryTorusField w.1.1 (fun i => (w.2 i).1)
    Orient.sq (firstHistoryMiddleWindow j room w) l =
      Orient.sq W (plane a ((j.val+1:ℕ):Per n) e.1,e.2.val) := by
  intro l W
  let t := nativeWindowShift (n := n) a j.val
  have eq : edgeTranslate t l = (plane a ((j.val+1:ℕ):Per n) e.1,e.2.val) := by
    apply Prod.ext
    · funext i
      by_cases h : i = a
      · subst i
        change (plane a 1 e.1+t) a = plane a ((j.val+1:ℕ):Per n) e.1 a
        rw [Pi.add_apply,plane_pos,plane_pos,Nat.cast_succ]
        simp [t,nativeWindowShift,add_comm]
      · let i' : Flat a := ⟨i,h⟩
        change (plane a 1 e.1+t) i' = plane a ((j.val+1:ℕ):Per n) e.1 i'
        rw [Pi.add_apply,plane_row,plane_row]
        have zero : t i' = 0 := by simp [t,nativeWindowShift,h,i']
        rw [zero,add_zero]
    · rfl
  rw [← eq,← native_staple_translate (by omega : 2 ≤ n.val) t]
  unfold Orient.sq
  apply Finset.sum_congr rfl
  intro p hp
  have read (k : Fin 4) :
      Orient.qread (firstHistoryMiddleWindow j room w) p k =
        Orient.qread (Lattice.translate t W) p k := by
    have edge := window_spatial_read_translate inside j room w (Orient.flink p k)
      (middle_incident_read_clock e p hp k)
    unfold Orient.qread
    rw [edge]
  unfold Orient.squat
  simp_rw [read]


/-- Squared norm of the difference of the two signed staple sums.
The sum includes exactly the incident closing words of the pivot,
read in the original native histories. -/
def HeldShellForest.nativeStapleClosingBill {S : Finset (PinnedLink N a n)}
    (F : HeldShellForest S) (t : ℕ) (e : Tile a n) (w : PairedHistory N a n) : ℝ :=
  let b := plane a 0 (F.rootVertex e.1)
  let l : Edge (Site n) := (plane a (t:Per n) e.1,e.2.val)
  let W := stationaryHistoryTorusField w.1.1 (fun i => (w.2 i).1)
  let V := stationaryHistoryTorusField w.1.2 (fun i => (w.2 i).2)
  ‖∑ p ∈ Orient.through l,
    ((Orient.lift (travel W b (F.nativeStapleClosingWalk t e p)) : ℍ[ℝ]) -
      (Orient.lift (travel V b (F.nativeStapleClosingWalk t e p)) : ℍ[ℝ]))‖^2

theorem HeldShellForest.native_staple_closing_bill_bm {S : Finset (PinnedLink N a n)}
    (F : HeldShellForest S) (t : ℕ) (e : Tile a n) :
    BM (F.nativeStapleClosingBill t e) := by
  let b := plane a 0 (F.rootVertex e.1)
  let l : Edge (Site n) := (plane a (t:Per n) e.1,e.2.val)
  let W (z : PairedHistory N a n) := stationaryHistoryTorusField z.1.1 (fun i => (z.2 i).1)
  let V (z : PairedHistory N a n) := stationaryHistoryTorusField z.1.2 (fun i => (z.2 i).2)
  have wc : Continuous W := continuous_stationary_history_torus_field.comp
    (continuous_fst.fst.prodMk (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).fst))
  have vc : Continuous V := continuous_stationary_history_torus_field.comp
    (continuous_fst.snd.prodMk (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).snd))
  let f (z : PairedHistory N a n) := ∑ p ∈ Orient.through l,
    ((Orient.lift (travel (W z) b (F.nativeStapleClosingWalk t e p)) : ℍ[ℝ]) -
      (Orient.lift (travel (V z) b (F.nativeStapleClosingWalk t e p)) : ℍ[ℝ]))
  have lc : Continuous (fun h : SUtwo.El => (Orient.lift h : ℍ[ℝ])) :=
    continuous_subtype_val.comp Orient.lift_cont
  have fc : Continuous f := continuous_finsetSum _ fun p _ =>
    (lc.comp ((continuous_travel _ _).comp wc)).sub (lc.comp ((continuous_travel _ _).comp vc))
  have bc : Continuous (F.nativeStapleClosingBill t e) := fc.norm.pow 2
  obtain ⟨C,hC⟩ := (isCompact_univ.image bc.abs).bddAbove
  exact ⟨bc.measurable,C,fun z => hC ⟨z,Set.mem_univ _,rfl⟩⟩

private theorem mode_lift_eq_from_native_staple (X Y : Config SUtwo n)
    (e f : Edge (Site n)) (eq : Orient.sq X e = Orient.sq Y f) :
    (Orient.lift (wilsonStapleMode X e) : ℍ[ℝ]) = wilsonConditionalStapleCenter Y f := by
  classical
  unfold wilsonStapleMode
  rw [Orient.lift_Φ]
  change wilsonConditionalStapleCenter X e = wilsonConditionalStapleCenter Y f
  unfold wilsonConditionalStapleCenter Orient.cq
  rw [eq]

/-- For a nonweak actual pivot, the phase left by the forest frame
is controlled by the signed closing sum in the global fine history.
The local window used by the native action has the same staple. -/
theorem HeldShellForest.native_pivot_phase_sq_le_closing_bill
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S)
    (inside : N < n.val) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (same : F.rootVertex e.1 = F.rootVertex (forward a e.1 e.2))
    (w : PairedHistory N a n) (good : centeredPivotGood j room e w) :
    let u := F.frame ((joinStationaryShell S).symm w).1
    let c := centeredPivotFrame j room e w
    returnChord ((u e.1)⁻¹*c.2*u (forward a e.1 e.2)) c.1 ^ 2 ≤
      16*F.nativeStapleClosingBill (j.val+1) e w := by
  intro u c
  let t := j.val+1
  let l : Edge (Site n) := (plane a (t:Per n) e.1,e.2.val)
  let x := ((joinStationaryShell S).symm w).1
  let g := F.transport x e.1
  let h := F.transport x (forward a e.1 e.2)
  let W := stationaryHistoryTorusField w.1.1 (fun i => (w.2 i).1)
  let V := stationaryHistoryTorusField w.1.2 (fun i => (w.2 i).2)
  let L := g.2⁻¹*g.1
  let R := h.2⁻¹*h.1
  let d := returnChord (L⁻¹*c.2*R) c.1
  have c₁ : (Orient.lift c.1 : ℍ[ℝ]) = wilsonConditionalStapleCenter W l :=
    mode_lift_eq_from_native_staple _ _ _ _ (native_staple_eq_middle_window inside j room e w)
  have c₂ : (Orient.lift c.2 : ℍ[ℝ]) = wilsonConditionalStapleCenter V l :=
    mode_lift_eq_from_native_staple _ _ _ _ (native_staple_eq_middle_window inside j room e (swapPairedHistory w))
  have conjugate : g.1*(L⁻¹*c.2*R)*h.1⁻¹ = g.2*c.2*h.2⁻¹ := by
    dsimp [L,R]
    group
  have phase : d = returnChord (g.1*c.1*h.1⁻¹) (g.2*c.2*h.2⁻¹) := by
    symm
    rw [← conjugate,returnChord_right,returnChord_left,returnChord_symm]
  have normEq : d =
      ‖(Orient.lift g.1 : ℍ[ℝ])*wilsonConditionalStapleCenter W l*star (Orient.lift h.1 : ℍ[ℝ]) -
        (Orient.lift g.2 : ℍ[ℝ])*wilsonConditionalStapleCenter V l*star (Orient.lift h.2 : ℍ[ℝ])‖ := by
    rw [phase,returnChord,Orient.lift_mul,Orient.lift_mul,Orient.lift_mul,Orient.lift_mul,
      Orient.lift_inv,Orient.lift_inv,c₁,c₂]
  have control := (F.native_staple_closing_sum inside w t e same).2
  change _ * _ ≤ 2*‖_‖ at control
  rw [← normEq] at control
  have card : (1:ℝ) ≤ (Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card := by
    exact_mod_cast (show 1 ≤ (Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card from
      (Orient.through_nonempty _).card_pos)
  have s := good
  unfold centeredPivotGood centeredPivotStrength at s
  dsimp only at s
  rw [native_staple_eq_middle_window inside j room e w,
    native_staple_eq_middle_window inside j room e (swapPairedHistory w)] at s
  change ((Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card:ℝ) ≤
      2*‖Orient.sq W l‖ ∧
    ((Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card:ℝ) ≤ 2*‖Orient.sq V l‖ at s
  have strength : (1/2:ℝ) ≤ min ‖Orient.sq W l‖ ‖Orient.sq V l‖ :=
    le_min (by linarith only [card,s.1]) (by linarith only [card,s.2])
  have d₀ : 0 ≤ d := norm_nonneg _
  have cap := (mul_le_mul_of_nonneg_right strength d₀).trans control
  have fin : d ≤ 4*‖∑ p ∈ Orient.through l,
    ((Orient.lift (travel W (plane a 0 (F.rootVertex e.1)) (F.nativeStapleClosingWalk t e p)) : ℍ[ℝ]) -
      (Orient.lift (travel V (plane a 0 (F.rootVertex e.1)) (F.nativeStapleClosingWalk t e p)) : ℍ[ℝ]))‖ := by
    linarith only [cap]
  change d^2 ≤ _
  exact (pow_le_pow_left₀ d₀ fin 2).trans_eq (by unfold HeldShellForest.nativeStapleClosingBill; ring)


private theorem measurable_return_chord_of_measurable {X : Type*} [MeasurableSpace X]
    {f g : X → SUtwo.El} (fm : Measurable f) (gm : Measurable g) :
    Measurable (fun z => returnChord (f z) (g z)) := by
  let lift (h : SUtwo.El) : ℍ[ℝ] := Orient.lift h
  have ml : Measurable lift := (continuous_subtype_val.comp Orient.lift_cont).measurable
  exact ((ml.comp fm).sub (ml.comp gm)).norm

private theorem return_chord_le_two (u v : SUtwo.El) : returnChord u v ≤ 2 := by
  unfold returnChord
  exact (norm_sub_le _ _).trans_eq (by simp; norm_num)

/-- A closing edge's common-mass loss is controlled by its actual
signed return bill on the full native law. The bound includes the
radial and weak-staple terms and uses the undivided coupling. -/
theorem held_forest_singleton_common_loss_le_native_closing_bill
    (hn : 3 ≤ n.val) {β η : ℝ} (hβ : 1 ≤ β) (hη : 0 < η)
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S) (inside : N < n.val)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (same : F.rootVertex e.1 = F.rootVertex (forward a e.1 e.2)) :
    1-heldFramedMaskCommon β S F.frame {((j.succ,e) : PinnedLink N a n)} ≤
      96*(1+η⁻¹)*β*(∫ w,F.nativeStapleClosingBill (j.val+1) e w
        ∂wilsonStationaryPairPathLaw β N)+
      2*η*(2*max (2*Radial.K) 2)+
      480*(2*max (2*Radial.K) 2+2)*wilsonVacuumLocalThermalConstant a/β := by
  classical
  let β0 := zero_le_one.trans hβ
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let E : Finset (PinnedLink N a n) := {(j.succ,e)}
  let A := heldFramedMaskAction β S F.frame E
  let u (w : PairedHistory N a n) := F.frame ((joinStationaryShell S).symm w).1
  let L (w : PairedHistory N a n) := u w e.1
  let R (w : PairedHistory N a n) := u w (forward a e.1 e.2)
  let c := centeredPivotFrame j room e
  let d (w : PairedHistory N a n) := returnChord ((L w)⁻¹*(c w).2*R w) (c w).1
  let phase := {w : PairedHistory N a n | centeredPivotGood j room e w}.indicator (fun w => (d w)^2)
  have um : Measurable u := F.continuous_frame.measurable.comp
    (measurable_fst.comp (joinStationaryShell S).symm.measurable)
  have Lm : Measurable L := (measurable_pi_apply _).comp um
  have Rm : Measurable R := (measurable_pi_apply _).comp um
  have cm : Measurable c := centered_pivot_frame_measurable j room e
  have dm : Measurable d :=
    measurable_return_chord_of_measurable (((Lm.inv.mul cm.snd).mul Rm)) cm.fst
  have db : BM d := ⟨dm,2,fun w => by
    rw [abs_of_nonneg (show 0 ≤ d w from norm_nonneg _)]
    exact return_chord_le_two _ _⟩
  have Ab : BM A := held_framed_mask_action_bm β0 S F.frame F.continuous_frame.measurable E
  have angle (w : PairedHistory N a n) :
      A w = let p := pinnedHistoryLink w.1 w.2 (j.succ,e)
        historyPivotUpdateAction β j room e w ((L w)⁻¹*p.2*R w) (L w*p.1*(R w)⁻¹) :=
    framed_singleton_contour_eq_pivot_update hn β0 j room e (u w) w
  have ma : Measurable (fun w : PairedHistory N a n => let p := pinnedHistoryLink w.1 w.2 (j.succ,e)
        historyPivotUpdateAction β j room e w ((L w)⁻¹*p.2*R w) (L w*p.1*(R w)⁻¹)) := by
    simp_rw [← angle]
    exact Ab.1
  have hb := framed_pivot_undivided_loss_le_phase hn hβ hη j room e L R
    (fun _ => 1) (BM.const 1) (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ _ _ => rfl) ma db
  simp only [← angle,one_mul,integral_const,probReal_univ,one_smul,mul_one] at hb
  change (∫ w,1-Real.exp (-|A w|) ∂μ) ≤
    (6*(1+η⁻¹)*β)*(∫ w,phase w ∂μ)+2*η*(2*max (2*Radial.K) 2)+
      480*(2*max (2*Radial.K) 2+2)*wilsonVacuumLocalThermalConstant a/β at hb
  have phaseB : Integrable phase μ := by
    have pair : BM (fun w => (d w)^2) := by simpa only [pow_two] using db.mul db
    exact pair.int.indicator (centered_pivot_good_set j room e)
  have paid : (∫ w,phase w ∂μ) ≤ 16*(∫ w,F.nativeStapleClosingBill (j.val+1) e w ∂μ) := by
    have i := integral_mono phaseB
      ((F.native_staple_closing_bill_bm (j.val+1) e).int.const_mul 16)
      (fun w => by
        by_cases good : centeredPivotGood j room e w
        · have eq : phase w = (d w)^2 :=
            Set.indicator_of_mem (show w ∈ {y | centeredPivotGood j room e y} from good) _
          rw [eq]
          exact F.native_pivot_phase_sq_le_closing_bill inside j room e same w good
        · have eq : phase w = 0 :=
            Set.indicator_of_notMem (show w ∉ {y | centeredPivotGood j room e y} from good) _
          rw [eq]
          unfold HeldShellForest.nativeStapleClosingBill
          positivity)
    rwa [integral_const_mul] at i
  have pay : (∫ w,1-Real.exp (-|A w|) ∂μ) ≤
      96*(1+η⁻¹)*β*(∫ w,F.nativeStapleClosingBill (j.val+1) e w ∂μ)+
      2*η*(2*max (2*Radial.K) 2)+
      480*(2*max (2*Radial.K) 2+2)*wilsonVacuumLocalThermalConstant a/β := by
    refine hb.trans ?_
    have t := mul_le_mul_of_nonneg_left paid (show 0 ≤ 6*(1+η⁻¹)*β by positivity)
    linarith only [t]
  have cap : BM (fun w => min 1 (Real.exp (-A w))) := by
    refine ⟨measurable_const.min Ab.1.neg.exp,1,fun w => ?_⟩
    rw [abs_of_nonneg (le_min zero_le_one (Real.exp_nonneg _))]
    exact min_le_left _ _
  have loss : BM (fun w => 1-Real.exp (-|A w|)) := by
    refine ⟨measurable_const.sub Ab.1.abs.neg.exp,1,fun w => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))]
    exact sub_le_self _ (Real.exp_nonneg _)
  have cmp := integral_mono (μ := μ) ((integrable_const (1 : ℝ)).sub cap.int) loss.int
    (fun w => sub_le_sub_left (le_min
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
      (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _)))) _)
  change (∫ w,1-min 1 (Real.exp (-A w)) ∂μ) ≤ _ at cmp
  rw [integral_sub (integrable_const _) cap.int,integral_const,probReal_univ,one_smul] at cmp
  exact cmp.trans pay


/-- The charge for rebuilding the cut is the sum of signed closing
return bills at the actual changed addresses. On each address the
plaquette terms are summed before taking their norm, and the old
common mass is carried without an additional occurrence charge. -/
theorem held_forest_rebuilt_common_loss_le_signed_closings
    (hn : 3 ≤ n.val) {β η : ℝ} (hβ : 1 ≤ β) (hη : 0 < η)
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S) (inside : N < n.val)
    (E G : Finset (PinnedLink N a n))
    (eH : Disjoint E S) (gH : Disjoint G S)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (gf : ∀ e : Tile a n, (0,e) ∉ G)
    (j : {v // v ∈ E ∆ G} → Fin N) (e : {v // v ∈ E ∆ G} → Tile a n)
    (address : ∀ v : {v // v ∈ E ∆ G}, (j v).succ = v.1.1 ∧ e v = v.1.2)
    (room : ∀ v, (j v).val+1 < N)
    (same : ∀ v, F.rootVertex (e v).1 = F.rootVertex (forward a (e v).1 (e v).2)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    heldFramedMaskCommon β S F.frame E-heldFramedMaskCommon β S F.frame G ≤
      96*(1+η⁻¹)*β*(∑ v ∈ (E ∆ G).attach,
        ∫ w,F.nativeStapleClosingBill ((j v).val+1) (e v) w ∂μ)+
      ((E ∆ G).card:ℝ)*(2*η*(2*max (2*Radial.K) 2)+
        480*(2*max (2*Radial.K) 2+2)*wilsonVacuumLocalThermalConstant a/β) := by
  intro μ
  let β0 := zero_le_one.trans hβ
  let Um := F.continuous_frame.measurable
  let Δ := E ∆ G
  have dis : Disjoint Δ S :=
    (Finset.disjoint_union_left.mpr ⟨eH,gH⟩).mono_left Finset.symmDiff_subset_union
  have free (x : Tile a n) : (0,x) ∉ Δ := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun t => ef x t.1) (fun t => gf x t.1)
  have base := (held_framed_mask_common_change β0 S F.frame Um E G eH gH ef gf).trans
    (held_framed_mask_loss_le_sum_singletons β0 S F.frame Um Δ dis free)
  let k := 96*(1+η⁻¹)*β
  let B := 2*η*(2*max (2*Radial.K) 2)+
    480*(2*max (2*Radial.K) 2+2)*wilsonVacuumLocalThermalConstant a/β
  let bill (v : {v // v ∈ Δ}) := ∫ w,F.nativeStapleClosingBill ((j v).val+1) (e v) w ∂μ
  have term (v : {v // v ∈ Δ}) :
      1-heldFramedMaskCommon β S F.frame {v.1} ≤ k*bill v+B := by
    have atv : ((j v).succ,e v) = v.1 :=
      Prod.ext (address v).1 (address v).2
    have q := held_forest_singleton_common_loss_le_native_closing_bill hn hβ hη F inside
      (j v) (room v) (e v) (same v)
    rw [atv] at q
    dsimp only [k,B,bill]
    linarith only [q]
  refine base.trans ?_
  rw [← Finset.sum_attach]
  refine (Finset.sum_le_sum fun v _ => term v).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_attach]


/-- Price the signed closing sum on the original stationary measure
using only the incident returns that still disagree. Receipt cells
carry the original fine time addresses and their multiplicities. -/
theorem HeldShellForest.native_staple_closing_bill_thermal
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S)
    (t : ℕ) (e : Tile a n) (P : Finset (Face (Per n)))
    (sub : P ⊆ Orient.through (plane a (t:Per n) e.1,e.2.val))
    (cells : Face (Per n) → List (Site n × Axis × Axis)) :
    let b := plane a 0 (F.rootVertex e.1)
    let l : Edge (Site n) := (plane a (t:Per n) e.1,e.2.val)
    (∀ p ∈ Orient.through l, p ∉ P → ∀ w : PairedHistory N a n,
      travel (stationaryHistoryTorusField w.1.1 (fun i => (w.2 i).1)) b (F.nativeStapleClosingWalk t e p) =
        travel (stationaryHistoryTorusField w.1.2 (fun i => (w.2 i).2)) b (F.nativeStapleClosingWalk t e p)) →
    (∀ p ∈ P, ∀ f ∈ cells p, (f.1 a).val < N ∧ (f.1 a).val+1 < n.val) →
    (∀ p ∈ P, ∀ U : Config SUtwo n,
      SUtwo.price (travel U b (F.nativeStapleClosingWalk t e p)) ≤
        ((cells p).length:ℝ)*((cells p).map
          (fun f => SUtwo.price (travel U f.1 (square f.2.1 f.2.2)))).sum) →
    β*(∫ w,F.nativeStapleClosingBill t e w ∂wilsonStationaryPairPathLaw β N) ≤
      32*(P.card:ℝ)*wilsonVacuumLocalThermalConstant a*
        (∑ p ∈ P, ((cells p).length:ℝ)^2) := by
  intro b l matched recorded pay
  classical
  let β0 := zero_le_one.trans hβ
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let closing := F.nativeStapleClosingWalk t e
  let price p (w : PairedHistory N a n) := pairedRailLoopPrice (a := a) (N := N) b (closing p) w
  let W (w : PairedHistory N a n) := stationaryHistoryTorusField w.1.1 (fun i => (w.2 i).1)
  let V (w : PairedHistory N a n) := stationaryHistoryTorusField w.1.2 (fun i => (w.2 i).2)
  have Wc : Continuous W := continuous_stationary_history_torus_field.comp
    (continuous_fst.fst.prodMk (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).fst))
  have Vc : Continuous V := continuous_stationary_history_torus_field.comp
    (continuous_fst.snd.prodMk (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).snd))
  have priceB (p) : BM (price p) := by
    have fc : Continuous (price p) :=
      (SUtwo.continuous_price.comp ((continuous_travel _ _).comp Wc)).add
        (SUtwo.continuous_price.comp ((continuous_travel _ _).comp Vc))
    obtain ⟨C,hC⟩ := (isCompact_univ.image fc.abs).bddAbove
    exact ⟨fc.measurable,C,fun w => hC ⟨w,Set.mem_univ _,rfl⟩⟩
  have heat (p) (hp : p ∈ P) : β*(∫ z,price p z ∂μ) ≤
      8*((cells p).length:ℝ)^2*wilsonVacuumLocalThermalConstant a := by
    have one : BM (fun _ : PairedHistory N a n => (1:ℝ)) := BM.const 1
    simpa only [price,pairedRailLoopPrice,pairedHistoryFirst,pairedHistorySecond,one_mul] using
      wilson_stationary_return_thermal_of_receipts hn hβ b (closing p) _ one
        (fun _ => le_rfl) (cells p) (recorded p hp) (pay p hp)
  have pt (w : PairedHistory N a n) :
      F.nativeStapleClosingBill t e w ≤ 4*(P.card:ℝ)*∑ p ∈ P,price p w := by
    let d p := (Orient.lift (travel (W w) b (closing p)) : ℍ[ℝ]) -
      (Orient.lift (travel (V w) b (closing p)) : ℍ[ℝ])
    have only : (∑ p ∈ P,d p) = ∑ p ∈ Orient.through l,d p := by
      apply Finset.sum_subset sub
      intro p hp hpP
      have eq := matched p hp hpP w
      change travel (W w) b (closing p) = travel (V w) b (closing p) at eq
      simp only [d,eq,sub_self]
    change ‖∑ p ∈ Orient.through l,d p‖^2 ≤ _
    rw [← only]
    have b := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le P d) 2
    have cs := sq_sum_le_card_mul_sum_sq (s := P) (f := fun p => ‖d p‖)
    have per (p : Face (Per n)) : ‖d p‖^2 ≤ 4*price p w := by
      exact rail_loop_pair_chord_sq _ _ _ _ rfl rfl
    have paid := Finset.sum_le_sum (s := P) (fun p _ => per p)
    rw [← Finset.mul_sum] at paid
    exact ((b.trans cs).trans (mul_le_mul_of_nonneg_left paid (Nat.cast_nonneg _))).trans_eq (by ring)
  have B := (integrable_finsetSum (μ := μ) P (fun p _ => (priceB p).int)).const_mul (4*(P.card:ℝ))
  have cmp := integral_mono (μ := μ) (F.native_staple_closing_bill_bm t e).int B pt
  change _ ≤ ∫ w,(4*(P.card:ℝ))*∑ p ∈ P,price p w ∂μ at cmp
  rw [integral_const_mul,integral_finsetSum P (fun p _ => (priceB p).int)] at cmp
  have paid := mul_le_mul_of_nonneg_left cmp β0
  rw [show ∀ s : ℝ, β*(4*(P.card:ℝ)*s) = (4*(P.card:ℝ))*(β*s) by intro s; ring,
    Finset.mul_sum P _ β] at paid
  refine paid.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum heat) (by positivity)).trans_eq ?_)
  have eq : (∑ p ∈ P, 8*((cells p).length:ℝ)^2*wilsonVacuumLocalThermalConstant a) =
      (8*wilsonVacuumLocalThermalConstant a)*∑ p ∈ P, ((cells p).length:ℝ)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [eq]
  ring


/-- A nonwinding closing staple has a finite filling in ordinary
Wilson plaquettes. The receipt data are constructed on the exact
ordered word, including the forest route and its temporal rides. -/
theorem HeldShellForest.native_staple_closing_receipts_of_short
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S)
    (inside : N < n.val) (w : PairedHistory N a n) (t : ℕ) (e : Tile a n)
    (same : F.rootVertex e.1 = F.rootVertex (forward a e.1 e.2))
    (p : Face (Per n)) (hp : p ∈ Orient.through (plane a (t:Per n) e.1,e.2.val))
    (short : (F.nativeStapleClosingWalk t e p).length < n.val) :
    let b := plane a 0 (F.rootVertex e.1)
    let word := F.nativeStapleClosingWalk t e p
    ∃ cells : List (Site n × Axis × Axis), cells.length ≤ word.length^2 ∧
      ∀ U : Config SUtwo n, SUtwo.price (travel U b word) ≤
        (cells.length:ℝ)*(cells.map fun f => SUtwo.price (travel U f.1 (square f.2.1 f.2.2))).sum := by
  intro b word
  have closes : stop b word = b := (F.native_staple_closing_sum inside w t e same).1 p hp
  exact rail_local_bridge_receipts b word (short_closed_return_zero_displacement b word closes short)

private theorem HeldShellForest.framed_mask_chord_eq_based_return
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S)
    (E : Finset (PinnedLink N a n)) (v : PinnedLink N a n) (hv : v ∈ E)
    (z : PairedHistory N a n) :
    let x := ((joinStationaryShell S).symm z).1
    let g := F.transport x v.2.1
    let h := F.transport x (forward a v.2.1 v.2.2)
    let V := pinnedHistoryLink z.1 z.2 v
    framedMaskChord S E F.frame v z =
      returnChord (g.1*V.1*h.1⁻¹) (g.2*V.2*h.2⁻¹) := by
  intro x g h V
  let e := v.2
  have rep (u : Thread SUtwo a n) :
      pinnedHistoryLink (repaintPairedHistory u z).1 (repaintPairedHistory u z).2 v =
        (V.1,u e.1*V.2*(u (forward a e.1 e.2))⁻¹) := by
    obtain ⟨k,f⟩ := v
    induction k using Fin.cases <;> rfl
  unfold framedMaskChord pinnedExchangeChord
  rw [if_pos hv,rep]
  change returnChord ((g.2⁻¹*g.1)⁻¹*V.2*((h.2⁻¹*h.1)⁻¹)⁻¹) V.1 = _
  rw [returnChord_symm]
  let f := (g.2⁻¹*g.1)⁻¹*V.2*((h.2⁻¹*h.1)⁻¹)⁻¹
  calc
    returnChord V.1 f = returnChord (g.1*V.1) (g.1*f) := (returnChord_left _ _ _).symm
    _ = returnChord (g.1*V.1*h.1⁻¹) (g.1*f*h.1⁻¹) := (returnChord_right _ _ _).symm
    _ = _ := congrArg (returnChord (g.1*V.1*h.1⁻¹)) (by dsimp [f]; group)

set_option maxHeartbeats 900000 in
/-- A changed link can be charged in the fixed forest's frame.
The two anchor paths share their prefix, so only their two local
tails and the changed edge enter the raw Wilson price. The edited
edge need not be a held link. -/
theorem HeldShellForest.framed_mask_chord_le_local_forest_return
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S) (inside : N < n.val)
    (E : Finset (PinnedLink N a n)) (v : PinnedLink N a n) (hv : v ∈ E)
    (same : F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (P X Y : Walk)
    (source : F.nativeStapleAnchor v.1.val v.2.1 = P++X)
    (target : F.nativeStapleAnchor v.1.val (forward a v.2.1 v.2.2) = P++Y) :
    let b := plane a 0 (F.rootVertex v.2.1)
    let word := X++[posDir v.2.2.val]++reverse Y
    stop (stop b P) word = stop b P ∧
      ∀ z : PairedHistory N a n,
        (framedMaskChord S E F.frame v z)^2 ≤ 4*pairedRailLoopPrice (stop b P) word z := by
  intro b word
  let e := v.2
  let t := v.1.val
  let y := plane a (t:Per n) e.1
  let d := e.2.val
  let l : Edge (Site n) := (y,d)
  have nodes (z : PairedHistory N a n) :=
    (F.native_staple_anchor_reads inside z t e.1).1
  let z₀ : PairedHistory N a n := ((1,1),fun _ => (1,1))
  have start : stop (stop b P) X = y := by
    have h := nodes z₀
    change stop b (F.nativeStapleAnchor t e.1) = y at h
    rwa [source,stop_append] at h
  have finish : stop (stop b P) Y = y+step d := by
    have h := (F.native_staple_anchor_reads inside z₀ t (forward a e.1 e.2)).1
    change stop (plane a 0 (F.rootVertex (forward a e.1 e.2)))
      (F.nativeStapleAnchor t (forward a e.1 e.2)) = _ at h
    rwa [← same,target,stop_append,← Slice.shift] at h
  have meet : stop (stop (stop b P) X) [posDir d] = stop (stop b P) Y := by
    rw [start,finish]
    simp [stop,Step.vec_pos]
  constructor
  · rw [show word = (X++[posDir d])++reverse Y from rfl,stop_append,stop_append,meet,reverse_stop]
  intro z
  let J := HeldShellForest.nativeHistoryLinks z.1 z.2
  let x := ((joinStationaryShell S).symm z).1
  let g := F.transport x e.1
  let h := F.transport x (forward a e.1 e.2)
  let V := pinnedHistoryLink z.1 z.2 v
  have path1 : travel J b (P++X) = g := by
    rw [← source]
    exact (F.native_staple_anchor_reads inside z t e.1).2
  have path2 : travel J b (P++Y) = h := by
    have p := (F.native_staple_anchor_reads inside z t (forward a e.1 e.2)).2
    change travel J (plane a 0 (F.rootVertex (forward a e.1 e.2))) _ = h at p
    rwa [← same,target] at p
  have clock : (y a).val = t := by
    change (plane a (t:Per n) e.1 a).val = t
    rw [Slice.plane_pos,ZMod.val_natCast_of_lt (by have hv' := v.1.isLt; dsimp [t]; omega)]
  have ok : (y a).val < N+1 := clock ▸ v.1.isLt
  have address : wilsonFineHistoryAddress l e.2.property ok = v := by
    apply Prod.ext
    · exact Fin.ext clock
    · change (drop a y,⟨e.2.val,e.2.property⟩) = e
      simp [y]
  have read : travel J (stop (stop b P) X) [posDir d] = V := by
    rw [start]
    simpa only [address,travel,Step.pos_read,mul_one,J,l,V] using
      fine_history_spatial_read z l e.2.property ok
  have chord := F.framed_mask_chord_eq_based_return E v hv z
  rw [chord]
  change returnChord (g.1*V.1*h.1⁻¹) (g.2*V.2*h.2⁻¹)^2 ≤ _
  rw [← path1,← path2,← read]
  simp only [HeldShellForest.travel_pair_components]
  exact rail_loop_pair_chord_sq _ _ _ _
    (rail_local_bridge_price (fun e => (J e).1) b P X [posDir d] Y meet)
    (rail_local_bridge_price (fun e => (J e).2) b P X [posDir d] Y meet)

/-- The local return supplies the thermal charge of the changed
address even when the paired anchor products have long prefixes. -/
theorem HeldShellForest.framed_mask_chord_thermal_of_local_forest_return
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S) (inside : N < n.val)
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (E : Finset (PinnedLink N a n)) (v : PinnedLink N a n) (hv : v ∈ E)
    (same : F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (P X Y : Walk)
    (source : F.nativeStapleAnchor v.1.val v.2.1 = P++X)
    (target : F.nativeStapleAnchor v.1.val (forward a v.2.1 v.2.2) = P++Y)
    (cells : List (Site n × Axis × Axis)) :
    let b := stop (plane a 0 (F.rootVertex v.2.1)) P
    let word := X++[posDir v.2.2.val]++reverse Y
    (∀ i ∈ cells, (i.1 a).val < N ∧ (i.1 a).val+1 < n.val) →
    (∀ G : Config SUtwo n, SUtwo.price (travel G b word) ≤
      (cells.length:ℝ)*(cells.map fun i => SUtwo.price (travel G i.1 (square i.2.1 i.2.2))).sum) →
    β*(∫ z,(framedMaskChord S E F.frame v z)^2 ∂wilsonStationaryPairPathLaw β N) ≤
      32*(cells.length:ℝ)^2*wilsonVacuumLocalThermalConstant a := by
  intro b word recorded pay
  apply framed_mask_chord_thermal_of_return hn hβ S E F.frame F.continuous_frame.measurable
    v b word cells recorded pay
  exact (F.framed_mask_chord_le_local_forest_return inside E v hv same P X Y source target).2

/-- Move between two recorded times within a spatial row. -/
def nativeClockHop (a : Axis) (i j : ℕ) : Walk :=
  if i ≤ j then stapleAnchorRise a (j-i) else reverse (stapleAnchorRise a (i-j))

theorem native_clock_hop_read (z : PairedHistory N a n) (i j : ℕ) (x : Row a n) :
    stop (plane a (i:Per n) x) (nativeClockHop a i j) = plane a (j:Per n) x ∧
    travel (HeldShellForest.nativeHistoryLinks z.1 z.2)
      (plane a (i:Per n) x) (nativeClockHop a i j) = 1 := by
  by_cases h : i ≤ j
  · have p := staple_anchor_rise_native z (i:Per n) x (j-i)
    rw [← Nat.cast_add, Nat.add_sub_of_le h] at p
    simpa only [nativeClockHop,if_pos h] using p
  · have p := staple_anchor_rise_native z (j:Per n) x (i-j)
    rw [← Nat.cast_add,Nat.add_sub_of_le (le_of_not_ge h)] at p
    rw [nativeClockHop,if_neg h,← p.1,reverse_stop,travel_reverse,p.2,inv_one]
    exact ⟨rfl,rfl⟩

private theorem native_clock_hop_length_le (a : Axis) {i j lo hi : ℕ}
    (hi₁ : lo ≤ i) (hi₂ : i ≤ hi) (hj₁ : lo ≤ j) (hj₂ : j ≤ hi) :
    (nativeClockHop a i j).length ≤ hi-lo := by
  unfold nativeClockHop
  split <;> simp only [stapleAnchorRise,List.length_replicate,reverse,List.length_map,List.length_reverse]
  all_goals omega

/-- Read spatial steps at their original times. Only the difference
between successive times is traversed. -/
def nativeDatedWalk (a : Axis) (i j : ℕ) : List (ℕ × Step) → Walk
  | [] => nativeClockHop a i j
  | (t,s)::rest => (nativeClockHop a i t++[s])++nativeDatedWalk a t j rest

/-- Evaluating the recorded spatial itinerary on the physical
history, without inserting any axial transport. -/
def readNativeDatedWalk (z : PairedHistory N a n) (x : Row a n) :
    List (ℕ × Step) → Row a n × WilsonPairedLink
  | [] => (x,1)
  | (t,s)::rest =>
    let g := plane a (t:Per n) x
    let v := readNativeDatedWalk z (drop a (g+s.vec)) rest
    (v.1,s.read (HeldShellForest.nativeHistoryLinks z.1 z.2) g*v.2)

/-- The shorter walk has exactly the same read at every recorded
spatial step and the same terminal spatial row. -/
theorem native_dated_walk_read (z : PairedHistory N a n) (i j : ℕ) (x : Row a n)
    (dates : List (ℕ × Step)) (space : ∀ e ∈ dates, e.2.dir ≠ a) :
    let v := readNativeDatedWalk z x dates
    stop (plane a (i:Per n) x) (nativeDatedWalk a i j dates) = plane a (j:Per n) v.1 ∧
    travel (HeldShellForest.nativeHistoryLinks z.1 z.2)
      (plane a (i:Per n) x) (nativeDatedWalk a i j dates) = v.2 := by
  induction dates generalizing i x with
  | nil => exact native_clock_hop_read z i j x
  | cons e dates ih =>
    rcases e with ⟨t,s⟩
    let b := plane a (t:Per n) x
    let y := drop a (b+s.vec)
    have sr : s.dir ≠ a := space (t,s) List.mem_cons_self
    have vec : (s.vec : Site n) a = 0 := by
      rcases s with ⟨d,pol⟩
      cases pol <;> simp [Step.vec,step_apply,Ne.symm sr]
    have step : b+s.vec = plane a (t:Per n) y := by
      have h := Slice.plane_from a (b+s.vec)
      simpa only [Pi.add_apply,vec,add_zero,b,Slice.plane_pos,y] using h.symm
    have hop := native_clock_hop_read z i t x
    have next := ih t y (fun e h => space e (List.mem_cons_of_mem _ h))
    change stop (plane a (i:Per n) x) _ = _ ∧ travel (HeldShellForest.nativeHistoryLinks z.1 z.2) _ _ = _
    have tail : stop (plane a (i:Per n) x) (nativeClockHop a i t++[s]) =
        plane a (t:Per n) y := by
      rw [stop_append,hop.1]
      simpa only [stop] using step
    have front : travel (HeldShellForest.nativeHistoryLinks z.1 z.2)
        (plane a (i:Per n) x) (nativeClockHop a i t++[s]) =
        s.read (HeldShellForest.nativeHistoryLinks z.1 z.2) b := by
      rw [travel_append,hop.1,hop.2,one_mul,travel,travel,mul_one]
    simp only [nativeDatedWalk,readNativeDatedWalk]
    constructor
    · rw [stop_append,tail]
      exact next.1
    · rw [travel_append,tail,front,next.2]

/-- A fixed-width clock window gives a linear bound on the length
of the shortened return word, independently of its position. -/
theorem native_dated_walk_length_le (a : Axis) {i j lo hi : ℕ}
    (hi₁ : lo ≤ i) (hi₂ : i ≤ hi) (hj₁ : lo ≤ j) (hj₂ : j ≤ hi)
    (dates : List (ℕ × Step))
    (window : ∀ e ∈ dates, lo ≤ e.1 ∧ e.1 ≤ hi) :
    (nativeDatedWalk a i j dates).length ≤ dates.length+(dates.length+1)*(hi-lo) := by
  induction dates generalizing i with
  | nil =>
    simpa [nativeDatedWalk] using native_clock_hop_length_le a hi₁ hi₂ hj₁ hj₂
  | cons e dates ih =>
    obtain ⟨l,r⟩ := window e List.mem_cons_self
    have head := native_clock_hop_length_le a hi₁ hi₂ l r
    have tail := ih l r (fun v hv => window v (List.mem_cons_of_mem _ hv))
    change (nativeDatedWalk a i j (e::dates)).length ≤ (dates.length+1)+(dates.length+2)*(hi-lo)
    simp only [nativeDatedWalk,List.length_append,List.length_cons,List.length_nil,zero_add]
    calc
      _ ≤ hi-lo+1+(dates.length+(dates.length+1)*(hi-lo)) :=
        add_le_add (add_le_add head le_rfl) tail
      _ = _ := by ring

private theorem read_native_dated_walk_append (z : PairedHistory N a n) (x : Row a n)
    (P Q : List (ℕ × Step)) :
    let u := readNativeDatedWalk z x P
    let v := readNativeDatedWalk z u.1 Q
    readNativeDatedWalk z x (P++Q) = (v.1,u.2*v.2) := by
  induction P generalizing x with
  | nil => simp [readNativeDatedWalk]
  | cons e P ih =>
    rcases e with ⟨t,s⟩
    simp only [List.cons_append,readNativeDatedWalk,ih,mul_assoc]

private def nativeResetDatedWalk (a : Axis) (P : List (ℕ × Step)) : Walk :=
  P.flatMap (fun e => nativeDatedWalk a 0 0 [e])

private theorem native_reset_dated_walk_read (z : PairedHistory N a n) (x : Row a n)
    (P : List (ℕ × Step)) (space : ∀ e ∈ P, e.2.dir ≠ a) :
    let v := readNativeDatedWalk z x P
    stop (plane a 0 x) (nativeResetDatedWalk a P) = plane a 0 v.1 ∧
      travel (HeldShellForest.nativeHistoryLinks z.1 z.2)
        (plane a 0 x) (nativeResetDatedWalk a P) = v.2 := by
  induction P generalizing x with
  | nil => simp [readNativeDatedWalk,nativeResetDatedWalk,stop,travel]
  | cons e P ih =>
    let u := readNativeDatedWalk z x [e]
    have first := native_dated_walk_read z 0 0 x [e] (by simpa using space e List.mem_cons_self)
    have next := ih u.1 (fun v hv => space v (List.mem_cons_of_mem _ hv))
    have full := read_native_dated_walk_append z x [e] P
    change readNativeDatedWalk z x (e::P) = _ at full
    rw [full]
    have first_stop : stop (plane a 0 x) (nativeDatedWalk a 0 0 [e]) = plane a 0 u.1 := by
      simpa only [Nat.cast_zero] using first.1
    have first_read : travel (HeldShellForest.nativeHistoryLinks z.1 z.2)
        (plane a 0 x) (nativeDatedWalk a 0 0 [e]) = u.2 := by
      simpa only [Nat.cast_zero] using first.2
    have split : nativeResetDatedWalk a (e::P) =
        nativeDatedWalk a 0 0 [e] ++ nativeResetDatedWalk a P := rfl
    rw [split]
    constructor
    · rw [stop_append,first_stop]
      exact next.1
    · rw [travel_append,first_stop,first_read,next.2]

/-- The chronological tags of the forest's original spatial
occurrences, in its original root-to-row order. -/
def HeldShellForest.datedSpatialPath {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (x : Row a n) : List (ℕ × Step) :=
  if _h : F.depth x = 0 then [] else
    F.datedSpatialPath (F.parent x) ++
      [((F.link x).1.val+1,
        if F.forwardRead x then posDir (F.link x).2.2.val else negDir (F.link x).2.2.val)]
termination_by F.depth x
decreasing_by exact F.parent_lt x _h

theorem HeldShellForest.dated_spatial_path_map {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (x : Row a n) :
    (F.datedSpatialPath x).map Prod.snd = F.spatialPath x := by
  induction k : F.depth x using Nat.strong_induction_on generalizing x with
  | h m ih =>
    rw [HeldShellForest.datedSpatialPath.eq_1 F x,HeldShellForest.spatialPath.eq_1 F x]
    by_cases h : F.depth x = 0
    · simp only [dif_pos h,List.map_nil]
    · simp only [dif_neg h,List.map_append,List.map_cons,List.map_nil]
      rw [ih _ (k ▸ F.parent_lt x h) _ rfl]

private theorem HeldShellForest.dated_spatial_path_nonaxial {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (x : Row a n) (e : ℕ × Step) (on : e ∈ F.datedSpatialPath x) :
    e.2.dir ≠ a := by
  induction k : F.depth x using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases h : F.depth x = 0
    · simp only [HeldShellForest.datedSpatialPath.eq_1 F x,dif_pos h,List.not_mem_nil] at on
    · rw [HeldShellForest.datedSpatialPath.eq_1 F x,dif_neg h,List.mem_append] at on
      rcases on with first|last
      · exact ih _ (k ▸ F.parent_lt x h) _ first rfl
      · obtain rfl := List.mem_singleton.mp last
        cases g : F.forwardRead x <;> simpa [g,negDir,posDir] using (F.link x).2.2.property

private theorem HeldShellForest.native_path_eq_reset_dated
    {R : Finset (PinnedLink N a n)} (F : HeldShellForest R) (x : Row a n) :
    F.nativePath x = nativeResetDatedWalk a (F.datedSpatialPath x) := by
  induction k : F.depth x using Nat.strong_induction_on generalizing x with
  | h m ih =>
    rw [HeldShellForest.nativePath.eq_1 F x,HeldShellForest.datedSpatialPath.eq_1 F x]
    by_cases h : F.depth x = 0
    · rw [dif_pos h,dif_pos h]
      rfl
    · rw [dif_neg h,dif_neg h,ih _ (k ▸ F.parent_lt x h) _ rfl]
      unfold nativeResetDatedWalk
      rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      simp only [nativeDatedWalk,nativeClockHop,if_pos (Nat.zero_le _),Nat.sub_zero,
        if_neg (by omega : ¬ (F.link x).1.val+1 ≤ 0),Nat.zero_sub]
      rfl

/-- The compressed walk follows the selected forest's exact
chronological records. Its endpoint and Wilson transport are those
of the native forest path for every history. -/
theorem HeldShellForest.native_dated_path_read
    {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (z : PairedHistory N a n) (x : Row a n) :
    let b := plane a 0 (F.rootVertex x)
    let P := nativeDatedWalk a 0 0 (F.datedSpatialPath x)
    (stop b P = stop b (F.nativePath x)) ∧
      travel (HeldShellForest.nativeHistoryLinks z.1 z.2) b P =
        travel (HeldShellForest.nativeHistoryLinks z.1 z.2) b (F.nativePath x) := by
  intro b P
  let y := F.rootVertex x
  have spatial := F.dated_spatial_path_nonaxial x
  have core := native_dated_walk_read z 0 0 y (F.datedSpatialPath x) spatial
  have reset := native_reset_dated_walk_read z y (F.datedSpatialPath x) spatial
  simp only [Nat.cast_zero] at core
  rw [F.native_path_eq_reset_dated]
  exact ⟨core.1.trans reset.1.symm,core.2.trans reset.2.symm⟩

theorem HeldShellForest.dated_path_evaluated
    {R : Finset (PinnedLink N a n)} (F : HeldShellForest R) (inside : N < n.val)
    (z : PairedHistory N a n) (x : Row a n) :
    readNativeDatedWalk z (F.rootVertex x) (F.datedSpatialPath x) =
      (x,F.transport ((joinStationaryShell R).symm z).1 x) := by
  let D := F.datedSpatialPath x
  have route := native_dated_walk_read z 0 0 (F.rootVertex x) D (F.dated_spatial_path_nonaxial x)
  simp only [Nat.cast_zero] at route
  have old := F.native_dated_path_read z x
  have read := F.native_staple_anchor_reads inside z 0 x
  simp only [nativeStapleAnchor,stapleAnchorRise,List.replicate_zero,List.append_nil,Nat.cast_zero] at read
  refine Prod.ext ?_ (route.2.symm.trans (old.2.trans read.2))
  have same := route.1.symm.trans (old.1.trans read.1)
  simpa only [Slice.dropped] using congrArg (drop a) same

/-- The anchor of the common recorded prefix, lifted to the time
of the edited link. Its value is fixed by the placed forest. -/
def datedReturnBase (t : ℕ) (root : Row a n) (P : List (ℕ × Step)) : Site n :=
  plane a (t:Per n) (drop a (stop (plane a 0 root) (nativeDatedWalk a 0 0 P)))

/-- Delete the common record prefix and retain the two dated tails
and the edited edge, all at their original times. -/
def datedLinkReturn (v : PinnedLink N a n) (X Y : List (ℕ × Step)) : Walk :=
  (nativeDatedWalk a v.1.val v.1.val X++[posDir v.2.2.val])++
    reverse (nativeDatedWalk a v.1.val v.1.val Y)

set_option maxHeartbeats 1600000 in
/-- The shortened word closes and pays the complete changed-link
chord on the native Wilson history. Only the original recorded
tails enter the return. -/
theorem HeldShellForest.framed_mask_chord_le_dated_return
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S) (inside : N < n.val)
    (E : Finset (PinnedLink N a n)) (v : PinnedLink N a n) (hv : v ∈ E)
    (same : F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (P X Y : List (ℕ × Step))
    (source : F.datedSpatialPath v.2.1 = P++X)
    (target : F.datedSpatialPath (forward a v.2.1 v.2.2) = P++Y) :
    let b := datedReturnBase v.1.val (F.rootVertex v.2.1) P
    let word := datedLinkReturn v X Y
    stop b word = b ∧
      ∀ z : PairedHistory N a n, (framedMaskChord S E F.frame v z)^2 ≤
        4*pairedRailLoopPrice b word z := by
  intro b word
  let e := v.2
  let t := v.1.val
  let root := F.rootVertex e.1
  let row := drop a (stop (plane a 0 root) (nativeDatedWalk a 0 0 P))
  let A := nativeDatedWalk a t t X
  let B := nativeDatedWalk a t t Y
  let y := plane a (t:Per n) e.1
  let y' := plane a (t:Per n) (forward a e.1 e.2)
  let move := [posDir e.2.val]
  let l : Edge (Site n) := (y,e.2.val)
  have hP (f : ℕ × Step) (hf : f ∈ P) : f.2.dir ≠ a :=
    F.dated_spatial_path_nonaxial e.1 f (source.symm ▸ List.mem_append_left _ hf)
  have hX (f : ℕ × Step) (hf : f ∈ X) : f.2.dir ≠ a :=
    F.dated_spatial_path_nonaxial e.1 f (source.symm ▸ List.mem_append_right _ hf)
  have hY (f : ℕ × Step) (hf : f ∈ Y) : f.2.dir ≠ a :=
    F.dated_spatial_path_nonaxial _ f (target.symm ▸ List.mem_append_right _ hf)
  have prefixRow (z : PairedHistory N a n) : (readNativeDatedWalk z root P).1 = row := by
    have p := (native_dated_walk_read z 0 0 root P hP).1
    simp only [Nat.cast_zero] at p
    exact (by simpa only [Slice.dropped,row] using (congrArg (drop a) p).symm)
  have data (z : PairedHistory N a n) :
      let J := HeldShellForest.nativeHistoryLinks z.1 z.2
      let x := ((joinStationaryShell S).symm z).1
      let u := (readNativeDatedWalk z root P).2
      (stop b A = y ∧ u*travel J b A = F.transport x e.1) ∧
        (stop b B = y' ∧ u*travel J b B = F.transport x (forward a e.1 e.2)) := by
    intro J x u
    have xread := native_dated_walk_read z t t row X hX
    have yread := native_dated_walk_read z t t row Y hY
    have xwhole := F.dated_path_evaluated inside z e.1
    have ywhole := F.dated_path_evaluated inside z (forward a e.1 e.2)
    have appendX := read_native_dated_walk_append z root P X
    have appendY := read_native_dated_walk_append z root P Y
    dsimp only at appendX appendY
    rw [prefixRow z] at appendX appendY
    rw [source,appendX] at xwhole
    rw [← same,target,appendY] at ywhole
    exact ⟨⟨xread.1.trans (congrArg (fun p : Row a n × WilsonPairedLink =>
      plane a (t:Per n) p.1) xwhole), congrArg (u*·) xread.2 |>.trans (congrArg Prod.snd xwhole)⟩,
      ⟨yread.1.trans (congrArg (fun p : Row a n × WilsonPairedLink =>
      plane a (t:Per n) p.1) ywhole), congrArg (u*·) yread.2 |>.trans (congrArg Prod.snd ywhole)⟩⟩
  let dummy : PairedHistory N a n := ((1,1),fun _ => (1,1))
  have meet : stop b (A++move) = stop b B := by
    rw [stop_append,(data dummy).1.1,(data dummy).2.1]
    simp [move,y,y',stop,Step.vec_pos]
  constructor
  · change stop b ((A++move)++reverse B) = b
    rw [stop_append,meet,reverse_stop]
  intro z
  let J := HeldShellForest.nativeHistoryLinks z.1 z.2
  let V := pinnedHistoryLink z.1 z.2 v
  let U := (readNativeDatedWalk z root P).2
  let R := travel J b A
  let T := travel J b B
  have clock : (y a).val = t := by
    rw [show y a = (t:Per n) from Slice.plane_pos _ _ _,
      ZMod.val_natCast_of_lt (by have hv' := v.1.isLt; dsimp [t]; omega)]
  have ok : (y a).val < N+1 := clock ▸ v.1.isLt
  have addr : wilsonFineHistoryAddress l e.2.property ok = v :=
    Prod.ext (Fin.ext clock) (by change (drop a y,⟨e.2.val,e.2.property⟩) = e; simp [y])
  have read : travel J (stop b A) move = V := by
    rw [(data z).1.1]
    simpa only [move,addr,travel,Step.pos_read,mul_one,J,l,V] using
      fine_history_spatial_read z l e.2.property ok
  have eq : travel J b word = R*V*T⁻¹ := by
    change travel J b ((A++move)++reverse B) = _
    rw [travel_append,meet,travel_reverse,travel_append,read]
  have chord := F.framed_mask_chord_eq_based_return E v hv z
  dsimp only at chord
  rw [chord,← (data z).1.2,← (data z).2.2]
  change returnChord ((U*R).1*V.1*(U*T).1⁻¹) ((U*R).2*V.2*(U*T).2⁻¹)^2 ≤ _
  have price₁ : SUtwo.price ((U*R).1*V.1*(U*T).1⁻¹) =
      SUtwo.price (travel (fun e => (J e).1) b word) := by
    have first : (travel J b word).1 = travel (fun e => (J e).1) b word :=
      congrArg Prod.fst (HeldShellForest.travel_pair_components J b word)
    rw [← first]
    rw [eq]
    change SUtwo.price ((U.1*R.1)*V.1*(U.1*T.1)⁻¹) = SUtwo.price (R.1*V.1*T.1⁻¹)
    rw [show (U.1*R.1)*V.1*(U.1*T.1)⁻¹ = U.1*(R.1*V.1*T.1⁻¹)*U.1⁻¹ by group,
      SUtwo.price_conj]
  have price₂ : SUtwo.price ((U*R).2*V.2*(U*T).2⁻¹) =
      SUtwo.price (travel (fun e => (J e).2) b word) := by
    have second : (travel J b word).2 = travel (fun e => (J e).2) b word :=
      congrArg Prod.snd (HeldShellForest.travel_pair_components J b word)
    rw [← second]
    rw [eq]
    change SUtwo.price ((U.2*R.2)*V.2*(U.2*T.2)⁻¹) = SUtwo.price (R.2*V.2*T.2⁻¹)
    rw [show (U.2*R.2)*V.2*(U.2*T.2)⁻¹ = U.2*(R.2*V.2*T.2⁻¹)*U.2⁻¹ by group,
      SUtwo.price_conj]
  exact rail_loop_pair_chord_sq _ _ _ _ price₁ price₂

theorem dated_link_return_length_le (v : PinnedLink N a n) (X Y : List (ℕ × Step)) {lo hi : ℕ}
    (t₁ : lo ≤ v.1.val) (t₂ : v.1.val ≤ hi)
    (wx : ∀ q ∈ X, lo ≤ q.1 ∧ q.1 ≤ hi) (wy : ∀ q ∈ Y, lo ≤ q.1 ∧ q.1 ≤ hi) :
    (datedLinkReturn v X Y).length ≤
      X.length+Y.length+1+(X.length+Y.length+2)*(hi-lo) := by
  have dx := native_dated_walk_length_le a t₁ t₂ t₁ t₂ X wx
  have dy := native_dated_walk_length_le a t₁ t₂ t₁ t₂ Y wy
  simp only [datedLinkReturn,List.length_append,List.length_cons,List.length_nil,zero_add,
    reverse,List.length_reverse,List.length_map]
  calc
    _ ≤ X.length+(X.length+1)*(hi-lo)+1+(Y.length+(Y.length+1)*(hi-lo)) :=
      add_le_add (add_le_add dx le_rfl) dy
    _ = _ := by ring

/-- A staple closes through the same two tails as its link. Keep
the complementary plaquette arc at its actual native address. -/
def datedStapleReturn (v : PinnedLink N a n) (X Y : List (ℕ × Step))
    (p : Face (Per n)) : Walk :=
  stapleClosingWalk (plane a (v.1.val:Per n) v.2.1,v.2.2.val)
    (nativeDatedWalk a v.1.val v.1.val X) (nativeDatedWalk a v.1.val v.1.val Y) p

theorem dated_staple_return_length (v : PinnedLink N a n) (X Y : List (ℕ × Step))
    (p : Face (Per n)) :
    (datedStapleReturn v X Y p).length = (datedLinkReturn v X Y).length+2 := by
  simp only [datedStapleReturn,stapleClosingWalk,datedLinkReturn,List.length_append,
    List.length_singleton,reverse,List.length_reverse,List.length_map,Orient.complementary_face_arc_length]
  omega

set_option maxHeartbeats 1300000 in
/-- Cancelling the common dated prefix shortens every incident
closing walk. The two original signed staple reads are conjugates
of the shortened reads in their respective sheets. -/
theorem HeldShellForest.native_staple_closing_trim_dated_prefix
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S) (inside : N < n.val)
    (v : PinnedLink N a n)
    (same : F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (P X Y : List (ℕ × Step))
    (source : F.datedSpatialPath v.2.1 = P++X)
    (target : F.datedSpatialPath (forward a v.2.1 v.2.2) = P++Y)
    (p : Face (Per n)) (hp : p ∈ Orient.through (plane a (v.1.val:Per n) v.2.1,v.2.2.val)) :
    let root := F.rootVertex v.2.1
    let base := datedReturnBase v.1.val root P
    let b := plane a 0 root
    let word := datedStapleReturn v X Y p
    stop base word = base ∧
      ∀ z : PairedHistory N a n,
        let J := HeldShellForest.nativeHistoryLinks z.1 z.2
        let u := (readNativeDatedWalk z root P).2
        travel J b (F.nativeStapleClosingWalk v.1.val v.2 p) = u*(travel J base word)*u⁻¹ := by
  intro root base b word
  let τ := v.1.val
  let e := v.2
  let row := drop a (stop b (nativeDatedWalk a 0 0 P))
  let l : Edge (Site n) := (plane a (τ:Per n) e.1,e.2.val)
  let A := nativeDatedWalk a τ τ X
  let B := nativeDatedWalk a τ τ Y
  let C := Orient.complementaryFaceArc p (Orient.pos l p)
  have pNonaxial (q : ℕ × Step) (hq : q ∈ P) : q.2.dir ≠ a :=
    F.dated_spatial_path_nonaxial e.1 q (source.symm ▸ List.mem_append_left _ hq)
  have xNonaxial (q : ℕ × Step) (hq : q ∈ X) : q.2.dir ≠ a :=
    F.dated_spatial_path_nonaxial e.1 q (source.symm ▸ List.mem_append_right _ hq)
  have yNonaxial (q : ℕ × Step) (hq : q ∈ Y) : q.2.dir ≠ a :=
    F.dated_spatial_path_nonaxial _ q (target.symm ▸ List.mem_append_right _ hq)
  have routes (z : PairedHistory N a n) :
      let J := HeldShellForest.nativeHistoryLinks z.1 z.2
      let u := (readNativeDatedWalk z root P).2
      (stop base A = l.1 ∧ travel J b (F.nativeStapleAnchor τ e.1) = u*travel J base A) ∧
      (stop base B = l.1+step l.2 ∧
        travel J b (F.nativeStapleAnchor τ (forward a e.1 e.2)) = u*travel J base B) := by
    intro J u
    have prefixRead := (native_dated_walk_read z 0 0 root P pNonaxial).1
    simp only [Nat.cast_zero] at prefixRead
    have prefixRow : (readNativeDatedWalk z root P).1 = row := by
      simpa only [Slice.dropped,row] using (congrArg (drop a) prefixRead).symm
    have xread := native_dated_walk_read z τ τ row X xNonaxial
    have yread := native_dated_walk_read z τ τ row Y yNonaxial
    have xwhole := F.dated_path_evaluated inside z e.1
    have ywhole := F.dated_path_evaluated inside z (forward a e.1 e.2)
    have appendX := read_native_dated_walk_append z root P X
    have appendY := read_native_dated_walk_append z root P Y
    dsimp only at appendX appendY
    rw [prefixRow] at appendX appendY
    rw [source,appendX] at xwhole
    rw [← same,target,appendY] at ywhole
    have readX := F.native_staple_anchor_reads inside z τ e.1
    have readY := F.native_staple_anchor_reads inside z τ (forward a e.1 e.2)
    dsimp only at readX readY
    rw [← same] at readY
    refine ⟨⟨xread.1.trans (congrArg (fun q : Row a n × WilsonPairedLink =>
      plane a (τ:Per n) q.1) xwhole),readX.2.trans ?_⟩,⟨?_,readY.2.trans ?_⟩⟩
    · exact (congrArg Prod.snd xwhole).symm.trans (congrArg (u*·) xread.2.symm)
    · exact yread.1.trans ((congrArg (fun q : Row a n × WilsonPairedLink =>
        plane a (τ:Per n) q.1) ywhole).trans (Slice.shift a (τ:Per n) e.1 (p := e.2)).symm)
    · exact (congrArg Prod.snd ywhole).symm.trans (congrArg (u*·) yread.2.symm)
  have arc : stop l.1 C = l.1+step l.2 := by
    have h := (Orient.complementary_face_arc_read p (Orient.pos l p) (1 : Config SUtwo n)).1
    rw [Orient.pos_spec l p hp] at h
    exact h
  let dummy : PairedHistory N a n := ((1,1),fun _ => (1,1))
  have meet : stop base (A++C) = stop base B := by rw [stop_append,(routes dummy).1.1,arc,(routes dummy).2.1]
  refine ⟨?_,fun z => ?_⟩
  · change stop base ((A++C)++reverse B) = base
    rw [stop_append,meet,reverse_stop]
  · let J := HeldShellForest.nativeHistoryLinks z.1 z.2
    let u := (readNativeDatedWalk z root P).2
    let D := F.nativeStapleAnchor τ e.1
    let E := F.nativeStapleAnchor τ (forward a e.1 e.2)
    have start := (F.native_staple_anchor_reads inside z τ e.1).1
    have finish := (F.native_staple_anchor_reads inside z τ (forward a e.1 e.2)).1
    rw [← same] at finish
    have oldMeet : stop b (D++C) = stop b E := by
      rw [stop_append,start,show plane a (τ:Per n) e.1 = l.1 from rfl,arc,finish]
      exact Slice.shift a (τ:Per n) e.1 (p := e.2)
    have unfoldRead (c : Site n) (x y : Walk) (endp : stop c (x++C) = stop c y) :
        travel J c ((x++C)++reverse y) = travel J c x*travel J (stop c x) C*(travel J c y)⁻¹ := by
      rw [travel_append,endp,travel_reverse,travel_append]
    change travel J b ((D++C)++reverse E) = u*travel J base ((A++C)++reverse B)*u⁻¹
    rw [unfoldRead b D E oldMeet,unfoldRead base A B meet,
      (routes z).1.2,(routes z).2.2,start,(routes z).1.1]
    change (u*travel J base A)*travel J l.1 C*(u*travel J base B)⁻¹ =
      u*(travel J base A*travel J l.1 C*(travel J base B)⁻¹)*u⁻¹
    group

private theorem signed_axis_displacement_abs_le_length (w : Walk) (d : Axis) :
    |signedAxisDisplacement w d| ≤ (w.length:ℤ) := by
  have p := List.count_le_length (a := posDir d) (l := w)
  have q := List.count_le_length (a := negDir d) (l := w)
  unfold signedAxisDisplacement
  rw [abs_le]
  omega

set_option maxHeartbeats 900000 in
/-- Fill a short recorded return with ordinary Wilson plaquettes.
The sorting procedure keeps every receipt prefix inside the same
length bound. A two-tick margin pays for the lower corner of a
signed plaquette. -/
theorem short_recorded_return_receipts (b : Site n) (w : Walk) (closes : stop b w = b)
    (inside : N < n.val) (past : w.length+2 ≤ (b a).val) (future : (b a).val+w.length < N) :
    ∃ cells : List (Site n × Axis × Axis), cells.length ≤ w.length^2 ∧
      (∀ f ∈ cells, (f.1 a).val < N ∧ (f.1 a).val+1 < n.val) ∧
      (∀ U : Config SUtwo n, SUtwo.price (travel U b w) ≤
        (cells.length:ℝ)*(cells.map fun f => SUtwo.price (travel U f.1 (square f.2.1 f.2.2))).sum) := by
  obtain ⟨C,len,span,price⟩ := signed_return_filling_squared_budget_located (R := Per n) w
  let f (c : Walk × Step × Step) : Site n × Axis × Axis :=
    (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2,c.2.1.dir,c.2.2.dir)
  let cells := C.map f
  refine ⟨cells,by simpa only [cells,List.length_map] using len,?_,?_⟩
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    rcases c with ⟨P,d,e⟩
    let lower (u : Step) : ℤ := if u.neg ∧ u.dir = a then 1 else 0
    have bounds (u : Step) : 0 ≤ lower u ∧ lower u ≤ 1 := by
      unfold lower
      split <;> norm_num
    have adjust (u : Step) :
        (if u.neg then step u.dir else (0:Site n)) a = (lower u:Per n) := by
      by_cases hd : u.dir = a
      · cases hx : u.neg <;> simp [lower,hx,hd,step_apply]
      · cases hx : u.neg <;> simp [lower,hx,hd,Ne.symm hd,step_apply]
    let j : ℤ := ((b a).val:ℤ)+signedAxisDisplacement P a-lower d-lower e
    have cast : (f (P,d,e)).1 a = (j:Per n) := by
      change (signedPlaquetteCorner (stop b P) d e) a = _
      rw [signedPlaquetteCorner,Pi.sub_apply,Pi.sub_apply,adjust,adjust,signed_stop_coordinate]
      simp [j]
    have q := signed_axis_displacement_abs_le_length P a
    have plen : P.length ≤ w.length := span (P,d,e) hc
    obtain ⟨dl,dh⟩ := bounds d
    obtain ⟨el,eh⟩ := bounds e
    obtain ⟨pmin,pmax⟩ := abs_le.mp q
    have j0 : 0 ≤ j := by dsimp [j]; omega
    have jf : j < N := by dsimp [j]; omega
    have val : (((f (P,d,e)).1 a).val:ℤ) = j := by
      rw [cast,ZMod.val_intCast,Int.emod_eq_of_lt j0 (by omega)]
    omega
  · intro U
    have zero := short_closed_return_zero_displacement b w closes (by omega)
    have h := price U b
    rw [signed_return_normal_word_empty_of_zero_displacement w zero,travel,return_chord_identity_sq] at h
    simp only [cells,List.length_map,List.map_map,Function.comp_def,f]
    linarith only [h]

/-- A recorded clock window on the two original tails pays the
changed address at full coupling, with a uniform fourth-power
bound in the compressed return length. -/
theorem HeldShellForest.framed_mask_chord_thermal_of_dated_return
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S)
    (inside : N < n.val) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (E : Finset (PinnedLink N a n)) (v : PinnedLink N a n) (hv : v ∈ E)
    (same : F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (P X Y : List (ℕ × Step))
    (source : F.datedSpatialPath v.2.1 = P++X)
    (target : F.datedSpatialPath (forward a v.2.1 v.2.2) = P++Y)
    (K : ℕ) (short : (datedLinkReturn v X Y).length ≤ K)
    (past : K+2 ≤ v.1.val) (future : v.1.val+K < N) :
    β*(∫ z,(framedMaskChord S E F.frame v z)^2 ∂wilsonStationaryPairPathLaw β N) ≤
      32*(K:ℝ)^4*wilsonVacuumLocalThermalConstant a := by
  let b := datedReturnBase v.1.val (F.rootVertex v.2.1) P
  let w := datedLinkReturn v X Y
  have base : (b a).val = v.1.val := by
    unfold b datedReturnBase
    rw [Slice.plane_pos,ZMod.val_natCast_of_lt (by have h := v.1.isLt; omega)]
  obtain ⟨closes,price⟩ := F.framed_mask_chord_le_dated_return inside E v hv same P X Y source target
  obtain ⟨cells,len,recorded,pay⟩ := short_recorded_return_receipts b w closes inside
    (by rw [base]; exact (Nat.add_le_add_right short _).trans past)
    (by rw [base]; exact (Nat.add_le_add_left short _).trans_lt future)
  have raw := framed_mask_chord_thermal_of_return hn hβ S E F.frame F.continuous_frame.measurable
    v b w cells recorded pay price
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have l : (cells.length:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast len.trans (Nat.pow_le_pow_left short 2)
  have cmp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) cells.length) l 2
  exact raw.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cmp (by norm_num)) C0).trans_eq (by ring))

set_option maxHeartbeats 1600000 in
/-- Pay the complete staple from the short dated return. The long
common prefix stays in the physical frame while its conjugation
drops out of the plaquette prices used to pay the signed sum. -/
theorem HeldShellForest.native_staple_closing_bill_thermal_of_dated_return
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S)
    (inside : N < n.val) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (v : PinnedLink N a n)
    (same : F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2))
    (P X Y : List (ℕ × Step)) (source : F.datedSpatialPath v.2.1 = P++X)
    (target : F.datedSpatialPath (forward a v.2.1 v.2.2) = P++Y)
    (K : ℕ) (short : (datedLinkReturn v X Y).length ≤ K)
    (past : K+4 ≤ v.1.val) (future : v.1.val+(K+2) < N) :
    β*(∫ z,F.nativeStapleClosingBill v.1.val v.2 z ∂wilsonStationaryPairPathLaw β N) ≤
      1152*((K+2:ℕ):ℝ)^4*wilsonVacuumLocalThermalConstant a := by
  classical
  let τ := v.1.val
  let e := v.2
  let l : Edge (Site n) := (plane a (τ:Per n) e.1,e.2.val)
  let I := Orient.through l
  let root := F.rootVertex e.1
  let b := plane a 0 root
  let b' := datedReturnBase τ root P
  let word := datedStapleReturn v X Y
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  let W (z : PairedHistory N a n) := stationaryHistoryTorusField z.1.1 (fun i => (z.2 i).1)
  let V (z : PairedHistory N a n) := stationaryHistoryTorusField z.1.2 (fun i => (z.2 i).2)
  let price (p : Face (Per n)) (z : PairedHistory N a n) := pairedRailLoopPrice b' (word p) z
  have wc : Continuous W := continuous_stationary_history_torus_field.comp
    (continuous_fst.fst.prodMk (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).fst))
  have vc : Continuous V := continuous_stationary_history_torus_field.comp
    (continuous_fst.snd.prodMk (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).snd))
  have priceB (p) : BM (price p) := by
    have cont : Continuous (price p) :=
      (SUtwo.continuous_price.comp ((continuous_travel _ _).comp wc)).add
        (SUtwo.continuous_price.comp ((continuous_travel _ _).comp vc))
    obtain ⟨M,hM⟩ := (isCompact_univ.image cont.abs).bddAbove
    exact ⟨cont.measurable,M,fun z => hM ⟨z,Set.mem_univ _,rfl⟩⟩
  have full (p : Face (Per n)) (hp : p ∈ I) :=
    F.native_staple_closing_trim_dated_prefix inside v same P X Y source target p hp
  have six : (I.card:ℝ) ≤ 6 := by exact_mod_cast Orient.wilson_through_card_six l
  have control (z : PairedHistory N a n) :
      F.nativeStapleClosingBill τ e z ≤ 24*∑ p ∈ I,price p z := by
    let d (p) := (Orient.lift (travel (W z) b (F.nativeStapleClosingWalk τ e p)) : ℍ[ℝ]) -
      (Orient.lift (travel (V z) b (F.nativeStapleClosingWalk τ e p)) : ℍ[ℝ])
    have eqPrice (p : Face (Per n)) (hp : p ∈ I) :
        SUtwo.price (travel (W z) b (F.nativeStapleClosingWalk τ e p)) = SUtwo.price (travel (W z) b' (word p)) ∧
        SUtwo.price (travel (V z) b (F.nativeStapleClosingWalk τ e p)) = SUtwo.price (travel (V z) b' (word p)) := by
      let J := HeldShellForest.nativeHistoryLinks z.1 z.2
      let u := (readNativeDatedWalk z root P).2
      have h := (full p hp).2 z
      change travel J b (F.nativeStapleClosingWalk τ e p) = u*travel J b' (word p)*u⁻¹ at h
      have one := congrArg Prod.fst h
      have two := congrArg Prod.snd h
      rw [HeldShellForest.travel_pair_components,HeldShellForest.travel_pair_components] at one two
      change travel (W z) b (F.nativeStapleClosingWalk τ e p) =
        u.1*travel (W z) b' (word p)*u.1⁻¹ at one
      change travel (V z) b (F.nativeStapleClosingWalk τ e p) =
        u.2*travel (V z) b' (word p)*u.2⁻¹ at two
      exact ⟨by rw [one,SUtwo.price_conj],by rw [two,SUtwo.price_conj]⟩
    have localBill (p : Face (Per n)) (hp : p ∈ I) : ‖d p‖^2 ≤ 4*price p z := by
      obtain ⟨f₁,f₂⟩ := eqPrice p hp
      exact rail_loop_pair_chord_sq _ _ _ _ f₁ f₂
    change ‖∑ p ∈ I,d p‖^2 ≤ _
    have sum := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I d) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := I) (f := fun p => ‖d p‖))
    have each := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum localBill) (Nat.cast_nonneg I.card))
    rw [← Finset.mul_sum] at each
    have nonneg (p : Face (Per n)) : 0 ≤ price p z :=
      add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1
    have bound := mul_le_mul_of_nonneg_right six (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
      (Finset.sum_nonneg (s := I) fun p _ => nonneg p))
    exact (sum.trans (each.trans bound)).trans_eq (by ring)
  have heat (p : Face (Per n)) (hp : p ∈ I) :
      β*(∫ z,price p z ∂μ) ≤ 8*((K+2:ℕ):ℝ)^4*wilsonVacuumLocalThermalConstant a := by
    have clock : (b' a).val = τ := by
      unfold b' datedReturnBase
      rw [Slice.plane_pos,ZMod.val_natCast_of_lt (by have h := v.1.isLt; dsimp [τ]; omega)]
    have lengthBound : (word p).length ≤ K+2 := by
      unfold word
      rw [dated_staple_return_length]
      exact Nat.add_le_add_right short _
    obtain ⟨cells,cap,record,pay⟩ := short_recorded_return_receipts b' (word p) (full p hp).1 inside
      (by rw [clock]; omega) (by rw [clock]; omega)
    have bill := wilson_stationary_return_thermal_of_receipts (N := N) hn hβ b' (word p) (fun _ => 1)
      (BM.const 1) (fun _ => le_rfl) cells record pay
    have c : (cells.length:ℝ) ≤ ((K+2:ℕ):ℝ)^2 := by exact_mod_cast cap.trans (Nat.pow_le_pow_left lengthBound 2)
    have c0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
      unfold wilsonVacuumLocalThermalConstant
      exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    have bill' : β*(∫ z,price p z ∂μ) ≤ 8*(cells.length:ℝ)^2*wilsonVacuumLocalThermalConstant a := by
      simpa only [price,pairedRailLoopPrice,pairedHistoryFirst,pairedHistorySecond,one_mul] using bill
    refine bill'.trans ?_
    calc
        _ ≤ (8*(((K+2:ℕ):ℝ)^2)^2)*wilsonVacuumLocalThermalConstant a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) c 2) (by norm_num)) c0
        _ = _ := by ring
  have B := (integrable_finsetSum (μ := μ) I (fun p _ => (priceB p).int)).const_mul (24:ℝ)
  have main := mul_le_mul_of_nonneg_left
    (integral_mono (μ := μ) (F.native_staple_closing_bill_bm τ e).int B control) (zero_le_one.trans hβ)
  change _ ≤ β*(∫ z,24*(∑ p ∈ I,price p z) ∂μ) at main
  rw [integral_const_mul,integral_finsetSum I (fun p _ => (priceB p).int),
    show ∀ u : ℝ, β*(24*u) = 24*(β*u) by intro u; ring,Finset.mul_sum I _ β] at main
  refine main.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum heat) (by norm_num : (0:ℝ) ≤ 24)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have local0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right six (by positivity)) (by norm_num : (0:ℝ) ≤ 24)).trans_eq (by ring)

end

end Foundations.Substitutions.WilsonTick
