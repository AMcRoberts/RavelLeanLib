import Foundations.Substitutions.WilsonTick.FieldContinuumReferenceAction

/-! Bilateral vertex frames on the placed Wilson cut.

The frame is transported through actual recorded return words with
their axial insertions retained. At a mixed spatial plaquette the
only frame insertions are at changes of sheet in its ordered boundary.
The repaint can be selected using held data under the original
stationary reference measure. -/


namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin Orient
open scoped Quaternion BigOperators ENNReal
noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- The two endpoint increments are ordered around the original
temporal face. The same central estimate as for spatial cut corners
applies to these two noncommuting insertions. -/
theorem two_sided_temporal_price_central_no_commute (δ₁ δ₂ X Y : SUtwo.El) :
    SUtwo.price (δ₁ * X * δ₂ * Y⁻¹) + SUtwo.price (δ₁⁻¹ * X * δ₂⁻¹ * Y⁻¹) -
      2 * SUtwo.price (X * Y⁻¹) ≤
      (‖(Orient.lift δ₁ : ℍ[ℝ]) - 1‖ + ‖(Orient.lift δ₂ : ℍ[ℝ]) - 1‖)^2 := by
  have h := ordered_four_corner_symmetric_price_le 1 X Y⁻¹ 1 δ₁ δ₂ 1 1
  simp only [one_mul,mul_one,inv_one,Orient.lift_one,sub_self,norm_zero,add_zero] at h
  exact (le_abs_self _).trans h

/-- Two successive vertex frames can use different phase axes at the
two ends of a link. Within each column the neighboring phases commute,
and the symmetric temporal price costs only squared frame increments. -/
theorem temporal_repaint_paired_price_le_jump
    (X Y : Leaf SUtwo a n) (u v : Thread SUtwo a n) (e : Tile a n)
    (sameAxis : ∀ x, Commute (u x) (v x)) :
    SUtwo.price (connect a (repaint a X u) (repaint a Y v) 1 e) +
      SUtwo.price (connect a (repaint a X u⁻¹) (repaint a Y v⁻¹) 1 e) -
      2*SUtwo.price (connect a X Y 1 e) ≤
      (returnChord (u e.1) (v e.1)+
        returnChord (u (forward a e.1 e.2)) (v (forward a e.1 e.2)))^2 := by
  let x := e.1
  let y := forward a e.1 e.2
  let d₁ := (v x)⁻¹*u x
  let d₂ := (u y)⁻¹*v y
  have plus : SUtwo.price (connect a (repaint a X u) (repaint a Y v) 1 e) =
      SUtwo.price (d₁ * X e * d₂ * (Y e)⁻¹) := by
    have h := SUtwo.price_conj (v x) (d₁ * X e * d₂ * (Y e)⁻¹)
    rw [← h]
    congr 1
    simp only [connect,Pi.one_apply,mul_one,inv_one]
    change u x * X e * (u y)⁻¹ * (v x * Y e * (v y)⁻¹)⁻¹ =
      v x * (d₁ * X e * d₂ * (Y e)⁻¹) * (v x)⁻¹
    unfold d₁ d₂
    group
  have d₁inv : d₁⁻¹ = v x*(u x)⁻¹ := by
    unfold d₁
    rw [mul_inv_rev,inv_inv]
    exact (sameAxis x).inv_left.eq
  have d₂inv : d₂⁻¹ = u y*(v y)⁻¹ := by
    unfold d₂
    rw [mul_inv_rev,inv_inv]
    exact (sameAxis y).symm.inv_left.eq
  have minus : SUtwo.price (connect a (repaint a X u⁻¹) (repaint a Y v⁻¹) 1 e) =
      SUtwo.price (d₁⁻¹ * X e * d₂⁻¹ * (Y e)⁻¹) := by
    rw [d₁inv,d₂inv]
    have h := SUtwo.price_conj (v x)⁻¹ (v x*(u x)⁻¹ * X e * (u y*(v y)⁻¹) * (Y e)⁻¹)
    rw [← h]
    congr 1
    simp only [connect,Pi.one_apply,mul_one,inv_one,repaint,Pi.inv_apply,inv_inv]
    change (u x)⁻¹ * X e * u y * ((v x)⁻¹ * Y e * v y)⁻¹ =
      (v x)⁻¹ * (v x*(u x)⁻¹ * X e * (u y*(v y)⁻¹) * (Y e)⁻¹) * v x
    group
  have jump (p q : SUtwo.El) :
      ‖(Orient.lift (p⁻¹*q) : ℍ[ℝ])-1‖ = returnChord p q := by
    rw [show (1:ℍ[ℝ]) = (Orient.lift (p⁻¹*p) : ℍ[ℝ]) by simp [Orient.lift_one],
      Orient.lift_mul,Orient.lift_mul,← mul_sub,norm_mul,Orient.lift_norm,one_mul]
    unfold returnChord
    exact norm_sub_rev _ _
  rw [plus,minus]
  simp only [connect,Pi.one_apply,mul_one,inv_one]
  have b := two_sided_temporal_price_central_no_commute d₁ d₂ (X e) (Y e)
  rw [show ‖(Orient.lift d₁ : ℍ[ℝ])-1‖ = returnChord (u x) (v x) by
        rw [jump (v x) (u x),returnChord_symm],
      show ‖(Orient.lift d₂ : ℍ[ℝ])-1‖ = returnChord (u y) (v y) from jump (u y) (v y)] at b
  exact b

/-- Bilateral time-dependent gauge repainting has no spatial action.
Pairing the direct and inverse repaint cancels the linear temporal
cost on the actual stationary Wilson plaquettes. -/
theorem temporal_frame_symmetric_action_le_jump {β : ℝ} (hβ : 0 ≤ β)
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n)
    (sameAxis : ∀ j : Fin N, ∀ x : Row a n, Commute (u j.castSucc x) (u j.succ x)) :
    temporalFrameAction β u z + temporalFrameAction β (fun j => (u j)⁻¹) z ≤
      temporalFrameJumpEnergy β u := by
  let X (j : Fin (N+1)) := (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j).2
  have pay (j : Fin N) :
      transition a (repaint a (X j.castSucc) (u j.castSucc)) (repaint a (X j.succ) (u j.succ)) 1 +
        transition a (repaint a (X j.castSucc) (u j.castSucc)⁻¹) (repaint a (X j.succ) (u j.succ)⁻¹) 1 -
        2*transition a (X j.castSucc) (X j.succ) 1 ≤
      ∑ e : Tile a n, (temporalFrameJump u j e)^2 := by
    unfold transition
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun e _ =>
      temporal_repaint_paired_price_le_jump (X j.castSucc) (X j.succ) (u j.castSucc) (u j.succ) e (sameAxis j)
  have bill := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N)))
    (fun j _ => mul_le_mul_of_nonneg_left (pay j) hβ)
  unfold temporalFrameAction temporalFrameJumpEnergy
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at bill ⊢
  dsimp only [X] at bill
  linarith only [bill]


/-- The two endpoints of any held spatial link see that link in
their incident set. Taking the earliest such layer keeps the
vertex repaint equal to identity on the entire source support. -/
def rampIncidentTiles (x : Row a n) : Finset (Tile a n) := by
  classical
  exact Finset.univ.filter fun e => x = e.1 ∨ x = forward a e.1 e.2

private theorem ramp_incident_tiles_nonempty (x : Row a n) :
    (rampIncidentTiles x).Nonempty := by
  classical
  let d : Flat a := ⟨a+1,by fin_cases a <;> decide⟩
  exact ⟨(x,d),Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩⟩

private theorem ramp_incident_tile_membership (e : Tile a n) :
    e ∈ rampIncidentTiles e.1 ∧ e ∈ rampIncidentTiles (forward a e.1 e.2) := by
  classical
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr rfl⟩⟩

def pinnedVertexRampDepth (S : Finset (PinnedLink N a n)) (L : ℕ)
    (t : Fin (N+1)) (x : Row a n) : ℕ :=
  ((rampIncidentTiles x).image fun e => pinnedRampDepth S (2*L) (t,e)).min'
    ((ramp_incident_tiles_nonempty x).image _)

theorem pinned_vertex_ramp_depth_le (S : Finset (PinnedLink N a n)) (L : ℕ)
    (t : Fin (N+1)) (x : Row a n) {e : Tile a n} (he : e ∈ rampIncidentTiles x) :
    pinnedVertexRampDepth S L t x ≤ pinnedRampDepth S (2*L) (t,e) := by
  unfold pinnedVertexRampDepth
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)

theorem pinned_vertex_ramp_depth_occurs (S : Finset (PinnedLink N a n)) (L : ℕ)
    (t : Fin (N+1)) (x : Row a n) :
    ∃ e ∈ rampIncidentTiles x, pinnedRampDepth S (2*L) (t,e) = pinnedVertexRampDepth S L t x := by
  unfold pinnedVertexRampDepth
  apply Finset.mem_image.mp
  exact Finset.min'_mem _ _

def pinnedVertexRampHeight (S : Finset (PinnedLink N a n)) (L : ℕ)
    (t : Fin (N+1)) (x : Row a n) : ℕ :=
  let d := pinnedVertexRampDepth S L t x
  min d (2*L-d)

theorem pinned_vertex_ramp_height_zero_on_core
    (S : Finset (PinnedLink N a n)) (L : ℕ) {t : Fin (N+1)} {e : Tile a n}
    (he : (t,e) ∈ S) :
    pinnedVertexRampHeight S L t e.1 = 0 ∧
      pinnedVertexRampHeight S L t (forward a e.1 e.2) = 0 := by
  obtain ⟨p,q⟩ := ramp_incident_tile_membership e
  have du : pinnedRampDepth S (2*L) (t,e) = 0 := by
    exact Nat.eq_zero_of_le_zero ((pinned_ramp_depth_le_iff S (Nat.zero_le _) (t,e)).mpr he)
  have h (x : Row a n) (hx : e ∈ rampIncidentTiles x) : pinnedVertexRampHeight S L t x = 0 := by
    have m := pinned_vertex_ramp_depth_le S L t x hx
    rw [du] at m
    simp [pinnedVertexRampHeight,Nat.eq_zero_of_le_zero m]
  exact ⟨h _ p,h _ q⟩

theorem pinned_vertex_ramp_height_zero_off_collar
    (S : Finset (PinnedLink N a n)) (L : ℕ) (t : Fin (N+1)) (x : Row a n)
    (outside : ∀ e : Tile a n, (t,e) ∉ pinnedContourLayers S (2*L)) :
    pinnedVertexRampHeight S L t x = 0 := by
  obtain ⟨e,_,eq⟩ := pinned_vertex_ramp_depth_occurs S L t x
  unfold pinnedVertexRampHeight
  rw [← eq]
  exact pinned_ramp_height_zero_off_collar S L (outside e)

theorem pinned_vertex_ramp_height_temporal_step
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L) (j : Fin N) (x : Row a n) :
    |(pinnedVertexRampHeight S L j.castSucc x:ℝ)/(L:ℝ) -
      (pinnedVertexRampHeight S L j.succ x:ℝ)/(L:ℝ)| ≤ 1/(L:ℝ) := by
  obtain ⟨e,he,eq⟩ := pinned_vertex_ramp_depth_occurs S L j.castSucc x
  obtain ⟨f,hf,fq⟩ := pinned_vertex_ramp_depth_occurs S L j.succ x
  have ea := pinned_vertex_ramp_depth_le S L j.succ x he
  have b := pinned_vertex_ramp_depth_le S L j.castSucc x hf
  have step (g : Tile a n) :
      pinnedRampDepth S (2*L) (j.succ,g) ≤ pinnedRampDepth S (2*L) (j.castSucc,g)+1 ∧
      pinnedRampDepth S (2*L) (j.castSucc,g) ≤ pinnedRampDepth S (2*L) (j.succ,g)+1 := by
    let i : PinnedInteraction N a n := .inr (j,.inl g)
    have h₁ : (j.castSucc,g) ∈ pinnedInteractionSupport i := by simp [i,pinnedInteractionSupport]
    have h₂ : (j.succ,g) ∈ pinnedInteractionSupport i := by simp [i,pinnedInteractionSupport]
    exact ⟨pinned_ramp_depth_step S (2*L) i h₁ h₂,pinned_ramp_depth_step S (2*L) i h₂ h₁⟩
  have ad := ea.trans (step e).1
  have bd := b.trans (step f).2
  rw [eq] at ad
  rw [fq] at bd
  have ha : pinnedVertexRampHeight S L j.castSucc x ≤ pinnedVertexRampHeight S L j.succ x+1 := by
    dsimp only [pinnedVertexRampHeight]
    omega
  have hb : pinnedVertexRampHeight S L j.succ x ≤ pinnedVertexRampHeight S L j.castSucc x+1 := by
    dsimp only [pinnedVertexRampHeight]
    omega
  have ha' : (pinnedVertexRampHeight S L j.castSucc x:ℝ) ≤ (pinnedVertexRampHeight S L j.succ x:ℝ)+1 := by exact_mod_cast ha
  have hb' : (pinnedVertexRampHeight S L j.succ x:ℝ) ≤ (pinnedVertexRampHeight S L j.castSucc x:ℝ)+1 := by exact_mod_cast hb
  have pos : (0:ℝ)<L := Nat.cast_pos.mpr L0
  rw [← sub_div,abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [hb'],by linarith only [ha']⟩) pos.le

def pinnedVertexRampFraction (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (t : Fin (N+1)) (x : Row a n) : Set.Icc (0 : ℝ) 1 := by
  have cap : pinnedVertexRampHeight S L t x ≤ L := by
    dsimp only [pinnedVertexRampHeight]
    omega
  have den : 0 < (L:ℝ) := Nat.cast_pos.mpr L0
  exact ⟨(pinnedVertexRampHeight S L t x:ℝ)/L,by
    refine ⟨div_nonneg (Nat.cast_nonneg _) den.le,(div_le_iff₀ den).mpr ?_⟩
    simpa only [one_mul] using (show (pinnedVertexRampHeight S L t x:ℝ) ≤ L by exact_mod_cast cap)⟩

/-- A bilateral repaint using the true vertex arrival clock.
Each vertex remains on its own fixed phase axis at all times. -/
def pinnedVertexRampGauge (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : Row a n → SUtwo.El) (close : ∀ x, ‖(Orient.lift (g x) : ℍ[ℝ])-1‖ ≤ 1/2)
    (t : Fin (N+1)) (x : Row a n) : SUtwo.El :=
  chordRotation (g x) (close x) (pinnedVertexRampFraction S L0 t x)
    (pinnedVertexRampFraction S L0 t x).2

theorem pinned_vertex_ramp_gauge_one_of_height (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : Row a n → SUtwo.El) (close : ∀ x, ‖(Orient.lift (g x) : ℍ[ℝ])-1‖ ≤ 1/2)
    (t : Fin (N+1)) (x : Row a n) (zero : pinnedVertexRampHeight S L t x = 0) :
    pinnedVertexRampGauge S L0 g close t x = 1 := by
  unfold pinnedVertexRampGauge pinnedVertexRampFraction
  simp only [zero,Nat.cast_zero,zero_div]
  exact chord_rotation_zero _ _ _

theorem pinned_vertex_ramp_gauge_increment
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : Row a n → SUtwo.El) (close : ∀ x, ‖(Orient.lift (g x) : ℍ[ℝ])-1‖ ≤ 1/2)
    (j : Fin N) (x : Row a n) :
    returnChord (pinnedVertexRampGauge S L0 g close j.castSucc x)
      (pinnedVertexRampGauge S L0 g close j.succ x) ≤
        4*(1/(L:ℝ))*‖(Orient.lift (g x) : ℍ[ℝ])-1‖ := by
  let s := pinnedVertexRampFraction S L0 j.castSucc x
  let t := pinnedVertexRampFraction S L0 j.succ x
  have h : |(s:ℝ) - (t:ℝ)| ≤ 1/(L:ℝ) := pinned_vertex_ramp_height_temporal_step S L0 j x
  have e : returnChord (pinnedVertexRampGauge S L0 g close j.castSucc x)
      (pinnedVertexRampGauge S L0 g close j.succ x) ≤
        4 * (|(s:ℝ)-(t:ℝ)| * ‖(Orient.lift (g x) : ℍ[ℝ])-1‖) :=
    chord_rotation_increment (g x) (close x) s.2 t.2
  exact e.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by norm_num))

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped BigOperators Quaternion ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- The recorded slice frame, viewed at the actual fine vertices. -/
def temporalFrameVertexGauge (u : Fin (N+1) → Thread SUtwo a n)
    (x : Site n) : WilsonPairedLink :=
  if h : (x a).val < N+1 then (1,u ⟨(x a).val,h⟩ (drop a x)) else 1

/-- After moving both histories to the same vertex gauge, the only
remaining frame insertions lie on physical axial steps. -/
def temporalFrameAxialTransport (u : Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory N a n) (e : Edge (Site n)) : WilsonPairedLink :=
  if e.2 = a then
    (temporalFrameVertexGauge u e.1)⁻¹ * temporalFrameVertexGauge u (e.1+step a)
  else HeldShellForest.nativeHistoryLinks z.1 z.2 e

/-- Exact return-word comparison after bilateral repainting of the
second sheet. The spatial factors cancel in the common vertex frame.
This retains the order and multiplicity of actual axial insertions. -/
theorem temporal_frame_repaint_travel (u : Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory N a n) (b : Site n) (w : Walk)
    (record : ∀ l ∈ returnReadLinks b w, l.2 ≠ a → (l.1 a).val < N+1) :
    let z' := temporalFrameRepaint u z
    let g := temporalFrameVertexGauge u
    travel (HeldShellForest.nativeHistoryLinks z'.1 z'.2) b w =
      g b * travel (temporalFrameAxialTransport u z) b w * (g (stop b w))⁻¹ := by
  intro z' g
  rw [← travel_gauge g (temporalFrameAxialTransport u z)]
  apply return_travel_eq_of_agree_links
  rintro ⟨x,d⟩ hmem
  by_cases ax : d = a
  · subst d
    rw [fine_history_time_read]
    simp only [Lattice.gauge,temporalFrameAxialTransport,if_true]
    change (1:WilsonPairedLink) = g x * ((g x)⁻¹*g (x+step a)) * (g (x+step a))⁻¹
    group
  · have time := record (x,d) hmem ax
    have sameTime : ((x+step d : Site n) a) = x a := by
      change x a + step d a = _
      simp [step_apply, Ne.symm ax]
    have dropStep : drop a (x+step d) = forward a (drop a x) ⟨d,ax⟩ := by
      calc
        _ = drop a (plane a (x a) (drop a x)+step d) := by rw [plane_from]
        _ = _ := by rw [Slice.shift (p := ⟨d,ax⟩),dropped]
    rw [fine_history_spatial_read z' (x,d) ax time]
    change pinnedHistoryLink z'.1 z'.2 (wilsonFineHistoryAddress (x,d) ax time) =
      g x * (if d = a then (g x)⁻¹*g (x+step a) else HeldShellForest.nativeHistoryLinks z.1 z.2 (x,d)) *
        (g (x+step d))⁻¹
    rw [if_neg ax,fine_history_spatial_read z (x,d) ax time]
    have repaint_link (v : PinnedLink N a n) : pinnedHistoryLink z'.1 z'.2 v =
        ((pinnedHistoryLink z.1 z.2 v).1,
          u v.1 v.2.1*(pinnedHistoryLink z.1 z.2 v).2*(u v.1 (forward a v.2.1 v.2.2))⁻¹) := by
      rcases v with ⟨s,e⟩
      unfold pinnedHistoryLink
      change ((Fin.cons (α := fun _ => WilsonSlicePair a n) (temporalFrameRepaint u z).1
        (temporalFrameRepaint u z).2 s).1 e,(Fin.cons (α := fun _ => WilsonSlicePair a n)
          (temporalFrameRepaint u z).1 (temporalFrameRepaint u z).2 s).2 e) = _
      rw [temporal_frame_repaint_at_slice]
      rfl
    rw [repaint_link]
    dsimp only [g,temporalFrameVertexGauge]
    simp only [dif_pos time,sameTime,dropStep,wilsonFineHistoryAddress]
    apply Prod.ext <;> simp

/-- A word metric in the actual record. Each signed occurrence
is charged once even when the same physical address is revisited. -/
theorem return_travel_chord_le_occurrences
    (U V : Links (Per n) SUtwo.El) (b : Site n) (w : Walk) :
    returnChord (travel U b w) (travel V b w) ≤
      ((returnReadLinks b w).map (fun e => returnChord (U e) (V e))).sum := by
  have inv (x y : SUtwo.El) : returnChord x⁻¹ y⁻¹ = returnChord x y := by
    unfold returnChord
    rw [Orient.lift_inv,Orient.lift_inv,← star_sub,norm_star]
  induction w generalizing b with
  | nil =>
    simp [travel,returnReadLinks,returnChord]
  | cons s w ih =>
    have head : returnChord (s.read U b) (s.read V b) = returnChord (U (s.used b)) (V (s.used b)) := by
      unfold Step.read
      cases h : s.neg <;> simp [inv]
    let x := s.read U b
    let y := s.read V b
    let p := travel U (b+s.vec) w
    let q := travel V (b+s.vec) w
    have tri := returnChord_triangle (x*p) (y*p) (y*q)
    rw [returnChord_right,returnChord_left] at tri
    change returnChord (x*p) (y*q) ≤ _
    simp only [returnReadLinks,List.map_cons,List.sum_cons]
    exact tri.trans (add_le_add head.le (ih _))

private theorem return_travel_projection {G H : Type*} [Group G] [Group H]
    (p : G →* H) (U : Links (Per n) G) (b : Site n) (w : Walk) :
    p (travel U b w) = travel (fun e => p (U e)) b w := by
  induction w generalizing b with
  | nil => exact map_one p
  | cons s w ih =>
    rw [travel,travel,map_mul,ih]
    unfold Step.read
    cases h : s.neg <;> simp

/-- A repaint's effect on an actual return is controlled by its
recorded axial increments after moving both reads to one endpoint
frame. Spatial link costs disappear before applying the inequality. -/
theorem temporal_frame_repaint_return_chord_le_axial
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n)
    (b : Site n) (w : Walk)
    (record : ∀ l ∈ returnReadLinks b w, l.2 ≠ a → (l.1 a).val < N+1) :
    let g := temporalFrameVertexGauge u
    let z' := temporalFrameRepaint u z
    let V := HeldShellForest.nativeHistoryLinks z.1 z.2
    let W := HeldShellForest.nativeHistoryLinks z'.1 z'.2
    returnChord ((g b).2⁻¹ * (travel W b w).2 * (g (stop b w)).2) (travel V b w).2 ≤
      ((returnReadLinks b w).map fun e =>
        if e.2 = a then returnChord (g e.1).2 (g (e.1+step a)).2 else 0).sum := by
  intro g z' V W
  let U := temporalFrameAxialTransport u z
  have exactWord := congrArg Prod.snd (temporal_frame_repaint_travel u z b w record)
  change (travel W b w).2 = (g b).2*(travel U b w).2*((g (stop b w)).2)⁻¹ at exactWord
  rw [exactWord]
  have cancel : ((g b).2)⁻¹ * ((g b).2 * (travel U b w).2 * ((g (stop b w)).2)⁻¹) *
      (g (stop b w)).2 = (travel U b w).2 := by group
  rw [cancel]
  let proj : WilsonPairedLink →* SUtwo.El := MonoidHom.snd _ _
  change returnChord (proj (travel U b w)) (proj (travel V b w)) ≤ _
  rw [return_travel_projection proj,return_travel_projection proj]
  refine (return_travel_chord_le_occurrences _ _ b w).trans_eq ?_
  congr 1
  apply List.map_congr_left
  intro e he
  by_cases ax : e.2 = a
  · rcases e with ⟨x,d⟩
    change d = a at ax
    subst d
    have native : (V (x,a)).2 = 1 := by
      unfold V
      rw [fine_history_time_read]
      rfl
    have s : (U (x,a)).2 = (g x).2⁻¹ * (g (x+step a)).2 := by
      simp only [U,temporalFrameAxialTransport,if_true]
      rfl
    change returnChord (U (x,a)).2 (V (x,a)).2 = _
    rw [s,native,if_pos rfl]
    have chord := returnChord_left (g x).2 ((g x).2⁻¹ * (g (x+step a)).2) 1
    rw [← mul_assoc,mul_inv_cancel,mul_one,one_mul,returnChord_symm ((g (x+step a)).2)] at chord
    exact chord.symm
  · simp [U,V,temporalFrameAxialTransport,ax,returnChord]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped Quaternion

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- At a corner of a mixed plaquette the incident links each supply
their own sheet's vertex frame. -/
def cutLinkFrame (C : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (u v : Thread SUtwo a n) (e : Tile a n) (x : Row a n) : SUtwo.El :=
  if (t,e) ∈ C then u x else v x

/-- This is identity when consecutive members of the ordered face use
the same sheet, even if the two sheets have unrelated frames. -/
def cutCornerConnector (C : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (u v : Thread SUtwo a n) (incoming outgoing : Tile a n) (x : Row a n) : SUtwo.El :=
  (cutLinkFrame C t u v incoming x)⁻¹ * cutLinkFrame C t u v outgoing x

theorem cut_corner_connector_one_of_same_sheet
    (C : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (u v : Thread SUtwo a n) (e g : Tile a n) (x : Row a n)
    (same : (t,e) ∈ C ↔ (t,g) ∈ C) :
    cutCornerConnector C t u v e g x = 1 := by
  by_cases h : (t,e) ∈ C
  · simp [cutCornerConnector,cutLinkFrame,h,same.mp h]
  · simp [cutCornerConnector,cutLinkFrame,h,mt same.mpr h]

private theorem cut_coloured_repaint_at (C : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (u v : Thread SUtwo a n) (X Y : Leaf SUtwo a n) (e : Tile a n) :
    cutColouredLeaf C t (repaint a X u) (repaint a Y v) e =
      cutLinkFrame C t u v e e.1 * cutColouredLeaf C t X Y e *
        (cutLinkFrame C t u v e (forward a e.1 e.2))⁻¹ := by
  by_cases h : (t,e) ∈ C <;> simp [cutColouredLeaf,cutLinkFrame,repaint,h]

/-- The actual spatial mixed plaquette after preparing its two
sheets in separate frames. Common members cancel at every corner.
Only the four literal changes of sheet can insert frame connectors.
The final corner is retained, including for interleaved cuts. -/
theorem cut_coloured_plaquette_price_connectors
    (C : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (u v : Thread SUtwo a n) (X Y : Leaf SUtwo a n) (f : SmallFace a n) :
    let x := f.1
    let b := f.2.val.1
    let c := f.2.val.2
    let e₀ : Tile a n := (x,b)
    let e₁ : Tile a n := (forward a x b,c)
    let e₂ : Tile a n := (forward a x c,b)
    let e₃ : Tile a n := (x,c)
    let K := cutCornerConnector C t u v
    let Z := cutColouredLeaf C t X Y
    SUtwo.price (smallLoop a (cutColouredLeaf C t (repaint a X u) (repaint a Y v)) f) =
      SUtwo.price (Z e₀ * K e₀ e₁ (forward a x b) *
        Z e₁ * K e₁ e₂ (forward a (forward a x b) c) *
        (Z e₂)⁻¹ * K e₂ e₃ (forward a x c) * (Z e₃)⁻¹ * K e₃ e₀ x) := by
  rcases f with ⟨x,⟨⟨b,c⟩,hbc⟩⟩
  dsimp only
  have corner : forward a (forward a x c) b = forward a (forward a x b) c := by
    unfold forward
    abel
  simp only [smallLoop,cut_coloured_repaint_at,corner,cutCornerConnector]
  let g := cutLinkFrame C t u v (x,b) x
  rw [← SUtwo.price_conj g⁻¹]
  congr 1
  dsimp only [g]
  group

private theorem return_chord_mul_bound (x₁ x₂ y₁ y₂ : SUtwo.El) :
    returnChord (x₁*x₂) (y₁*y₂) ≤ returnChord x₁ y₁+returnChord x₂ y₂ := by
  have q := returnChord_triangle (x₁*x₂) (y₁*x₂) (y₁*y₂)
  rwa [returnChord_right,returnChord_left] at q

private theorem return_chord_insert (x d : SUtwo.El) :
    returnChord (x*d) x = returnChord d 1 := by
  have e := returnChord_left x d 1
  simpa only [mul_one] using e

/-- Undivided plaquette price changes only at the exact color
switches. The bound contains no link-length or whole-collar sum. -/
theorem cut_coloured_plaquette_price_change_le
    (C : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (u v : Thread SUtwo a n) (X Y : Leaf SUtwo a n) (f : SmallFace a n) :
    let x := f.1
    let b := f.2.val.1
    let c := f.2.val.2
    let e₀ : Tile a n := (x,b)
    let e₁ : Tile a n := (forward a x b,c)
    let e₂ : Tile a n := (forward a x c,b)
    let e₃ : Tile a n := (x,c)
    let K := cutCornerConnector C t u v
    |SUtwo.price (smallLoop a (cutColouredLeaf C t (repaint a X u) (repaint a Y v)) f) -
      SUtwo.price (smallLoop a (cutColouredLeaf C t X Y) f)| ≤
      returnChord (K e₀ e₁ (forward a x b)) 1 +
      returnChord (K e₁ e₂ (forward a (forward a x b) c)) 1 +
      returnChord (K e₂ e₃ (forward a x c)) 1 +
      returnChord (K e₃ e₀ x) 1 := by
  rw [cut_coloured_plaquette_price_connectors]
  let Z := cutColouredLeaf C t X Y
  let x := f.1
  let b := f.2.val.1
  let c := f.2.val.2
  let e₀ : Tile a n := (x,b)
  let e₁ : Tile a n := (forward a x b,c)
  let e₂ : Tile a n := (forward a x c,b)
  let e₃ : Tile a n := (x,c)
  let K := cutCornerConnector C t u v
  let d₀ := K e₀ e₁ (forward a x b)
  let d₁ := K e₁ e₂ (forward a (forward a x b) c)
  let d₂ := K e₂ e₃ (forward a x c)
  let d₃ := K e₃ e₀ x
  let A₀ := Z e₀
  let A₁ := Z e₁
  let A₂ := (Z e₂)⁻¹
  let A₃ := (Z e₃)⁻¹
  change |SUtwo.price (A₀*d₀*A₁*d₁*A₂*d₂*A₃*d₃) - SUtwo.price (A₀*A₁*A₂*A₃)| ≤ _
  refine (price_difference_le_lift_chord _ _).trans ?_
  change returnChord (A₀*d₀*A₁*d₁*A₂*d₂*A₃*d₃) (A₀*A₁*A₂*A₃) ≤
    returnChord d₀ 1+returnChord d₁ 1+returnChord d₂ 1+returnChord d₃ 1

  calc
    _ = returnChord ((A₀*d₀)*(A₁*d₁)*(A₂*d₂)*(A₃*d₃)) (A₀*A₁*A₂*A₃) := by simp only [mul_assoc]
    _ ≤ returnChord ((A₀*d₀)*(A₁*d₁)*(A₂*d₂)) (A₀*A₁*A₂) + returnChord (A₃*d₃) A₃ :=
      return_chord_mul_bound _ _ _ _
    _ ≤ _ := by
      have p := return_chord_mul_bound ((A₀*d₀)*(A₁*d₁)) (A₂*d₂) (A₀*A₁) A₂
      have q := return_chord_mul_bound (A₀*d₀) (A₁*d₁) A₀ A₁
      simp only [return_chord_insert] at p q ⊢
      linarith only [p,q]

/-- The price of the ordered corner changes on a cut plaquette. -/
def cutPlaquetteCornerCost
    (C : Finset (PinnedLink N a n)) (t : Fin (N+1)) (u v : Thread SUtwo a n)
    (f : SmallFace a n) : ℝ :=
  let x := f.1
  let b := f.2.val.1
  let c := f.2.val.2
  let e₀ : Tile a n := (x,b)
  let e₁ : Tile a n := (forward a x b,c)
  let e₂ : Tile a n := (forward a x c,b)
  let e₃ : Tile a n := (x,c)
  let K := cutCornerConnector C t u v
  returnChord (K e₀ e₁ (forward a x b)) 1 +
    returnChord (K e₁ e₂ (forward a (forward a x b) c)) 1 +
    returnChord (K e₂ e₃ (forward a x c)) 1 +
    returnChord (K e₃ e₀ x) 1

/-- On the two actual mixed plaquettes created by a sheet swap,
the change in the signed price is charged only at color switches.
The two pure plaquette prices cancel identically. -/
theorem spatial_mixed_price_repaint_le_corners
    (C : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (u v : Thread SUtwo a n) (X Y : Leaf SUtwo a n) (f : SmallFace a n) :
    |spatialMixedPrice C t f (repaint a X u) (repaint a Y v) - spatialMixedPrice C t f X Y| ≤
      cutPlaquetteCornerCost C t v u f + cutPlaquetteCornerCost C t u v f := by
  have pure (g : Thread SUtwo a n) (Z : Leaf SUtwo a n) :
      SUtwo.price (smallLoop a (repaint a Z g) f) = SUtwo.price (smallLoop a Z f) := by
    rcases f with ⟨x,⟨⟨b,c⟩,hbc⟩⟩
    have comm : forward a (forward a x b) c = forward a (forward a x c) b := by
      unfold forward
      abel
    rw [show smallLoop a (repaint a Z g) (x,⟨(b,c),hbc⟩) =
      g x * smallLoop a Z (x,⟨(b,c),hbc⟩) * (g x)⁻¹ by
        simp [smallLoop,repaint,comm,mul_assoc], SUtwo.price_conj]
  let diff (A B : Leaf SUtwo a n) (p q : Thread SUtwo a n) :=
    SUtwo.price (smallLoop a (cutColouredLeaf C t (repaint a A p) (repaint a B q)) f) -
        SUtwo.price (smallLoop a (cutColouredLeaf C t A B) f)
  have eq : spatialMixedPrice C t f (repaint a X u) (repaint a Y v) -
      spatialMixedPrice C t f X Y = diff Y X v u + diff X Y u v := by
    simp only [spatialMixedPrice,pure,diff]
    ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add
    (cut_coloured_plaquette_price_change_le C t v u Y X f)
    (cut_coloured_plaquette_price_change_le C t u v X Y f))

private theorem pinned_history_link_temporal_frame_repaint
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n)
    (t : Fin (N+1)) (e : Tile a n) :
    let w := temporalFrameRepaint u z
    pinnedHistoryLink w.1 w.2 (t,e) = ((pinnedHistoryLink z.1 z.2 (t,e)).1,
      repaint a (fun l => (pinnedHistoryLink z.1 z.2 (t,l)).2) (u t) e) := by
  intro w
  let p (z : PairedHistory N a n) :=
    Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 t
  change ((p w).1 e,(p w).2 e) = ((p z).1 e,repaint a (p z).2 (u t) e)
  unfold p
  rw [temporal_frame_repaint_at_slice]
  rfl

/-- The estimate for both actual spatial half weights of a Wilson
transition. A frame can be chosen after reading the held history.
The estimate is pointwise on that history and its original cut. -/
theorem pinned_spatial_cut_charge_repaint_le_corners
    {β : ℝ} (hβ : 0 ≤ β) (C : Finset (PinnedLink N a n)) (j : Fin N)
    (f : SmallFace a n) (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    let w := temporalFrameRepaint u z
    let Δ (i : PinnedInteraction N a n) :=
      pinnedInteractionLogCharge β w.1 w.2 C i-pinnedInteractionLogCharge β z.1 z.2 C i
    let cost (t : Fin (N+1)) :=
      (β/2)*(cutPlaquetteCornerCost C t (u t) 1 f + cutPlaquetteCornerCost C t 1 (u t) f)
    |Δ (.inr (j,.inr (.inl f)))| ≤ cost j.castSucc ∧
      |Δ (.inr (j,.inr (.inr f)))| ≤ cost j.succ := by
  intro w Δ cost
  have bound (t : Fin (N+1)) :
      |(β/2)*spatialMixedPrice C t f (fun e => (pinnedHistoryLink w.1 w.2 (t,e)).1)
          (fun e => (pinnedHistoryLink w.1 w.2 (t,e)).2) -
        (β/2)*spatialMixedPrice C t f (fun e => (pinnedHistoryLink z.1 z.2 (t,e)).1)
          (fun e => (pinnedHistoryLink z.1 z.2 (t,e)).2)| ≤ cost t := by
    let X : Leaf SUtwo a n := fun e => (pinnedHistoryLink z.1 z.2 (t,e)).1
    let Y : Leaf SUtwo a n := fun e => (pinnedHistoryLink z.1 z.2 (t,e)).2
    have x : (fun e => (pinnedHistoryLink w.1 w.2 (t,e)).1) = repaint a X 1 := by
      funext e
      rw [pinned_history_link_temporal_frame_repaint]
      simp [repaint,X]
    have y : (fun e => (pinnedHistoryLink w.1 w.2 (t,e)).2) = repaint a Y (u t) :=
      funext fun e => congrArg Prod.snd (pinned_history_link_temporal_frame_repaint u z t e)
    rw [x,y,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β/2)]
    exact mul_le_mul_of_nonneg_left (spatial_mixed_price_repaint_le_corners C t 1 (u t) X Y f)
      (by positivity)
  refine ⟨?_,?_⟩
  · unfold Δ
    rw [(pinned_spatial_log_charge_mixed β w.1 w.2 C j f).1,
      (pinned_spatial_log_charge_mixed β z.1 z.2 C j f).1]
    exact bound _
  · unfold Δ
    rw [(pinned_spatial_log_charge_mixed β w.1 w.2 C j f).2,
      (pinned_spatial_log_charge_mixed β z.1 z.2 C j f).2]
    exact bound _

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped BigOperators Quaternion ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

local instance (R : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

/-- Bilateral repaint with the phases read from the actual held links. -/
def heldTemporalFrameRepaint (S : Finset (PinnedLink N a n))
    (u : ShellInteriorField S → Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory N a n) : PairedHistory N a n :=
  temporalFrameRepaint (u ((joinStationaryShell S).symm z).1) z

set_option maxHeartbeats 900000 in
/-- The whole bilateral repaint preserves the original Haar
reference, even when its phase is read from the held forest.
The parent and both ends of every held edge have identity phase. -/
theorem held_temporal_frame_repaint_preserving {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (PinnedLink N a n))
    (u : ShellInteriorField S → Fin (N+1) → Thread SUtwo a n)
    (um : Measurable u)
    (parent : ∀ x, u x 0 = 1)
    (held : ∀ x (j : Fin N) (e : Tile a n), (j.succ,e) ∈ S →
      u x j.succ e.1 = 1 ∧ u x j.succ (forward a e.1 e.2) = 1) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (heldTemporalFrameRepaint S u) base base := by
  intro ν ρ base
  let _ : IsProbabilityMeasure ρ :=
    (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let θ := SUtwo.probHaar.prod SUtwo.probHaar
  let I := {v // wilsonShellInterior S v}
  let J := {v // ¬ wilsonShellInterior S v}
  let Y := WilsonSlicePair a n × (J → WilsonPairedLink)
  let interior := Measure.pi (fun _ : I => θ)
  let exterior := (ρ.prod ρ).prod (Measure.pi fun _ : J => θ)
  let p (x : ShellInteriorField S) (l : J) := u x l.1.1.succ l.1.2.1
  let q (x : ShellInteriorField S) (l : J) := u x l.1.1.succ (forward a l.1.2.1 l.1.2.2)
  let T (x : ShellInteriorField S) (y : Y) := (y.1,fun l => ((y.2 l).1,p x l*(y.2 l).2*(q x l)⁻¹))
  have pm (l : J) : Measurable (fun x => p x l) :=
    (measurable_pi_apply l.1.2.1).comp ((measurable_pi_apply l.1.1.succ).comp um)
  have qm (l : J) : Measurable (fun x => q x l) :=
    (measurable_pi_apply (forward a l.1.2.1 l.1.2.2)).comp ((measurable_pi_apply l.1.1.succ).comp um)
  have Tm : Measurable (fun xy : ShellInteriorField S × Y => T xy.1 xy.2) := by
    refine measurable_snd.fst.prodMk (measurable_pi_lambda _ fun l => ?_)
    have ev := (measurable_pi_apply l).comp
      (measurable_snd.snd : Measurable (fun xy : ShellInteriorField S × Y => xy.2.2))
    exact ev.fst.prodMk ((((pm l).comp measurable_fst).mul ev.snd).mul ((qm l).comp measurable_fst).inv)
  have Tp (x : ShellInteriorField S) : MeasurePreserving (T x) exterior exterior :=
    (MeasurePreserving.id (ρ.prod ρ)).prod (measurePreserving_pi _ _ fun l =>
      (MeasurePreserving.id SUtwo.probHaar).prod (Orient.conj_mp (p x l) (q x l)))
  have skew := (MeasurePreserving.id interior).skew_product (g := T) (μc := exterior) (μd := exterior)
    Tm (Eventually.of_forall fun x => (Tp x).map_eq)
  let joint := joinStationaryShell S
  have jp := join_stationary_shell_preserving S (ρ.prod ρ)
  have form (z : PairedHistory N a n) :
      heldTemporalFrameRepaint S u z = joint ((joint.symm z).1,T (joint.symm z).1 (joint.symm z).2) := by
    rcases joint.surjective z with ⟨⟨x,y⟩,rfl⟩
    unfold heldTemporalFrameRepaint
    simp only [← show joint = joinStationaryShell S from rfl,MeasurableEquiv.symm_apply_apply]
    let G := Equiv.piEquivPiSubtypeProd (wilsonShellInterior S) (fun _ => WilsonPairedLink)
    have coord (j : Fin N) (e : Tile a n) :
        ((G.symm (x,y.2) (j,e)).1,
          u x j.succ e.1*(G.symm (x,y.2) (j,e)).2*(u x j.succ (forward a e.1 e.2))⁻¹) =
          G.symm (x,(T x y).2) (j,e) := by
      by_cases h : wilsonShellInterior S (j,e)
      · have hh := held x j e h
        simp [G,Equiv.piEquivPiSubtypeProd_symm_apply,h,hh.1,hh.2]
      · simp [G,Equiv.piEquivPiSubtypeProd_symm_apply,h,T,p,q]
    refine Prod.ext ?_ ?_
    · change pinnedStripRepaintPair (u x 0) y.1 = y.1
      rw [parent]
      rcases y.1 with ⟨l,r⟩
      simp [pinnedStripRepaintPair,repaint_one]
    · funext j
      apply Prod.ext
      · funext e
        change (G.symm (x,y.2) (j,e)).1 = (G.symm (x,(T x y).2) (j,e)).1
        have eq := congrArg (fun w : WilsonPairedLink => w.1) (coord j e)
        exact eq
      · funext e
        change u x j.succ e.1*(G.symm (x,y.2) (j,e)).2*(u x j.succ (forward a e.1 e.2))⁻¹ =
          (G.symm (x,(T x y).2) (j,e)).2
        have eq := congrArg (fun w : WilsonPairedLink => w.2) (coord j e)
        exact eq
  rw [funext form]
  exact jp.comp (skew.comp jp.symm)

/-- The inverse phase is chosen from the same held read, hence has
the same conditional Haar preservation. -/
theorem held_temporal_inverse_frame_repaint_preserving {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (PinnedLink N a n))
    (u : ShellInteriorField S → Fin (N+1) → Thread SUtwo a n)
    (um : Measurable u)
    (parent : ∀ x, u x 0 = 1)
    (held : ∀ x (j : Fin N) (e : Tile a n), (j.succ,e) ∈ S →
      u x j.succ e.1 = 1 ∧ u x j.succ (forward a e.1 e.2) = 1) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (heldTemporalFrameRepaint S (fun x t => (u x t)⁻¹)) base base := by
  exact held_temporal_frame_repaint_preserving hβ S _ um.inv
    (fun x => by simp [parent]) (fun x j e h => by simpa using held x j e h)

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped Quaternion BigOperators

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Use the shell's actual read on each side of a repaint. The
two static frames compose with the date-dependent physical edit
in that order. In particular the shell frame may change. -/
theorem temporal_repaint_in_selected_shell_frame (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n)
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    let w := temporalFrameRepaint u z
    let p := U ((joinStationaryShell R).symm z).1
    let q := U ((joinStationaryShell R).symm w).1
    repaintPairedHistory q⁻¹ w =
      temporalFrameRepaint (fun t => q⁻¹*u t*p) (repaintPairedHistory p⁻¹ z) := by
  intro w p q
  unfold w
  have atSlice (t : Fin (N+1)) (x : WilsonSlicePair a n) :
      pinnedStripRepaintPair q⁻¹ (pinnedStripRepaintPair (u t) x) =
        pinnedStripRepaintPair (q⁻¹*u t*p) (pinnedStripRepaintPair p⁻¹ x) := by
    rcases x with ⟨x,y⟩
    simp [pinnedStripRepaintPair,mul_assoc]
  exact Prod.ext (atSlice 0 z.1) (funext fun j => atSlice j.succ (z.2 j))

/-- Recomputing the selected frame does not increase the jump bill.
Both static endpoint frames cancel from each successive time chord. -/
theorem temporal_repaint_shell_frame_jump (β : ℝ) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n)
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    let w := temporalFrameRepaint u z
    let p := U ((joinStationaryShell R).symm z).1
    let q := U ((joinStationaryShell R).symm w).1
    temporalFrameJumpEnergy β (fun t => q⁻¹*u t*p) = temporalFrameJumpEnergy β u := by
  intro w p q
  unfold temporalFrameJumpEnergy temporalFrameJump
  simp only [Pi.mul_apply,Pi.inv_apply,returnChord_right,returnChord_left]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- The ramp depends measurably on the held phase at each vertex. -/
theorem pinned_vertex_ramp_gauge_measurable {X : Type*} [MeasurableSpace X]
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : X → Row a n → SUtwo.El) (gm : ∀ x, Measurable (fun z => g z x))
    (close : ∀ z x, ‖(Orient.lift (g z x) : ℍ[ℝ])-1‖ ≤ 1/2) :
    Measurable (fun z => pinnedVertexRampGauge S L0 (g z) (close z)) :=
  measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun x =>
    chord_rotation_measurable_seed (fun z => g z x) (gm x) (fun z => close z x)
      (pinnedVertexRampFraction S L0 t x) (pinnedVertexRampFraction S L0 t x).2

/-- The actual placed ramp vanishes at dates outside its temporal
collar. The assertion is independent of the number of ambient dates. -/
theorem pinned_vertex_ramp_gauge_one_at_distant_date
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : Row a n → SUtwo.El) (close : ∀ x, ‖(Orient.lift (g x) : ℍ[ℝ])-1‖ ≤ 1/2)
    (t : Fin (N+1))
    (far : ∀ v ∈ S, ¬ (v.1.val ≤ t.val+2*L ∧ t.val ≤ v.1.val+2*L)) :
    pinnedVertexRampGauge S L0 g close t = 1 := by
  funext x
  apply pinned_vertex_ramp_gauge_one_of_height
  apply pinned_vertex_ramp_height_zero_off_collar
  intro e reach
  obtain ⟨v,hv,h₁,h₂⟩ := pinned_contour_layers_time_witness S (2*L) (t,e) reach
  exact far v hv ⟨h₂,h₁⟩

/-- The phases can be chosen from the source record, with both
bilateral edits preserving the original reference and both endpoints
of every source link fixed. -/
theorem pinned_vertex_ramp_pair_preserves_reference
    {β : ℝ} (hβ : 0 ≤ β) (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (padded : ∀ v ∈ S, 2*L < v.1.val)
    (g : ShellInteriorField S → Row a n → SUtwo.El)
    (gm : ∀ x, Measurable (fun z => g z x))
    (close : ∀ z x, ‖(Orient.lift (g z x) : ℍ[ℝ])-1‖ ≤ 1/2) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    let u := fun z => pinnedVertexRampGauge S L0 (g z) (close z)
    MeasurePreserving (heldTemporalFrameRepaint S u) base base ∧
      MeasurePreserving (heldTemporalFrameRepaint S (fun z t => (u z t)⁻¹)) base base := by
  intro ν ρ base u
  have um := pinned_vertex_ramp_gauge_measurable S L0 g gm close
  have parent (z : ShellInteriorField S) : u z 0 = 1 :=
    pinned_vertex_ramp_gauge_one_at_distant_date S L0 (g z) (close z) 0
      (fun v hv near => (Nat.not_le_of_lt (padded v hv)) (by simpa using near.1))
  have held (z : ShellInteriorField S) (j : Fin N) (e : Tile a n) (h : (j.succ,e) ∈ S) :
      u z j.succ e.1 = 1 ∧ u z j.succ (forward a e.1 e.2) = 1 := by
    obtain ⟨p,q⟩ := pinned_vertex_ramp_height_zero_on_core S L h
    exact ⟨pinned_vertex_ramp_gauge_one_of_height S L0 (g z) (close z) _ _ p,
      pinned_vertex_ramp_gauge_one_of_height S L0 (g z) (close z) _ _ q⟩
  exact ⟨held_temporal_frame_repaint_preserving hβ S u um parent held,
    held_temporal_inverse_frame_repaint_preserving hβ S u um parent held⟩

/-- Only steps in the placed collar can contribute to the bilateral
action. Enlarging the recorded past or future adds no temporal charge. -/
theorem pinned_vertex_ramp_gauge_action_le_placed_dates {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : Row a n → SUtwo.El) (close : ∀ x, ‖(Orient.lift (g x) : ℍ[ℝ])-1‖ ≤ 1/2)
    (z : PairedHistory N a n) (lo hi : ℕ) (date : ∀ v ∈ S, lo ≤ v.1.val ∧ v.1.val ≤ hi) :
    let u := pinnedVertexRampGauge S L0 g close
    let active := Finset.univ.filter (fun j : Fin N => lo ≤ j.val+2*L+1 ∧ j.val ≤ hi+2*L)
    temporalFrameAction β u z + temporalFrameAction β (fun t => (u t)⁻¹) z ≤
      β*(active.card:ℝ) * ∑ e : Tile a n,
        (4*(1/(L:ℝ))*(‖(Orient.lift (g e.1) : ℍ[ℝ])-1‖ +
          ‖(Orient.lift (g (forward a e.1 e.2)) : ℍ[ℝ])-1‖))^2 := by
  intro u active
  have comm (j : Fin N) (x : Row a n) : Commute (u j.castSucc x) (u j.succ x) :=
    chord_rotations_commute (g x) (close x) _ _
  refine (temporal_frame_symmetric_action_le_jump hβ u z comm).trans ?_
  have off (j : Fin N) (h : j ∉ active) : ∑ e : Tile a n,(temporalFrameJump u j e)^2 = 0 := by
    have date₀ (v : PinnedLink N a n) (hv : v ∈ S) :
        ¬ (v.1.val ≤ j.castSucc.val+2*L ∧ j.castSucc.val ≤ v.1.val+2*L) := by
      intro near
      have d := date v hv
      have a₀ : j.castSucc.val = j.val := rfl
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    have date₁ (v : PinnedLink N a n) (hv : v ∈ S) :
        ¬ (v.1.val ≤ j.succ.val+2*L ∧ j.succ.val ≤ v.1.val+2*L) := by
      intro near
      have d := date v hv
      have a₁ : j.succ.val = j.val+1 := rfl
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    have u₀ : u j.castSucc = 1 := pinned_vertex_ramp_gauge_one_at_distant_date S L0 g close _ date₀
    have u₁ : u j.succ = 1 := pinned_vertex_ramp_gauge_one_at_distant_date S L0 g close _ date₁
    simp [temporalFrameJump,u₀,u₁,returnChord]
  let cost (e : Tile a n) :=
    (4*(1/(L:ℝ))*(‖(Orient.lift (g e.1) : ℍ[ℝ])-1‖ +
      ‖(Orient.lift (g (forward a e.1 e.2)) : ℍ[ℝ])-1‖))^2
  have bound (j : Fin N) (e : Tile a n) : (temporalFrameJump u j e)^2 ≤ cost e := by
    apply pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    change returnChord (u j.castSucc e.1) (u j.succ e.1) +
      returnChord (u j.castSucc (forward a e.1 e.2)) (u j.succ (forward a e.1 e.2)) ≤ _
    rw [mul_add]
    exact add_le_add (pinned_vertex_ramp_gauge_increment S L0 g close j e.1)
      (pinned_vertex_ramp_gauge_increment S L0 g close j (forward a e.1 e.2))
  unfold temporalFrameJumpEnergy
  have strip : (∑ j : Fin N,∑ e : Tile a n,(temporalFrameJump u j e)^2) =
      ∑ j ∈ active,∑ e : Tile a n,(temporalFrameJump u j e)^2 := by
    symm
    exact Finset.sum_subset (Finset.subset_univ active) (fun j _ h => off j h)
  rw [strip]
  have sum : (∑ j ∈ active,∑ e : Tile a n,(temporalFrameJump u j e)^2) ≤
      (active.card:ℝ)*∑ e : Tile a n,cost e := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := active) fun j _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Tile a n))) (fun e _ => bound j e))
  have paid := mul_le_mul_of_nonneg_left sum hβ
  exact paid.trans_eq (by simp only [cost]; ring)

/-- The recorded collar extends the time interval of the source
by at most two ramp widths in either direction. -/
theorem pinned_vertex_ramp_active_dates_card_le (N L lo hi : ℕ) :
    (Finset.univ.filter (fun j : Fin N => lo ≤ j.val+2*L+1 ∧ j.val ≤ hi+2*L)).card ≤
      hi-lo+4*L+2 := by
  calc
    _ ≤ (Finset.Icc (lo-(2*L+1)) (hi+2*L)).card := by
      apply Finset.card_le_card_of_injOn Fin.val
      · intro j hj
        obtain ⟨left,right⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
        apply Finset.mem_coe.mpr
        exact Finset.mem_Icc.mpr ⟨by omega,right⟩
      · intro j _ k _ eq
        exact Fin.ext eq
    _ ≤ _ := by rw [Nat.card_Icc]; omega

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick
open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Orient
open scoped Quaternion

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem cut_corner_inverse_with_fixed_first
    (C : Finset (PinnedLink N a n)) (t : Fin (N+1)) (g : Thread SUtwo a n)
    (e l : Tile a n) (x : Row a n) :
    cutCornerConnector C t 1 g⁻¹ e l x = (cutCornerConnector C t 1 g e l x)⁻¹ := by
  by_cases he : (t,e) ∈ C <;> by_cases hl : (t,l) ∈ C <;>
    simp [cutCornerConnector,cutLinkFrame,he,hl]

private theorem cut_corner_inverse_with_fixed_second
    (C : Finset (PinnedLink N a n)) (t : Fin (N+1)) (g : Thread SUtwo a n)
    (e l : Tile a n) (x : Row a n) :
    cutCornerConnector C t g⁻¹ 1 e l x = (cutCornerConnector C t g 1 e l x)⁻¹ := by
  by_cases he : (t,e) ∈ C <;> by_cases hl : (t,l) ∈ C <;>
    simp [cutCornerConnector,cutLinkFrame,he,hl]

private theorem cut_plaquette_central_price_of_inverse_corners
    (C : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (u v : Thread SUtwo a n) (X Y : Leaf SUtwo a n) (f : SmallFace a n)
    (inv : ∀ e l x, cutCornerConnector C t u⁻¹ v⁻¹ e l x =
      (cutCornerConnector C t u v e l x)⁻¹) :
    |SUtwo.price (smallLoop a (cutColouredLeaf C t (repaint a X u) (repaint a Y v)) f) +
      SUtwo.price (smallLoop a (cutColouredLeaf C t (repaint a X u⁻¹) (repaint a Y v⁻¹)) f) -
      2*SUtwo.price (smallLoop a (cutColouredLeaf C t X Y) f)| ≤
      (cutPlaquetteCornerCost C t u v f)^2 := by
  rw [cut_coloured_plaquette_price_connectors,cut_coloured_plaquette_price_connectors]
  simp only [smallLoop,inv,cutPlaquetteCornerCost]
  simpa only [returnChord,lift_one] using ordered_four_corner_symmetric_price_le _ _ _ _ _ _ _ _

/-- The symmetric frame change of the signed native spatial exchange
price is quadratic in the ordered switches of sheet. This includes
interleaved cuts with four switches. -/
theorem spatial_mixed_price_symmetric_repaint_le_corners
    (C : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (u : Thread SUtwo a n) (X Y : Leaf SUtwo a n) (f : SmallFace a n) :
    |spatialMixedPrice C t f X (repaint a Y u) +
      spatialMixedPrice C t f X (repaint a Y u⁻¹) - 2*spatialMixedPrice C t f X Y| ≤
      (cutPlaquetteCornerCost C t u 1 f)^2 + (cutPlaquetteCornerCost C t 1 u f)^2 := by
  have pure (g : Thread SUtwo a n) :
      SUtwo.price (smallLoop a (repaint a Y g) f) = SUtwo.price (smallLoop a Y f) := by
    rcases f with ⟨x,⟨⟨b,c⟩,hbc⟩⟩
    have comm : forward a (forward a x b) c = forward a (forward a x c) b := by
      unfold forward
      abel
    rw [show smallLoop a (repaint a Y g) (x,⟨(b,c),hbc⟩) =
        g x * smallLoop a Y (x,⟨(b,c),hbc⟩) * (g x)⁻¹ by
        simp [smallLoop,repaint,comm,mul_assoc], SUtwo.price_conj]
  let D (A B : Leaf SUtwo a n) (p q : Thread SUtwo a n) :=
    SUtwo.price (smallLoop a (cutColouredLeaf C t (repaint a A p) (repaint a B q)) f) +
      SUtwo.price (smallLoop a (cutColouredLeaf C t (repaint a A p⁻¹) (repaint a B q⁻¹)) f) -
      2*SUtwo.price (smallLoop a (cutColouredLeaf C t A B) f)
  have eq : spatialMixedPrice C t f X (repaint a Y u) +
      spatialMixedPrice C t f X (repaint a Y u⁻¹) - 2*spatialMixedPrice C t f X Y =
      D Y X u 1 + D X Y 1 u := by
    simp only [spatialMixedPrice,D,inv_one,repaint_one,pure]
    ring
  rw [eq]
  have b₀ : |D Y X u 1| ≤ (cutPlaquetteCornerCost C t u 1 f)^2 :=
    cut_plaquette_central_price_of_inverse_corners C t u 1 Y X f fun e l x => by
      simpa using cut_corner_inverse_with_fixed_second C t u e l x
  have b₁ : |D X Y 1 u| ≤ (cutPlaquetteCornerCost C t 1 u f)^2 :=
    cut_plaquette_central_price_of_inverse_corners C t 1 u X Y f fun e l x => by
      simpa using cut_corner_inverse_with_fixed_first C t u e l x
  exact (abs_add_le _ _).trans (add_le_add b₀ b₁)

/-- Apply the central corner estimate to both physical half weights in
a dated transition. This keeps their original coupling and retains
every cut plaquette, including the ones outside the chart. -/
theorem pinned_spatial_cut_charge_symmetric_repaint_le_corners
    {β : ℝ} (hβ : 0 ≤ β) (C : Finset (PinnedLink N a n)) (j : Fin N)
    (f : SmallFace a n) (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    let p := temporalFrameRepaint u z
    let q := temporalFrameRepaint (fun t => (u t)⁻¹) z
    let Δ (i : PinnedInteraction N a n) := pinnedInteractionLogCharge β p.1 p.2 C i +
      pinnedInteractionLogCharge β q.1 q.2 C i - 2*pinnedInteractionLogCharge β z.1 z.2 C i
    let cost (t : Fin (N+1)) :=
      (β/2)*((cutPlaquetteCornerCost C t (u t) 1 f)^2 + (cutPlaquetteCornerCost C t 1 (u t) f)^2)
    |Δ (.inr (j,.inr (.inl f)))| ≤ cost j.castSucc ∧
      |Δ (.inr (j,.inr (.inr f)))| ≤ cost j.succ := by
  intro p q Δ cost
  let priceAt (w : PairedHistory N a n) (t : Fin (N+1)) :=
    spatialMixedPrice C t f (fun e => (pinnedHistoryLink w.1 w.2 (t,e)).1)
      (fun e => (pinnedHistoryLink w.1 w.2 (t,e)).2)
  have paint (v : Fin (N+1) → Thread SUtwo a n) (t : Fin (N+1)) :
      priceAt (temporalFrameRepaint v z) t =
        spatialMixedPrice C t f (fun e => (pinnedHistoryLink z.1 z.2 (t,e)).1)
          (repaint a (fun e => (pinnedHistoryLink z.1 z.2 (t,e)).2) (v t)) := by
    simp only [priceAt,pinned_history_link_temporal_frame_repaint]
  have bound (t : Fin (N+1)) :
      |(β/2)*priceAt p t+(β/2)*priceAt q t-2*((β/2)*priceAt z t)| ≤ cost t := by
    rw [show (β/2)*priceAt p t+(β/2)*priceAt q t-2*((β/2)*priceAt z t) =
      (β/2)*(priceAt p t+priceAt q t-2*priceAt z t) by ring]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ β/2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [p,q]
    rw [paint,paint]
    exact spatial_mixed_price_symmetric_repaint_le_corners C t (u t) _ _ f
  refine ⟨?_,?_⟩
  · unfold Δ
    rw [(pinned_spatial_log_charge_mixed β p.1 p.2 C j f).1,
      (pinned_spatial_log_charge_mixed β q.1 q.2 C j f).1,
      (pinned_spatial_log_charge_mixed β z.1 z.2 C j f).1]
    exact bound _
  · unfold Δ
    rw [(pinned_spatial_log_charge_mixed β p.1 p.2 C j f).2,
      (pinned_spatial_log_charge_mixed β q.1 q.2 C j f).2,
      (pinned_spatial_log_charge_mixed β z.1 z.2 C j f).2]
    exact bound _

end
end Foundations.Substitutions.WilsonTick
