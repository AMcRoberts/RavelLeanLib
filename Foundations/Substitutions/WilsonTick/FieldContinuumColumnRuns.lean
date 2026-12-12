import Foundations.Substitutions.WilsonTick.FieldContinuumTemporalForest
import Foundations.Substitutions.WilsonTick.FieldContinuumContactPaths

/-! Resummation of straight temporal runs. The three states remember
the last temporal direction, so the next step cannot reverse across
the same plaquette. Only spatial detours reset the direction. -/

namespace Foundations.Substitutions.WilsonTick.Orient
open YM YM.Lattice YM.Wilson Finset
open TorusPlaquetteOrder
open scoped BigOperators
noncomputable section

def canFollow (last next : Option Bool) : Bool :=
  match last, next with
  | some b, some c => b == c
  | _, _ => true

/-- A finite path sum in which a spatial contact is labelled `none`.
The other two labels remember the sign of a temporal contact. -/
def columnRouteMass {X I : Type*} (moves : X → Finset (I × X × Option Bool))
    (weight : X → I × X × Option Bool → ℝ) :
    ℕ → X → Option Bool → ℝ
  | 0, _, _ => 1
  | N+1, x, last =>
    1 + ∑ e ∈ (moves x).filter (fun e => canFollow last e.2.2),
      weight x e * columnRouteMass moves weight N e.2.1 e.2.2

/-- Straight runs cost a geometric series. A spatial detour pays the
additional factor `h`, then restarts the choice of direction. The
criterion is `h * (1/(1-u) + 1/(1-v) - 1) < 1`. -/
theorem column_route_mass_bound {X I : Type*} (moves : X → Finset (I × X × Option Bool))
    (weight : X → I × X × Option Bool → ℝ)
    {u v h : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (h0 : 0 ≤ h)
    (u1 : u < 1) (v1 : v < 1)
    (subcritical : h * (1 / (1-u) + 1 / (1-v) - 1) < 1)
    (nn : ∀ x e, 0 ≤ weight x e)
    (up : ∀ x, (∑ e ∈ (moves x).filter (fun e => e.2.2 = some true), weight x e) ≤ u)
    (down : ∀ x, (∑ e ∈ (moves x).filter (fun e => e.2.2 = some false), weight x e) ≤ v)
    (lateral : ∀ x, (∑ e ∈ (moves x).filter (fun e => e.2.2 = none), weight x e) ≤ h)
    (N : ℕ) (x : X) :
    columnRouteMass moves weight N x none ≤
      (1 / (1-u) + 1 / (1-v) - 1) / (1 - h * (1 / (1-u) + 1 / (1-v) - 1)) := by
  classical
  let S := 1 / (1-u) + 1 / (1-v) - 1
  let Z : ℝ := 1 / (1-h*S)
  let B := S * Z
  let Bp := Z / (1-u)
  let Bm := Z / (1-v)
  let major := fun b : Option Bool => match b with
    | none => B
    | some true => Bp
    | some false => Bm
  have du : 0 < 1-u := sub_pos.mpr u1
  have dv : 0 < 1-v := sub_pos.mpr v1
  have dZ : 0 < 1-h*S := sub_pos.mpr subcritical
  have s1 : 1 ≤ S := by
    have e : (1 : ℝ) ≤ 1/(1-u) := (one_le_div du).mpr (by linarith)
    have e' : (1 : ℝ) ≤ 1/(1-v) := (one_le_div dv).mpr (by linarith)
    dsimp [S]
    linarith
  have z0 : 0 ≤ Z := div_nonneg zero_le_one dZ.le
  have b0 : 0 ≤ B := mul_nonneg (by linarith) z0
  have eZ : Z = 1 + h*B := by
    have id : Z*(1-h*S) = 1 := div_mul_cancel₀ _ dZ.ne'
    dsimp only [B]
    nlinarith only [id]
  have ep : Bp = 1 + u*Bp + h*B := by
    have id : Bp*(1-u) = Z := div_mul_cancel₀ _ du.ne'
    nlinarith only [id,eZ]
  have em : Bm = 1 + v*Bm + h*B := by
    have id : Bm*(1-v) = Z := div_mul_cancel₀ _ dv.ne'
    nlinarith only [id,eZ]
  have e0 : B = 1 + u*Bp + v*Bm + h*B := by
    have e : B = Z + u*Bp + v*Bm := by
      dsimp only [B,S,Bp,Bm]
      field_simp [du.ne',dv.ne']
      ring
    calc
      B = Z + u*Bp + v*Bm := e
      _ = 1 + u*Bp + v*Bm + h*B := by linarith only [eZ]
  have major1 (b : Option Bool) : 1 ≤ major b := by
    have hp : 0 ≤ Bp := div_nonneg (by positivity) du.le
    have hm : 0 ≤ Bm := div_nonneg (by positivity) dv.le
    rcases b with _ | t
    · change 1 ≤ B
      rw [e0]
      nlinarith only [mul_nonneg u0 hp, mul_nonneg v0 hm, mul_nonneg h0 b0]
    · cases t
      · change 1 ≤ Bm
        rw [em]
        nlinarith only [mul_nonneg v0 hm, mul_nonneg h0 b0]
      · change 1 ≤ Bp
        rw [ep]
        nlinarith only [mul_nonneg u0 hp, mul_nonneg h0 b0]
  have bound (j : ℕ) (y : X) (b : Option Bool) : columnRouteMass moves weight j y b ≤ major b := by
    induction j generalizing y b with
    | zero => exact major1 b
    | succ j ih =>
      unfold columnRouteMass
      have step :
          (∑ e ∈ (moves y).filter (fun e => canFollow b e.2.2),
            weight y e * columnRouteMass moves weight j e.2.1 e.2.2) ≤
          ∑ e ∈ (moves y).filter (fun e => canFollow b e.2.2), weight y e * major e.2.2 :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih _ _) (nn _ _)
      refine (add_le_add_right step 1).trans ?_
      let P := if canFollow b (some true) then Bp else 0
      let Q := if canFollow b (some false) then Bm else 0
      have split :
          (∑ e ∈ (moves y).filter (fun e => canFollow b e.2.2), weight y e * major e.2.2) =
            (∑ e ∈ (moves y).filter (fun e => e.2.2 = none), weight y e) * B +
            (∑ e ∈ (moves y).filter (fun e => e.2.2 = some true), weight y e) * P +
            (∑ e ∈ (moves y).filter (fun e => e.2.2 = some false), weight y e) * Q := by
        simp_rw [Finset.sum_mul, Finset.sum_filter]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        cases e.2.2 with
        | none => simp [canFollow, major]
        | some t => cases t <;> simp [major, P, Q]
      rw [split]
      have hp := mul_le_mul_of_nonneg_right (up y) ((by norm_num : (0:ℝ) ≤ 1).trans (major1 (some true)))
      have hm := mul_le_mul_of_nonneg_right (down y) ((by norm_num : (0:ℝ) ≤ 1).trans (major1 (some false)))
      have hl := mul_le_mul_of_nonneg_right (lateral y) b0
      rcases b with _ | b
      · change 1 + (_ + _ + _) ≤ B
        simp only [P, Q, canFollow, if_true]
        linarith only [e0, hp, hm, hl]
      · cases b
        · change 1 + (_ + _ + _) ≤ Bm
          simp [P, Q, canFollow]
          linarith only [em, hm, hl]
        · change 1 + (_ + _ + _) ≤ Bp
          simp [P, Q, canFollow]
          linarith only [ep, hp, hl]
  exact (bound N x none).trans_eq (by change B = _; dsimp only [B,Z,S]; ring)

variable {n : Side} {G : Gauge}

private theorem spatial_face_same_time (a : Axis) (p : Face (Per n))
    (space : p.2.val.1 ≠ a ∧ p.2.val.2 ≠ a)
    (e : Edge (Site n)) (he : e ∈ plaquetteSupport p) :
    e.1 a = p.1 a := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
  fin_cases j
  · exact congrArg (fun e : Edge (Site n) => e.1 a) h₀
  · change (flink p (1 : Fin 4)).1 a = _
    rw [h₁]
    exact next_other _ space.1.symm
  · change (flink p (2 : Fin 4)).1 a = _
    rw [h₂]
    exact next_other _ space.2.symm
  · exact congrArg (fun e : Edge (Site n) => e.1 a) h₃

/-- In the open temporal strip a forward contact determines both the
successor link and the intervening face, even if several faces of a
spatial layer are active. -/
theorem continuum_forward_contact_data
    (a : Axis) (hn : 2 ≤ n.val) (p : Face (Per n))
    (openFace : (p.1 a).val+1 < n.val)
    (U V : Config G n) (e d : Edge (Site n))
    (he : e ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p)
    (hd : d ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p)
    (forward : (e.1 a).val < (d.1 a).val) :
    d = (e.1 + step a,e.2) ∧ p.1 = e.1 ∧
      p.2.val = (min a e.2,max a e.2) ∧ (d.1 a).val = (e.1 a).val+1 := by
  have temp : p.2.val.1 = a ∨ p.2.val.2 = a := by
    by_contra h
    push Not at h
    have be := spatial_face_same_time a p h e (Finset.mem_filter.mp he).1
    have bd := spatial_face_same_time a p h d (Finset.mem_filter.mp hd).1
    rw [be,bd] at forward
    exact (Nat.lt_irrefl _) forward
  let i := temporalSpatialAxis a p
  have sup := continuum_temporal_face_support a hn p openFace U V temp
  have he' : e ∈ ({(p.1,i),(p.1+step a,i)} : Finset (Edge (Site n))) := sup he
  have hd' : d ∈ ({(p.1,i),(p.1+step a,i)} : Finset (Edge (Site n))) := sup hd
  have next : ((p.1+step a : Site n) a).val = (p.1 a).val+1 := by
    rw [next_val hn, Nat.mod_eq_of_lt openFace]
  simp only [Finset.mem_insert, Finset.mem_singleton] at he' hd'
  rcases he' with re | re <;> rcases hd' with rd | rd <;> subst e <;> subst d
  · exact (Nat.lt_irrefl _) forward |>.elim
  · refine ⟨rfl,rfl,?_,next⟩
    have h : p.2.val.1 < p.2.val.2 := p.2.property
    rcases temp with ha | ha
    · have hi : i = p.2.val.2 := if_pos ha
      rw [hi, ← ha, min_eq_left h.le, max_eq_right h.le]
    · have hn' : p.2.val.1 ≠ a := fun e => h.ne (e.trans ha.symm)
      have hi : i = p.2.val.1 := if_neg hn'
      rw [hi, ← ha, min_eq_right h.le, max_eq_left h.le]
  · change ((p.1+step a : Site n) a).val < (p.1 a).val at forward
    rw [next] at forward
    omega
  · exact (Nat.lt_irrefl _) forward |>.elim

/-- A forward contact immediately followed by a backward contact
must reuse the first plaquette. Erasing repeated faces therefore
forbids this reversal within a straight run. -/
theorem continuum_immediate_reversal_reuses_face
    (a : Axis) (hn : 2 ≤ n.val) (p q : Face (Per n))
    (hp : (p.1 a).val+1 < n.val) (hq : (q.1 a).val+1 < n.val)
    (U V : Config G n) (e d z : Edge (Site n))
    (he : e ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p)
    (hd : d ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p)
    (hd' : d ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) q)
    (hz : z ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) q)
    (up : (e.1 a).val < (d.1 a).val) (down : (z.1 a).val < (d.1 a).val) :
    p = q ∧ e = z := by
  obtain ⟨dp,bp,ap,_⟩ := continuum_forward_contact_data a hn p hp U V e d he hd up
  obtain ⟨dq,bq,aq,_⟩ := continuum_forward_contact_data a hn q hq U V z d hz hd' down
  have eq := dp.symm.trans dq
  obtain ⟨base,axis⟩ := Prod.mk.inj eq
  have ez : e = z := Prod.ext (add_right_cancel base) axis
  subst z
  exact ⟨Prod.ext (bp.trans bq.symm) (Subtype.ext (ap.trans aq.symm)),rfl⟩


/-- The direction is measured in the open temporal coordinate. A
same-layer step resets the run direction. -/
def continuumContactDirection (a : Axis) (e d : Edge (Site n)) : Option Bool :=
  if (e.1 a).val < (d.1 a).val then some true
  else if (d.1 a).val < (e.1 a).val then some false else none

/-- Two distinct consecutive faces in the open strip obey the same
direction rule used by the resummed path recursion. -/
theorem continuum_contact_direction_follows
    (a : Axis) (hn : 2 ≤ n.val) (p q : Face (Per n))
    (hp : (p.1 a).val+1 < n.val) (hq : (q.1 a).val+1 < n.val) (different : p ≠ q)
    (U V : Config G n) (e d z : Edge (Site n))
    (he : e ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p)
    (hd : d ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p)
    (hd' : d ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) q)
    (hz : z ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) q) :
    canFollow (continuumContactDirection a e d) (continuumContactDirection a d z) = true := by
  rcases lt_trichotomy (e.1 a).val (d.1 a).val with hf | heq | hb
  · rw [continuumContactDirection, if_pos hf]
    rcases lt_trichotomy (d.1 a).val (z.1 a).val with h | h | h
    · rw [continuumContactDirection, if_pos h]
      rfl
    · simp [continuumContactDirection, h, canFollow]
    · exact (different (continuum_immediate_reversal_reuses_face
        a hn p q hp hq U V e d z he hd hd' hz hf h).1).elim
  · simp [continuumContactDirection, heq, canFollow]
  · rw [continuumContactDirection, if_neg (Nat.not_lt_of_ge hb.le), if_pos hb]
    rcases lt_trichotomy (d.1 a).val (z.1 a).val with h | h | h
    · obtain ⟨ep,bp,ap,_⟩ := continuum_forward_contact_data a hn p hp U V d e hd he hb
      obtain ⟨zq,bq,aq,_⟩ := continuum_forward_contact_data a hn q hq U V d z hd' hz h
      exact (different (Prod.ext (bp.trans bq.symm) (Subtype.ext (ap.trans aq.symm)))).elim
    · simp [continuumContactDirection, h, canFollow]
    · rw [continuumContactDirection, if_neg (Nat.not_lt_of_ge h.le), if_pos h]
      rfl


/-- Each move retains its face index and the destination link. -/
def continuumColumnMoves (a : Axis) (support : Face (Per n) → Finset (Edge (Site n)))
    (A : Finset (Face (Per n))) (e : Edge (Site n)) :
    Finset (Face (Per n) × Edge (Site n) × Option Bool) :=
  (A.filter fun p => e ∈ support p).biUnion fun p =>
    ((support p).erase e).image fun d => (p,d,continuumContactDirection a e d)

theorem mem_continuum_column_moves (a : Axis) (support : Face (Per n) → Finset (Edge (Site n)))
    (A : Finset (Face (Per n))) (e : Edge (Site n)) (k : Face (Per n) × Edge (Site n) × Option Bool) :
    k ∈ continuumColumnMoves a support A e ↔
      k.1 ∈ A ∧ e ∈ support k.1 ∧ k.2.1 ∈ support k.1 ∧ k.2.1 ≠ e ∧
        k.2.2 = continuumContactDirection a e k.2.1 := by
  obtain ⟨p,d,b⟩ := k
  constructor
  · intro hk
    obtain ⟨q,hq,hd⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hd
    cases eq
    exact ⟨(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2,
      (Finset.mem_erase.mp hz).2,(Finset.mem_erase.mp hz).1,rfl⟩
  · rintro ⟨hp,he,hd,ne,dir⟩
    change b = continuumContactDirection a e d at dir
    subst b
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩,
      Finset.mem_image.mpr ⟨d,Finset.mem_erase.mpr ⟨ne,hd⟩,rfl⟩⟩

/-- A lateral move through distinct links is carried by a spatial
plaquette. An open temporal face has at most two unmatched links and
they have different times. -/
theorem continuum_lateral_contact_spatial
    (a : Axis) (hn : 2 ≤ n.val) (p : Face (Per n))
    (openFace : (p.1 a).val+1 < n.val) (U V : Config G n) (e d : Edge (Site n))
    (he : e ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p)
    (hd : d ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p)
    (ne : d ≠ e) (same : (e.1 a).val = (d.1 a).val) :
    p.2.val.1 ≠ a ∧ p.2.val.2 ≠ a := by
  by_contra noSpatial
  have temp : p.2.val.1 = a ∨ p.2.val.2 = a := by tauto
  let i := temporalSpatialAxis a p
  have sup := continuum_temporal_face_support a hn p openFace U V temp
  have he' : e ∈ ({(p.1,i),(p.1+step a,i)} : Finset (Edge (Site n))) := sup he
  have hd' : d ∈ ({(p.1,i),(p.1+step a,i)} : Finset (Edge (Site n))) := sup hd
  have next : ((p.1+step a : Site n) a).val = (p.1 a).val+1 := by
    rw [next_val hn, Nat.mod_eq_of_lt openFace]
  simp only [Finset.mem_insert,Finset.mem_singleton] at he' hd'
  rcases he' with re | re <;> rcases hd' with rd | rd <;> subst e <;> subst d
  · exact ne rfl
  · change (p.1 a).val = ((p.1+step a : Site n) a).val at same
    omega
  · change ((p.1+step a : Site n) a).val = (p.1 a).val at same
    omega
  · exact ne rfl

/-- Temporal height increments are exactly the values carried by
the three direction labels. -/
theorem continuum_column_move_height
    (a : Axis) (hn : 2 ≤ n.val) (U V : Config G n)
    (C : Finset (Face (Per n))) (openFaces : ∀ p ∈ C, (p.1 a).val+1 < n.val)
    (e : Edge (Site n)) (k : Face (Per n) × Edge (Site n) × Option Bool)
    (hk : k ∈ continuumColumnMoves a
      (unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
        (fixT (continuumTemporalForest a hn).T V)) C e) :
    ((k.2.1.1 a).val : ℝ) - ((e.1 a).val : ℝ) =
      match k.2.2 with | none => 0 | some true => 1 | some false => -1 := by
  obtain ⟨hp,he,hd,_,dir⟩ := (mem_continuum_column_moves a _ C e k).mp hk
  rw [dir]
  rcases lt_trichotomy (e.1 a).val (k.2.1.1 a).val with h | h | h
  · have next := (continuum_forward_contact_data a hn k.1 (openFaces k.1 hp)
      U V e k.2.1 he hd h).2.2.2
    rw [continuumContactDirection,if_pos h]
    have next' : ((k.2.1.1 a).val : ℝ) = ((e.1 a).val : ℝ)+1 := by exact_mod_cast next
    linarith only [next']
  · rw [continuumContactDirection,if_neg (Nat.not_lt_of_ge h.ge),if_neg (Nat.not_lt_of_ge h.le)]
    exact sub_eq_zero.mpr (congrArg (fun j : ℕ => (j : ℝ)) h.symm)
  · have prev := (continuum_forward_contact_data a hn k.1 (openFaces k.1 hp)
      U V k.2.1 e hd he h).2.2.2
    rw [continuumContactDirection,if_neg (not_lt_of_gt h),if_pos h]
    have prev' : ((e.1 a).val : ℝ) = ((k.2.1.1 a).val : ℝ)+1 := by exact_mod_cast prev
    linarith only [prev']

inductive ColumnWalk {X I : Type*} (moves : X → Finset (I × X × Option Bool)) :
    X → Option Bool → X → List I → Prop where
  | nil (x : X) (last : Option Bool) : ColumnWalk moves x last x []
  | cons {x y z : X} {last next : Option Bool} {p : I} {tail : List I} :
      (p,y,next) ∈ moves x → canFollow last next = true →
      ColumnWalk moves y next z tail → ColumnWalk moves x last z (p :: tail)

private theorem contact_route_face_mem {X I : Type*} {support : I → Finset X}
    {A : Finset I} {x y : X} {word : List I} (route : ContactRoute support A x y word) :
    ∀ p ∈ word, p ∈ A := by
  induction route with
  | nil => simp
  | cons hi _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hi
    · exact ih p hp

open Foundations.Spectral.ReplicaCluster in
/-- Every reached link in the open strip has a witness represented
in the three-direction recursion, with its distinct face indices. -/
theorem continuum_reached_column_walk
    (a : Axis) (hn : 2 ≤ n.val) (U V : Config G n)
    (A : Finset (Face (Per n))) (openFaces : ∀ p ∈ A, (p.1 a).val+1 < n.val)
    (left : Finset (Edge (Site n))) (v : Edge (Site n))
    (reach : Reached (unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V)) A left v) :
    ∃ e ∈ left, ∃ l, l.Nodup ∧ ColumnWalk
      (continuumColumnMoves a (unmatchedPlaquetteSupport
        (fixT (continuumTemporalForest a hn).T U) (fixT (continuumTemporalForest a hn).T V)) A)
        e none v l := by
  let support := unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
    (fixT (continuumTemporalForest a hn).T V)
  change Reached support A left v at reach
  obtain ⟨e,he,l,hroute,nd⟩ := reached_simple_contact_route reach
  have convertRoute {x y : Edge (Site n)} {word : List (Face (Per n))}
      (route : ContactRoute support A x y word) (distinct : word.Nodup) (last : Option Bool)
      (first : ∀ p ∈ word, ∀ z ∈ support p, x ∈ support p →
        canFollow last (continuumContactDirection a x z) = true) :
      ∃ trimmed : List (Face (Per n)), trimmed.Sublist word ∧
        ColumnWalk (continuumColumnMoves a support A) x last y trimmed := by
    induction route generalizing last with
    | nil x => exact ⟨[],List.Sublist.refl _,.nil x last⟩
    | @cons x w y p tail hp hx hw route ih =>
      have nd := List.nodup_cons.mp distinct
      by_cases stationary : w = x
      · subst w
        obtain ⟨trimmed,sub,walk⟩ := ih nd.2 last
          (fun q hq z hz h => first q (List.mem_cons_of_mem _ hq) z hz h)
        exact ⟨trimmed,sub.cons _,walk⟩
      · have step : (p,w,continuumContactDirection a x w) ∈ continuumColumnMoves a support A x :=
          Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hx⟩,
            Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr ⟨stationary,hw⟩,rfl⟩⟩
        obtain ⟨trimmed,sub,walk⟩ := ih nd.2 (continuumContactDirection a x w) (by
          intro q hq z hz hw'
          exact continuum_contact_direction_follows a hn p q (openFaces p hp)
            (openFaces q (contact_route_face_mem route q hq)) (fun h => nd.1 (h.symm ▸ hq))
            U V x w z hx hw hw' hz)
        exact ⟨p::trimmed,sub.cons_cons _,.cons step (first p List.mem_cons_self w hw hx) walk⟩
  obtain ⟨trimmed,sub,walk⟩ := convertRoute hroute nd none (fun _ _ _ _ _ => rfl)
  exact ⟨e,he,trimmed,sub.nodup nd,walk⟩

/-- The earlier degree cap of 96 can be reduced to 19 using the
transverse-axis incidence count. The centre link is counted just once. -/
theorem wilson_adj_card_nineteen (e : Edge (Site n)) [DecidablePred (adj e)] :
    (Finset.univ.filter (adj e)).card ≤ 19 := by
  classical
  let rest := (through e).biUnion fun p => (plaquetteSupport p).erase e
  have sub : Finset.univ.filter (adj e) ⊆ insert e rest := by
    intro d hd
    obtain ⟨p,hp,k,hk⟩ := adj_symm (Finset.mem_filter.mp hd).2
    by_cases hde : d = e
    · exact Finset.mem_insert.mpr (Or.inl hde)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨p,hp,Finset.mem_erase.mpr ⟨hde,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩⟩⟩))
  have cap : rest.card ≤ (through e).card * 3 := by
    apply Finset.card_biUnion_le_card_mul
    intro p hp
    have he : e ∈ plaquetteSupport p := by
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    have four : (plaquetteSupport p).card ≤ 4 := Finset.card_image_le.trans (by simp)
    rw [Finset.card_erase_of_mem he]
    omega
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by
    have six := wilson_through_card_six e
    omega))


end
end Foundations.Substitutions.WilsonTick.Orient
