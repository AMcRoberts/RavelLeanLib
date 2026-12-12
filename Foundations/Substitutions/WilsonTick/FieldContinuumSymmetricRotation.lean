import Foundations.Substitutions.WilsonTick.FieldContinuumRotationCollar

/-! The inverse rotation cancels the term linear in a symmetric
edit of a Wilson plaquette. This produces an action bound in squared
chords before averaging over the Gibbs field. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Orient Bridge Doeblin
open scoped Quaternion ENNReal

noncomputable section

private def QuaternionEdit (d : ℝ) (x p m : ℍ[ℝ]) : Prop :=
  ‖x‖ = 1 ∧ ‖p‖ = 1 ∧ ‖m‖ = 1 ∧
    ‖p-x‖ ≤ d ∧ ‖m-x‖ ≤ d ∧ ‖p+m-x-x‖ ≤ d^2

private theorem quaternion_edit_mul {d e : ℝ} {x p m y q l : ℍ[ℝ]}
    (hx : QuaternionEdit d x p m) (hy : QuaternionEdit e y q l) :
    QuaternionEdit (d+e) (x*y) (p*q) (m*l) := by
  obtain ⟨xn,pn,mn,dp,dm,dc⟩ := hx
  obtain ⟨yn,qn,ln,eq,el,ec⟩ := hy
  have d0 := (norm_nonneg _).trans dp
  have e0 := (norm_nonneg _).trans eq
  have first (u v : ℍ[ℝ]) (un : ‖u‖ = 1)
      (du : ‖u-x‖ ≤ d) (ev : ‖v-y‖ ≤ e) : ‖u*v-x*y‖ ≤ d+e := by
    have E : u*v-x*y = (u-x)*y + u*(v-y) := by noncomm_ring
    rw [E]
    exact (norm_add_le _ _).trans (by simpa only [norm_mul,yn,un,mul_one,one_mul] using add_le_add du ev)
  refine ⟨by rw [norm_mul,xn,yn,mul_one],by rw [norm_mul,pn,qn,mul_one],
    by rw [norm_mul,mn,ln,mul_one],first p q pn dp eq,first m l mn dm el,?_⟩
  have expansion : p*q+m*l-x*y-x*y =
      ((p+m-x-x)*y + x*(q+l-y-y)) + ((p-x)*(q-y) + (m-x)*(l-y)) := by noncomm_ring
  rw [expansion]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  simp only [norm_mul,xn,yn,mul_one,one_mul]
  have a := mul_le_mul dp eq (norm_nonneg _) d0
  have b := mul_le_mul dm el (norm_nonneg _) d0
  nlinarith only [dc,ec,a,b]

private theorem quaternion_edit_star {d : ℝ} {x p m : ℍ[ℝ]} (h : QuaternionEdit d x p m) :
    QuaternionEdit d (star x) (star p) (star m) := by
  unfold QuaternionEdit at *
  simpa only [← star_sub,← star_add,norm_star] using h

private theorem lift_symmetric_factor (g r : SUtwo.El) :
    QuaternionEdit ‖(lift r : ℍ[ℝ])-1‖ (lift g : ℍ[ℝ])
      (lift (r*g) : ℍ[ℝ]) (lift (r⁻¹*g) : ℍ[ℝ]) := by
  let x : ℍ[ℝ] := lift g
  let z : ℍ[ℝ] := lift r
  have zn : ‖z‖ = 1 := lift_norm _
  have xn : ‖x‖ = 1 := lift_norm _
  have re0 : 0 ≤ 2-2*z.re := by rw [← norm_sub_one_sq z zn]; positivity
  have centered : z + star z - 1 - 1 = ((-(2-2*z.re) : ℝ) : ℍ[ℝ]) := by
    ext <;> (simp <;> ring)
  have negChord : ‖star z - 1‖ = ‖z - 1‖ := by
    rw [← star_one (R := ℍ[ℝ]),← star_sub,norm_star,star_one]
  simp only [lift_mul,lift_inv]
  change QuaternionEdit ‖z-1‖ x (z*x) (star z*x)
  refine ⟨xn,by rw [norm_mul,zn,xn,mul_one],by rw [norm_mul,norm_star,zn,xn,mul_one],?_,?_,?_⟩
  · rw [show z*x-x = (z-1)*x by noncomm_ring,norm_mul,xn,mul_one]
  · rw [show star z*x-x = (star z-1)*x by noncomm_ring,norm_mul,xn,mul_one,negChord]
  · rw [show z*x+star z*x-x-x = (z+star z-1-1)*x by noncomm_ring,
      norm_mul,xn,mul_one,centered,Quaternion.norm_coe,Real.norm_eq_abs,abs_neg,abs_of_nonneg re0,
      norm_sub_one_sq z zn]

theorem symmetric_link_chord (g r : SUtwo.El) :
    ‖(lift (r*g) : ℍ[ℝ]) + (lift (r⁻¹*g) : ℍ[ℝ]) -
      (lift g : ℍ[ℝ]) - (lift g : ℍ[ℝ])‖ ≤ ‖(lift r : ℍ[ℝ])-1‖^2 :=
  (lift_symmetric_factor g r).2.2.2.2.2

private theorem su2_price_lift (g : SUtwo.El) :
    SUtwo.price g = 1 - (lift g : ℍ[ℝ]).re := by
  simpa only [Φ_lift] using price_Φ (lift g)

private theorem quaternion_re_swap (A B : ℍ[ℝ]) : (A*B).re = (B*A).re := by
  simp only [Quaternion.re_mul]
  ring

private theorem symmetric_price_from_chord {d : ℝ} {X Y Z : SUtwo.El}
    (h : QuaternionEdit d (lift X : ℍ[ℝ]) (lift Y : ℍ[ℝ]) (lift Z : ℍ[ℝ])) :
    |SUtwo.price Y + SUtwo.price Z - 2 * SUtwo.price X| ≤ d^2 := by
  let Q : ℍ[ℝ] := (lift Y : ℍ[ℝ]) + (lift Z : ℍ[ℝ]) - (lift X : ℍ[ℝ]) - (lift X : ℍ[ℝ])
  have re : inner ℝ Q (1 : ℍ[ℝ]) = Q.re := by
    simp [Quaternion.inner_def]
  have hq : |Q.re| ≤ ‖Q‖ := by
    have b := abs_real_inner_le_norm Q (1 : ℍ[ℝ])
    simpa only [re,norm_one,mul_one] using b
  have b := hq.trans h.2.2.2.2.2
  dsimp only [Q] at b
  simp only [Quaternion.re_add,Quaternion.re_sub] at b
  rw [su2_price_lift,su2_price_lift,su2_price_lift]
  have e : (1-(lift Y : ℍ[ℝ]).re)+(1-(lift Z : ℍ[ℝ]).re)-2*(1-(lift X : ℍ[ℝ]).re) =
      -((lift Y : ℍ[ℝ]).re+(lift Z : ℍ[ℝ]).re-(lift X : ℍ[ℝ]).re-(lift X : ℍ[ℝ]).re) := by ring
  rw [e,abs_neg]
  exact b


private theorem lift_symmetric_factor_right (g r : SUtwo.El) :
    QuaternionEdit ‖(lift r : ℍ[ℝ])-1‖ (lift g : ℍ[ℝ])
      (lift (g*r) : ℍ[ℝ]) (lift (g*r⁻¹) : ℍ[ℝ]) := by
  let c := g*r*g⁻¹
  have first : c*g = g*r := by unfold c; group
  have second : c⁻¹*g = g*r⁻¹ := by unfold c; group
  have norm : ‖(lift c : ℍ[ℝ])-1‖ = ‖(lift r : ℍ[ℝ])-1‖ := by
    unfold c
    simp only [lift_mul,lift_inv]
    rw [show (lift g : ℍ[ℝ])*lift r*star (lift g : ℍ[ℝ])-1 =
        (lift g : ℍ[ℝ])*((lift r : ℍ[ℝ])-1)*star (lift g : ℍ[ℝ]) by
          rw [mul_sub,mul_one,sub_mul,Quaternion.self_mul_star,
            Quaternion.normSq_eq_norm_mul_self,lift_norm]
          norm_num,
      norm_mul,norm_mul,norm_star,lift_norm,one_mul,mul_one]
  simpa only [first,second,norm] using lift_symmetric_factor g c

/-- Pair ordered corner connectors with their inverses before taking
the Wilson trace. The first variation cancels without requiring the
connectors to commute. -/
theorem ordered_four_corner_symmetric_price_le
    (A B C D p q r s : SUtwo.El) :
    |SUtwo.price (A*p*B*q*C*r*D*s) +
      SUtwo.price (A*p⁻¹*B*q⁻¹*C*r⁻¹*D*s⁻¹) -
      2*SUtwo.price (A*B*C*D)| ≤
      (‖(lift p : ℍ[ℝ])-1‖ + ‖(lift q : ℍ[ℝ])-1‖ +
        ‖(lift r : ℍ[ℝ])-1‖ + ‖(lift s : ℍ[ℝ])-1‖)^2 := by
  have e := quaternion_edit_mul
    (quaternion_edit_mul (quaternion_edit_mul (lift_symmetric_factor_right A p)
      (lift_symmetric_factor_right B q)) (lift_symmetric_factor_right C r))
    (lift_symmetric_factor_right D s)
  apply symmetric_price_from_chord
  simpa only [lift_mul,mul_assoc] using e

/-- An open temporal plaquette with its temporal links held fixed
has two spatial factors. The crude symmetric budget works even
when their two rotations do not commute. -/
theorem symmetric_open_temporal_price (X Y r s : SUtwo.El) :
    |SUtwo.price ((r*X)*(s*Y)⁻¹) + SUtwo.price ((r⁻¹*X)*(s⁻¹*Y)⁻¹) -
      2*SUtwo.price (X*Y⁻¹)| ≤
      (‖(lift r : ℍ[ℝ])-1‖ + ‖(lift s : ℍ[ℝ])-1‖)^2 := by
  apply symmetric_price_from_chord
  simpa only [lift_mul,lift_inv] using quaternion_edit_mul (lift_symmetric_factor X r)
    (quaternion_edit_star (lift_symmetric_factor Y s))

/-- Both rotated Wilson fields use the original ordered four links.
Inverting a boundary link preserves the symmetric chord estimate. -/
theorem config_symmetric_face_price {n : Side} (r X : Config SUtwo n) (p : Face (Per n)) :
    |SUtwo.price (faceValue (r*X) p) + SUtwo.price (faceValue (r⁻¹*X) p) -
      2*SUtwo.price (faceValue X p)| ≤ (∑ k : Fin 4, ‖(lift (r (flink p k)) : ℍ[ℝ])-1‖)^2 := by
  let d (k : Fin 4) := ‖(lift (r (flink p k)) : ℍ[ℝ])-1‖
  have edit (k : Fin 4) :
      QuaternionEdit (d k) (qread X p k) (qread (r*X) p k) (qread (r⁻¹*X) p k) := by
    unfold qread
    split_ifs with h
    · exact quaternion_edit_star (lift_symmetric_factor (X (flink p k)) (r (flink p k)))
    · exact lift_symmetric_factor (X (flink p k)) (r (flink p k))
  have H : QuaternionEdit (d 0 + d 1 + d 2 + d 3)
      (fq X p) (fq (r*X) p) (fq (r⁻¹*X) p) :=
    quaternion_edit_mul (quaternion_edit_mul (quaternion_edit_mul (edit 0) (edit 1)) (edit 2)) (edit 3)
  have b := H.2.2.2.2.2
  change ‖fq (r*X) p + fq (r⁻¹*X) p - fq X p - fq X p‖ ≤ _ at b
  let Q := fq (r*X) p + fq (r⁻¹*X) p - fq X p - fq X p
  have re : inner ℝ Q (1 : ℍ[ℝ]) = Q.re := by simp [Quaternion.inner_def]
  have hq : |Q.re| ≤ ‖Q‖ := by
    simpa only [re,norm_one,mul_one] using abs_real_inner_le_norm Q (1 : ℍ[ℝ])
  have eq : SUtwo.price (faceValue (r*X) p) + SUtwo.price (faceValue (r⁻¹*X) p) -
      2*SUtwo.price (faceValue X p) = -Q.re := by
    rw [price_fq,price_fq,price_fq]
    simp only [Q, Quaternion.re_add,Quaternion.re_sub]
    ring
  rw [eq,abs_neg,Fin.sum_univ_four]
  exact hq.trans b

/-- Sum the symmetric difference using the actual ordered Wilson
plaquettes. The bound is quadratic in the link rotation chords. -/
theorem config_symmetric_action_bound {n : Side} (r X : Config SUtwo n) :
    energy (r*X) + energy (r⁻¹*X) - 2*energy X ≤
      ∑ p : Face (Per n), (∑ k : Fin 4, ‖(lift (r (flink p k)) : ℍ[ℝ])-1‖)^2 := by
  unfold energy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun p _ => (le_abs_self _).trans (config_symmetric_face_price r X p))

variable {a : Axis} {n : Side}

def spatialFaceRotationChord (r : Leaf SUtwo a n) (f : SmallFace a n) : ℝ :=
  let b := f.2.val.1
  let c := f.2.val.2
  ‖(lift (r (f.1,b)) : ℍ[ℝ])-1‖ + ‖(lift (r (forward a f.1 b,c)) : ℍ[ℝ])-1‖ +
    ‖(lift (r (forward a f.1 c,b)) : ℍ[ℝ])-1‖ + ‖(lift (r (f.1,c)) : ℍ[ℝ])-1‖

private theorem circle_spatial_rotation_edit (r X : Leaf SUtwo a n) (f : SmallFace a n) :
    QuaternionEdit (spatialFaceRotationChord r f)
      (lift (smallLoop a X f) : ℍ[ℝ])
      (lift (smallLoop a (bridgeRotateLeaf r X) f) : ℍ[ℝ])
      (lift (smallLoop a (bridgeRotateLeaf r⁻¹ X) f) : ℍ[ℝ]) := by
  let b := f.2.val.1
  let c := f.2.val.2
  have H := quaternion_edit_mul
    (quaternion_edit_mul (quaternion_edit_mul
      (lift_symmetric_factor (X (f.1,b)) (r (f.1,b)))
      (lift_symmetric_factor (X (forward a f.1 b,c)) (r (forward a f.1 b,c))))
      (quaternion_edit_star (lift_symmetric_factor (X (forward a f.1 c,b)) (r (forward a f.1 c,b)))))
    (quaternion_edit_star (lift_symmetric_factor (X (f.1,c)) (r (f.1,c))))
  simpa only [spatialFaceRotationChord,smallLoop,bridgeRotateLeaf,Pi.inv_apply,lift_mul,lift_inv,b,c] using H

/-- At each spatial plaquette the symmetric action change is bounded
by the square of the sum of its four edit chords. -/
theorem circle_spatial_price_central (r X : Leaf SUtwo a n) (f : SmallFace a n) :
    |SUtwo.price (smallLoop a (bridgeRotateLeaf r X) f) +
      SUtwo.price (smallLoop a (bridgeRotateLeaf r⁻¹ X) f) -
      2*SUtwo.price (smallLoop a X f)| ≤ spatialFaceRotationChord r f ^ 2 :=
  symmetric_price_from_chord (circle_spatial_rotation_edit r X f)

theorem price_difference_le_lift_chord (U V : SUtwo.El) :
    |SUtwo.price V - SUtwo.price U| ≤ ‖(lift V : ℍ[ℝ]) - (lift U : ℍ[ℝ])‖ := by
  let q : ℍ[ℝ] := (lift V : ℍ[ℝ]) - (lift U : ℍ[ℝ])
  have h := abs_real_inner_le_norm q (1 : ℍ[ℝ])
  have e : inner ℝ q (1 : ℍ[ℝ]) = q.re := by simp [Quaternion.inner_def]
  rw [e,norm_one,mul_one] at h
  have price : SUtwo.price V - SUtwo.price U = -q.re := by
    rw [su2_price_lift,su2_price_lift]
    unfold q
    simp only [Quaternion.re_sub]
    ring
  rwa [price,abs_neg]

theorem circle_spatial_price_chord (r X : Leaf SUtwo a n) (f : SmallFace a n) :
    |SUtwo.price (smallLoop a (bridgeRotateLeaf r X) f) - SUtwo.price (smallLoop a X f)| ≤
      spatialFaceRotationChord r f :=
  (price_difference_le_lift_chord _ _).trans (circle_spatial_rotation_edit r X f).2.2.2.1

/-- For rotations in the same one-parameter subgroup, the central
temporal cost pays only the mismatch between the two ends. -/
theorem circle_temporal_price_central (r s X Y : Leaf SUtwo a n)
    (u : Thread SUtwo a n) (e : Tile a n)
    (commutes : Commute (r e) (temporalRotationAtSource u s e)) :
    |SUtwo.price (connect a (bridgeRotateLeaf r X) (bridgeRotateLeaf s Y) u e) +
      SUtwo.price (connect a (bridgeRotateLeaf r⁻¹ X) (bridgeRotateLeaf s⁻¹ Y) u e) -
      2*SUtwo.price (connect a X Y u e)| ≤
      ‖(lift (r e) : ℍ[ℝ]) - (lift (temporalRotationAtSource u s e) : ℍ[ℝ])‖^2 := by
  let A := r e
  let B := temporalRotationAtSource u s e
  let C := connect a X Y u e
  let D := B⁻¹ * A
  have eqTime : temporalRotationAtSource u s⁻¹ e = B⁻¹ := by
    change temporalRotationAtSource u s⁻¹ e = (temporalRotationAtSource u s e)⁻¹
    simp only [temporalRotationAtSource,Pi.inv_apply]
    group
  have invComm : B * A⁻¹ = D⁻¹ := by
    unfold D
    rw [mul_inv_rev,inv_inv]
    exact commutes.inv_left.symm.eq
  have p : SUtwo.price (A*C*B⁻¹) = SUtwo.price (C*D) := by
    simp only [D,su2_price_lift,lift_mul]
    have h := quaternion_re_swap (lift A : ℍ[ℝ]) ((lift C : ℍ[ℝ]) * (lift B⁻¹ : ℍ[ℝ]))
    simpa only [← mul_assoc] using congrArg (fun x : ℝ => 1-x) h
  have m : SUtwo.price (A⁻¹*C*B) = SUtwo.price (C*D⁻¹) := by
    rw [← invComm]
    simp only [su2_price_lift,lift_mul]
    have h := quaternion_re_swap (lift A⁻¹ : ℍ[ℝ]) ((lift C : ℍ[ℝ]) * (lift B : ℍ[ℝ]))
    simpa only [← mul_assoc] using congrArg (fun x : ℝ => 1-x) h
  have chord : ‖(lift D : ℍ[ℝ]) - 1‖ = ‖(lift A : ℍ[ℝ]) - (lift B : ℍ[ℝ])‖ := by
    have unit : (lift B⁻¹ : ℍ[ℝ]) * (lift B : ℍ[ℝ]) = 1 := by
      rw [← lift_mul,inv_mul_cancel,lift_one]
    unfold D
    rw [lift_mul,show (lift B⁻¹ : ℍ[ℝ]) * (lift A : ℍ[ℝ]) - 1 =
      (lift B⁻¹ : ℍ[ℝ]) * ((lift A : ℍ[ℝ]) - (lift B : ℍ[ℝ])) by
        rw [mul_sub,unit],norm_mul,lift_norm,one_mul]
  rw [circle_rotated_connector,circle_rotated_connector,eqTime,inv_inv,Pi.inv_apply]
  change |SUtwo.price (A*C*B⁻¹) + SUtwo.price (A⁻¹*C*B) - 2*SUtwo.price C| ≤ _
  rw [p,m,← chord]
  have h := quaternion_edit_star (lift_symmetric_factor C⁻¹ D⁻¹)
  have hD : ‖(lift D⁻¹ : ℍ[ℝ])-1‖ = ‖(lift D : ℍ[ℝ])-1‖ := by
    rw [lift_inv,← star_one (R := ℍ[ℝ]),← star_sub,norm_star,star_one]
  rw [hD] at h
  simp only [lift_mul,lift_inv,star_mul,star_star] at h
  exact symmetric_price_from_chord (X := C) (Y := C*D) (Z := C*D⁻¹) (by
    simpa only [lift_mul,lift_inv] using h)



theorem circle_temporal_price_chord (r s X Y : Leaf SUtwo a n)
    (u : Thread SUtwo a n) (e : Tile a n) :
    |SUtwo.price (connect a (bridgeRotateLeaf r X) (bridgeRotateLeaf s Y) u e) -
      SUtwo.price (connect a X Y u e)| ≤
      ‖(lift (r e) : ℍ[ℝ]) - (lift (temporalRotationAtSource u s e) : ℍ[ℝ])‖ := by
  let O := connect a X Y u e
  let A := r e * O * (r e)⁻¹
  let C := r e * O * (temporalRotationAtSource u s e)⁻¹
  have priceA : SUtwo.price A = SUtwo.price O := SUtwo.price_conj _ _
  have chord : ‖(lift C : ℍ[ℝ]) - (lift A : ℍ[ℝ])‖ =
      ‖(lift (r e) : ℍ[ℝ]) - (lift (temporalRotationAtSource u s e) : ℍ[ℝ])‖ := by
    unfold C A
    simp only [lift_mul,lift_inv,← mul_sub,norm_mul,lift_norm,one_mul,← star_sub,norm_star]
    exact norm_sub_rev _ _
  rw [circle_rotated_connector]
  change |SUtwo.price C - SUtwo.price O| ≤ _
  rw [← priceA,← chord]
  exact price_difference_le_lift_chord A C

def circleRotationChordBudget (r : WilsonLeafHistory a n) (F : Circle SUtwo a n) : ℝ :=
  (∑ t, ∑ f : SmallFace a n, spatialFaceRotationChord (r t) f) +
    ∑ t, ∑ e : Tile a n,
      ‖(lift (r t e) : ℍ[ℝ]) - (lift (temporalRotationAtSource (F t).2 (r (t+1)) e) : ℍ[ℝ])‖

/-- A deterministic, localized bound for the action of an edit on
one held Gibbs row. -/
theorem circle_rotation_action_chord (r : WilsonLeafHistory a n) (F : Circle SUtwo a n) :
    |energy (chain a (circleRotate r F)) - energy (chain a F)| ≤
      circleRotationChordBudget r F := by
  rw [Slice.total,Slice.total,← Finset.sum_sub_distrib]
  simp only [circleRotate]
  simp_rw [show ∀ a b c d : ℝ, a+b-(c+d) = (a-c)+(b-d) by intros; ring]
  rw [Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold potential
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun f _ => circle_spatial_price_chord (r t) (F t).1 f)
  · unfold transition
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e _ => circle_temporal_price_chord _ _ _ _ _ e)

theorem chord_rotations_commute (g : SUtwo.El) (close : ‖(lift g : ℍ[ℝ])-1‖ ≤ 1/2)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    Commute (chordRotation g close s hs) (chordRotation g close t ht) := by
  apply lift_inj
  simp only [lift_mul,lift_chord_rotation,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm (‖quaternionChord g s‖⁻¹) (‖quaternionChord g t‖⁻¹)]
  congr 1
  unfold quaternionChord
  simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul]
  rw [mul_comm s t]
  abel

/-- The transported rotations at the two ends of each open time link
come from the same quaternion chord. This is the commutation needed
in the temporal action bound. -/
theorem collar_temporal_rotations_commute (hn : 2 ≤ n.val) (x w : Leaf SUtwo a n)
    (mark : Per n) (τ : Per n → Set.Icc (0 : ℝ) 1)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2)
    (U : WilsonThreadHistory a n) (t : Per n) (openCut : t.val+1 < n.val) (e : Tile a n) :
    let r := circleCollarRotation x w mark τ close U
    Commute (r t e) (temporalRotationAtSource (U t) (r (t+1)) e) := by
  intro r
  unfold r circleCollarRotation
  rw [circle_transport_in_source_frame hn U _ t openCut]
  unfold circleTransportRotation
  let g := circleThreadFrame U t.val e.1
  let p := circleCollarProfile x w mark τ close U t e
  let q := circleCollarProfile x w mark τ close U (t+1) e
  have pq : p*q = q*p := chord_rotations_commute (circleCollarSeed x w mark U e) _ (τ t).2 (τ (t+1)).2
  change (g*p*g⁻¹)*(g*q*g⁻¹) = (g*q*g⁻¹)*(g*p*g⁻¹)
  calc
    _ = g*(p*q)*g⁻¹ := by group
    _ = g*(q*p)*g⁻¹ := by rw [pq]
    _ = _ := by group

/-- The symmetric action budget before Gibbs averaging. Spatial faces
pay squared chords and temporal plaquettes pay only profile mismatch. -/
def circleSymmetricBudget (r : WilsonLeafHistory a n) (F : Circle SUtwo a n) : ℝ :=
  (∑ t, ∑ f : SmallFace a n, spatialFaceRotationChord (r t) f ^ 2) +
    ∑ t, ∑ e : Tile a n,
      ‖(lift (r t e) : ℍ[ℝ]) - (lift (temporalRotationAtSource (F t).2 (r (t+1)) e) : ℍ[ℝ])‖^2

theorem circle_symmetric_action_bound (r : WilsonLeafHistory a n) (F : Circle SUtwo a n)
    (commute : ∀ t e, Commute (r t e) (temporalRotationAtSource (F t).2 (r (t+1)) e)) :
    energy (chain a (circleRotate r F)) + energy (chain a (circleRotate r⁻¹ F)) -
      2*energy (chain a F) ≤ circleSymmetricBudget r F := by
  rw [Slice.total,Slice.total,Slice.total]
  simp only [circleRotate,Pi.inv_apply]
  simp only [Finset.sum_add_distrib]
  unfold circleSymmetricBudget
  have sp (t : Per n) :
      potential a (bridgeRotateLeaf (r t) (F t).1) +
      potential a (bridgeRotateLeaf (r t)⁻¹ (F t).1) - 2*potential a (F t).1 ≤
      ∑ f : SmallFace a n, spatialFaceRotationChord (r t) f ^ 2 := by
    unfold potential
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun f _ => (le_abs_self _).trans
      (circle_spatial_price_central (r t) (F t).1 f)
  have tm (t : Per n) :
      transition a (bridgeRotateLeaf (r t) (F t).1)
        (bridgeRotateLeaf (r (t+1)) (F (t+1)).1) (F t).2 +
      transition a (bridgeRotateLeaf (r t)⁻¹ (F t).1)
        (bridgeRotateLeaf (r (t+1))⁻¹ (F (t+1)).1) (F t).2 -
      2*transition a (F t).1 (F (t+1)).1 (F t).2 ≤
      ∑ e : Tile a n, ‖(lift (r t e) : ℍ[ℝ]) -
        (lift (temporalRotationAtSource (F t).2 (r (t+1)) e) : ℍ[ℝ])‖^2 := by
    unfold transition
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun e _ => (le_abs_self _).trans
      (circle_temporal_price_central _ _ _ _ _ _ (commute t e))
  have S := Finset.sum_le_sum (s := (Finset.univ : Finset (Per n))) (fun t _ => sp t)
  have T := Finset.sum_le_sum (s := (Finset.univ : Finset (Per n))) (fun t _ => tm t)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at S T
  linarith only [S,T]


/-- Both ends of the periodic seam are outside the taper. This
supplies the temporal commutation on the whole actual torus. -/
theorem circle_tent_temporal_commutation (hn : 2 ≤ n.val) (x w : Leaf SUtwo a n)
    (mark : Per n) (width : ℕ) (h : 0 < width)
    (lo : width ≤ mark.val) (hi : mark.val+width < n.val)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2)
    (U : WilsonThreadHistory a n) (t : Per n) (e : Tile a n) :
    let r := circleCollarRotation x w mark (circleTentProfile mark width h) close U
    Commute (r t e) (temporalRotationAtSource (U t) (r (t+1)) e) := by
  intro r
  by_cases inside : t.val+1 < n.val
  · exact collar_temporal_rotations_commute hn x w mark _ close U t inside e
  · have tt : t.val+1 = n.val := by have v := t.val_lt; omega
    have tn : (t+1).val = 0 := by
      rw [ZMod.val_add,TorusPlaquetteOrder.val_one hn,tt,Nat.mod_self]
    have right : width+mark.val ≤ t.val := by omega
    have right' : (width : ℝ)+(mark.val : ℝ) ≤ t.val := by exact_mod_cast right
    have hR : (circleTentProfile mark width h t : ℝ) = 0 :=
      circle_tent_zero mark t width h ((by linarith only [right'] : (width : ℝ) ≤
        (t.val : ℝ)-mark.val).trans (le_abs_self _))
    have hl : (width : ℝ) ≤ mark.val := by exact_mod_cast lo
    have hL : (circleTentProfile mark width h (t+1) : ℝ) = 0 := by
      apply circle_tent_zero
      rw [tn,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
      exact hl
    rw [show r t e = 1 from circle_collar_rotation_zero x w mark _ close U t hR e,
      temporalRotationAtSource,
      show r (t+1) e = 1 from circle_collar_rotation_zero x w mark _ close U (t+1) hL e]
    exact Commute.one_left _


theorem common_mass_of_affinity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p q : X → ℝ) {c : ℝ} (hc : 0 < c)
    (p0 : ∀ x, 0 ≤ p x) (q0 : ∀ x, 0 ≤ q x)
    (pi : Integrable p μ) (qi : Integrable q μ)
    (ai : Integrable (fun x => √(p x * q x)) μ)
    {M : ℝ} (pn : ∫ x, p x ∂μ = M) (qn : ∫ x, q x ∂μ = M)
    (affinity : c*M ≤ ∫ x, √(p x*q x) ∂μ) :
    (c^2/2)*M ≤ ∫ x, min (p x) (q x) ∂μ := by
  have point (x : X) : c * √(p x*q x) ≤ min (p x) (q x) + c^2/4*(p x+q x) := by
    rw [Real.sqrt_mul (p0 x)]
    rcases le_total (p x) (q x) with order | order
    · rw [min_eq_left order]
      nlinarith only [sq_nonneg (2*√(p x)-c*√(q x)),Real.sq_sqrt (p0 x),Real.sq_sqrt (q0 x),
        mul_nonneg (sq_nonneg c) (p0 x)]
    · rw [min_eq_right order]
      nlinarith only [sq_nonneg (2*√(q x)-c*√(p x)),Real.sq_sqrt (p0 x),Real.sq_sqrt (q0 x),
        mul_nonneg (sq_nonneg c) (q0 x)]
  have I := integral_mono (ai.const_mul c) ((pi.inf qi).add ((pi.add qi).const_mul (c^2/4))) point
  simp only [Pi.add_apply,Pi.inf_apply] at I
  rw [integral_const_mul,
    integral_add (f := fun x => min (p x) (q x)) (g := fun x => c^2/4*(p x+q x))
      (pi.inf qi) ((pi.add qi).const_mul (c^2/4)),
    integral_const_mul,integral_add pi qi,pn,qn] at I
  nlinarith only [I,mul_le_mul_of_nonneg_left affinity hc.le]


/-- Symmetric acceptance depends on the geometric mean of the two
actual densities. A fixed bounded selector keeps the same mass in
both orientations. -/
theorem symmetric_weighted_density_match {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {d w : X → ℝ}
    (db : BM d) (wb : BM w) (d0 : ∀ x, 0 ≤ d x) (w0 : ∀ x, 0 ≤ w x)
    (P Q : X → X) (pPres : MeasurePreserving P μ μ) (qPres : MeasurePreserving Q μ μ)
    (fixP : ∀ x, w (P x) = w x) (fixQ : ∀ x, w (Q x) = w x)
    {c : ℝ} (hc : 0 < c) (point : ∀ x, c * d x ≤ √(d (P x) * d (Q x))) :
    (c^2/2) * (∫ x, w x * d x ∂μ) ≤ ∫ x, w x * min (d (P x)) (d (Q x)) ∂μ := by
  let p := fun x => w x * d (P x)
  let q := fun x => w x * d (Q x)
  have pb : BM p := wb.mul (Replica.bm_comp db pPres.measurable)
  have qb : BM q := wb.mul (Replica.bm_comp db qPres.measurable)
  have p0 (x) : 0 ≤ p x := mul_nonneg (w0 x) (d0 (P x))
  have q0 (x) : 0 ≤ q x := mul_nonneg (w0 x) (d0 (Q x))
  have ai : Integrable (fun x => √(p x * q x)) μ := by
    obtain ⟨U,hU⟩ := (pb.mul qb).2
    refine Integrable.of_bound ((pb.1.mul qb.1).sqrt.aestronglyMeasurable) (√U)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hU x))
  let h := fun x => w x * d x
  have mass (T : X → X) (Tp : MeasurePreserving T μ μ) (fix : ∀ x, w (T x) = w x) :
      (∫ x, w x * d (T x) ∂μ) = ∫ x, h x ∂μ := by
    have e (x) : w x * d (T x) = h (T x) := by unfold h; rw [fix]
    have hm : AEStronglyMeasurable h (μ.map T) := by
      rw [Tp.map_eq]
      exact (wb.mul db).1.aestronglyMeasurable
    simp_rw [e]
    rw [← integral_map Tp.measurable.aemeasurable hm,Tp.map_eq]
  have pp (x) : c * h x ≤ √(p x * q x) := by
    have e : p x * q x = (w x)^2 * (d (P x) * d (Q x)) := by unfold p q; ring
    rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (w0 x)]
    exact (show c * h x = w x * (c * d x) by unfold h; ring).le.trans
      (mul_le_mul_of_nonneg_left (point x) (w0 x))
  have integral := integral_mono (μ := μ) ((wb.mul db).int.const_mul c) ai pp
  rw [integral_const_mul] at integral
  have e (x) : min (p x) (q x) = w x * min (d (P x)) (d (Q x)) :=
    (mul_min_of_nonneg _ _ (w0 x)).symm
  simpa only [e] using common_mass_of_affinity p q hc p0 q0 pb.int qb.int ai
    (mass P pPres fixP) (mass Q qPres fixQ) integral

/-- The original finite Wilson Gibbs density in slice coordinates. -/
def circleGibbsDensity (β : ℝ) (F : Circle SUtwo a n) : ℝ :=
  bare β (chain a F) / partition SUtwo n β

theorem circle_gibbs_density_mass (β : ℝ) :
    ∫ F : Circle SUtwo a n, circleGibbsDensity β F ∂spread n SUtwo a = 1 := by
  have hc := chain_volume (n := n) (G := SUtwo) a
  have hm : AEStronglyMeasurable (bare β : Config SUtwo n → ℝ)
      ((spread n SUtwo a).map (chain a)) := by
    rw [hc.map_eq]
    exact (bare_cont β).aestronglyMeasurable
  unfold circleGibbsDensity
  rw [integral_div,← integral_map hc.measurable.aemeasurable hm,hc.map_eq]
  exact div_self (partition_pos β).ne'

/-- Symmetric rotations produce common mass in the original Wilson
law. The two transformed densities have their original normalization.
This is the finite matching estimate used before the survival step. -/
theorem circle_symmetric_gibbs_match {β B : ℝ} (hβ : 0 ≤ β)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r)
    (cells : ∀ F : Circle SUtwo a n, let R := r (fun t => (F t).2)
      ∀ t e, Commute (R t e) (temporalRotationAtSource (F t).2 (R (t+1)) e))
    (budget : ∀ F : Circle SUtwo a n, circleSymmetricBudget (r (fun t => (F t).2)) F ≤ B) :
    let plus := fun F => circleGibbsDensity β (circleRotateByThread r F)
    let minus := fun F => circleGibbsDensity β (circleRotateByThread (fun U => (r U)⁻¹) F)
    Real.exp (-(β*B))/2 ≤ ∫ F, min (plus F) (minus F) ∂spread n SUtwo a := by
  intro p q
  let μ := spread n SUtwo a
  let Z := partition SUtwo n β
  let c := Real.exp (-(β*B)/2)
  have Zp : 0 < Z := partition_pos β
  have cp : Continuous (circleGibbsDensity (n := n) (a := a) β) :=
    ((bare_cont β).comp (chain_cont a)).div_const _
  have pc : Continuous p := cp.comp (circle_rotate_by_thread_continuous r hr)
  have qc : Continuous q := cp.comp (circle_rotate_by_thread_continuous _ hr.inv)
  have i (f : Circle SUtwo a n → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPres (s : WilsonThreadHistory a n → WilsonLeafHistory a n) (hs : Measurable s) :
      (∫ F, circleGibbsDensity β (circleRotateByThread s F) ∂μ) = 1 := by
    have pres := circle_rotate_preserving s hs
    have hm : AEStronglyMeasurable (circleGibbsDensity β)
        (μ.map (circleRotateByThread s)) := by
      rw [pres.map_eq]
      exact cp.aestronglyMeasurable
    rw [← integral_map pres.measurable.aemeasurable hm,pres.map_eq]
    exact circle_gibbs_density_mass β
  have p0 (F : Circle SUtwo a n) : 0 ≤ p F := (div_pos (bare_pos β _) Zp).le
  have q0 (F : Circle SUtwo a n) : 0 ≤ q F := (div_pos (bare_pos β _) Zp).le
  have pt (F : Circle SUtwo a n) : c * circleGibbsDensity β F ≤ √(p F*q F) := by
    let R := r (fun t => (F t).2)
    let E := energy (chain a F)
    let Ep := energy (chain a (circleRotate R F))
    let Em := energy (chain a (circleRotate R⁻¹ F))
    have diff : Ep+Em-2*E ≤ B :=
      (circle_symmetric_action_bound R F (cells F)).trans (budget F)
    change c * (Real.exp (-β*E)/Z) ≤
      √((Real.exp (-β*Ep)/Z)*(Real.exp (-β*Em)/Z))
    rw [div_mul_div_comm,← Real.exp_add,Real.sqrt_div (Real.exp_pos _).le,
      ← Real.exp_half,← pow_two,Real.sqrt_sq Zp.le,← mul_div_assoc,← Real.exp_add]
    apply div_le_div_of_nonneg_right _ Zp.le
    exact Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left diff hβ])
  have ai := i _ (Real.continuous_sqrt.comp (pc.mul qc))
  have aff := integral_mono (i _ (cp.const_mul c)) ai pt
  rw [integral_const_mul,circle_gibbs_density_mass,mul_one] at aff
  change c ≤ ∫ F, √(p F*q F) ∂μ at aff
  have h := common_mass_of_affinity p q (c := c) (M := 1) (Real.exp_pos _) p0 q0 (i _ pc) (i _ qc) ai
    (hPres r hr.measurable) (hPres _ hr.inv.measurable) (by rw [mul_one]; exact aff)
  rw [mul_one] at h
  have e : c^2 = Real.exp (-(β*B)) := by
    unfold c
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rwa [e] at h


private def editChord (x w : Leaf SUtwo a n) (e : Tile a n) : ℝ :=
  ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ]) - 1‖

private def spatialFaceEditChord (x w : Leaf SUtwo a n) (f : SmallFace a n) : ℝ :=
  let b := f.2.val.1
  let c := f.2.val.2
  editChord x w (f.1,b) + editChord x w (forward a f.1 b,c) +
    editChord x w (forward a f.1 c,b) + editChord x w (f.1,c)

/-- The symmetric tent budget depends on its exact spatial footprint
and scalar time profile. It is independent of the field and threads. -/
def circleTentEditBudget (x w : Leaf SUtwo a n) (mark : Per n)
    (width : ℕ) (h : 0 < width) : ℝ :=
  16 * (∑ t : Per n, (circleTentProfile mark width h t : ℝ)^2) *
    (∑ f : SmallFace a n, spatialFaceEditChord x w f ^ 2) +
  16 * (∑ t : Per n, ((circleTentProfile mark width h t : ℝ) -
      (circleTentProfile mark width h (t+1) : ℝ))^2) *
    (∑ e : Tile a n, editChord x w e ^ 2)

theorem circle_tent_budget_le (hn : 2 ≤ n.val) (x w : Leaf SUtwo a n)
    (mark : Per n) (width : ℕ) (h : 0 < width)
    (lo : width ≤ mark.val) (hi : mark.val+width < n.val)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2)
    (F : Circle SUtwo a n) :
    let τ := circleTentProfile mark width h
    let r := circleCollarRotation x w mark τ close (fun t => (F t).2)
    circleSymmetricBudget r F ≤ circleTentEditBudget x w mark width h := by
  intro τ r
  let U := fun t : Per n => (F t).2
  have s (t : Per n) (f : SmallFace a n) :
      spatialFaceRotationChord (r t) f ^ 2 ≤
        16*(τ t : ℝ)^2 * spatialFaceEditChord x w f ^ 2 := by
    have b (e : Tile a n) : ‖(lift (r t e) : ℍ[ℝ])-1‖ ≤ 4*((τ t : ℝ)*editChord x w e) :=
      circle_collar_rotation_chord_from_identity x w mark τ close U t e
    have le : spatialFaceRotationChord (r t) f ≤ 4*(τ t : ℝ)*spatialFaceEditChord x w f := by
      unfold spatialFaceRotationChord spatialFaceEditChord
      linarith only [b (f.1,f.2.val.1),b (forward a f.1 f.2.val.1,f.2.val.2),
        b (forward a f.1 f.2.val.2,f.2.val.1),b (f.1,f.2.val.2)]
    have hs := pow_le_pow_left₀ (show 0 ≤ spatialFaceRotationChord (r t) f by
      unfold spatialFaceRotationChord; positivity) le 2
    exact hs.trans_eq (by ring)
  have v (t : Per n) (e : Tile a n) :
      ‖(lift (r t e) : ℍ[ℝ]) -
        (lift (temporalRotationAtSource (F t).2 (r (t+1)) e) : ℍ[ℝ])‖^2 ≤
        16*((τ t : ℝ)-(τ (t+1) : ℝ))^2 * editChord x w e^2 := by
    by_cases hc : t.val+1 < n.val
    · have d := circle_collar_rotation_increment hn x w mark τ close U t hc e
      have hh := pow_le_pow_left₀ (norm_nonneg _) d 2
      exact hh.trans_eq (by unfold editChord; rw [mul_pow,mul_pow,sq_abs]; ring)
    · have tt : t.val+1 = n.val := by have v := t.val_lt; omega
      have tn : (t+1).val = 0 := by rw [ZMod.val_add,TorusPlaquetteOrder.val_one hn,tt,Nat.mod_self]
      have rt : width+mark.val ≤ t.val := by omega
      have rt' : (width : ℝ)+(mark.val : ℝ) ≤ t.val := by exact_mod_cast rt
      have hR : (τ t : ℝ) = 0 :=
        circle_tent_zero mark t width h ((by linarith only [rt'] : (width : ℝ) ≤
          (t.val : ℝ)-mark.val).trans (le_abs_self _))
      have lb : (width : ℝ) ≤ mark.val := by exact_mod_cast lo
      have hL : (τ (t+1) : ℝ) = 0 := by
        apply circle_tent_zero
        rw [tn,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
        exact lb
      rw [show r t e = 1 from circle_collar_rotation_zero x w mark τ close U t hR e,
        temporalRotationAtSource,
        show r (t+1) e = 1 from circle_collar_rotation_zero x w mark τ close U (t+1) hL e]
      simp [hR,hL]
  unfold circleSymmetricBudget circleTentEditBudget
  apply add_le_add
  · rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [← mul_assoc,Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => s t f
  · rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [← mul_assoc,Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => v t e

/-- The concrete finite common mass for the paired taper in the
original torus Gibbs law. Neither a vacuum boundary comparison nor a
uniform bound on the unsymmetrized action enters the estimate. -/
theorem circle_tent_gibbs_match (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (x w : Leaf SUtwo a n) (mark : Per n) (width : ℕ) (h : 0 < width)
    (lo : width ≤ mark.val) (hi : mark.val+width < n.val)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2) :
    let r := circleCollarRotation x w mark (circleTentProfile mark width h) close
    let plus := fun F => circleGibbsDensity β (circleRotateByThread r F)
    let minus := fun F => circleGibbsDensity β (circleRotateByThread (fun U => (r U)⁻¹) F)
    Real.exp (-(β * circleTentEditBudget x w mark width h))/2 ≤
      ∫ F, min (plus F) (minus F) ∂spread n SUtwo a := by
  intro r plus minus
  exact circle_symmetric_gibbs_match hβ r
    (circle_collar_rotation_continuous x w mark _ close)
    (fun F => circle_tent_temporal_commutation hn x w mark width h lo hi close (fun t => (F t).2))
    (circle_tent_budget_le hn x w mark width h lo hi close)


theorem map_density_composition {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} (hT : MeasurePreserving T μ ν)
    (p : Y → ℝ≥0∞) (hp : Measurable p) :
    (μ.withDensity fun x => p (T x)).map T = ν.withDensity p := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs,withDensity_apply _ (hT.measurable hs),withDensity_apply _ hs,
    ← lintegral_indicator (hT.measurable hs),← lintegral_indicator hs,
    ← hT.lintegral_comp (hp.indicator hs)]
  refine lintegral_congr fun x => ?_
  change (T ⁻¹' s).indicator (fun y => p (T y)) x = s.indicator p (T x)
  by_cases hx : T x ∈ s <;> simp [hx,Set.indicator_of_mem,Set.indicator_of_notMem]

/-- The original Gibbs law in circle coordinates. -/
def circleGibbsLaw (a : Axis) (n : Side) (β : ℝ) : Measure (Circle SUtwo a n) :=
  (spread n SUtwo a).withDensity fun F => ENNReal.ofReal (circleGibbsDensity β F)

theorem circle_gibbs_law_is_original (β : ℝ) :
    (circleGibbsLaw a n β).map (chain a) = YM.Wilson.law SUtwo n β := by
  unfold circleGibbsLaw circleGibbsDensity YM.Wilson.law
  exact map_density_composition (chain_volume a) (YM.Wilson.weight β) (YM.Wilson.weight_meas β)

/-- Each sign returns an actual Wilson history. Their shared mass is
the pointwise smaller density after pulling both laws to the same
Haar coordinates. -/
def circlePairedRotationMass (β : ℝ)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) :
    Measure (Circle SUtwo a n × Circle SUtwo a n) :=
  ((spread n SUtwo a).withDensity fun F => ENNReal.ofReal (min
    (circleGibbsDensity β (circleRotateByThread r F))
    (circleGibbsDensity β (circleRotateByThread (fun U => (r U)⁻¹) F)))).map
      (fun F => (circleRotateByThread r F, circleRotateByThread (fun U => (r U)⁻¹) F))

theorem circle_paired_rotation_marginals (β : ℝ)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r) :
    (circlePairedRotationMass β r).map Prod.fst ≤ circleGibbsLaw a n β ∧
      (circlePairedRotationMass β r).map Prod.snd ≤ circleGibbsLaw a n β := by
  let plus := circleRotateByThread r
  let minus := circleRotateByThread (fun U => (r U)⁻¹)
  have cp := circle_rotate_by_thread_continuous r hr
  have cm := circle_rotate_by_thread_continuous _ hr.inv
  have cg : Continuous (circleGibbsDensity (n := n) (a := a) β) :=
    ((bare_cont β).comp (chain_cont a)).div_const _
  let p := fun F : Circle SUtwo a n => ENNReal.ofReal (circleGibbsDensity β F)
  let common := fun F => ENNReal.ofReal (min (circleGibbsDensity β (plus F))
    (circleGibbsDensity β (minus F)))
  have hp : Measurable p := cg.measurable.ennreal_ofReal
  have hm := (cp.prodMk cm).measurable
  let μ := spread n SUtwo a
  have P : (μ.withDensity common).map plus ≤ μ.withDensity p := by
    have mp : μ.withDensity common ≤ μ.withDensity (p ∘ plus) :=
      withDensity_mono (Filter.Eventually.of_forall fun F => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    exact (Measure.map_mono mp cp.measurable).trans_eq
      (map_density_composition (circle_rotate_preserving r hr.measurable) p hp)
  have Q : (μ.withDensity common).map minus ≤ μ.withDensity p := by
    have mq : μ.withDensity common ≤ μ.withDensity (p ∘ minus) :=
      withDensity_mono (Filter.Eventually.of_forall fun F => ENNReal.ofReal_le_ofReal (min_le_right _ _))
    exact (Measure.map_mono mq cm.measurable).trans_eq
      (map_density_composition (circle_rotate_preserving _ hr.inv.measurable) p hp)
  let pair := fun F => (plus F,minus F)
  change ((μ.withDensity common).map pair).map Prod.fst ≤ μ.withDensity p ∧
    ((μ.withDensity common).map pair).map Prod.snd ≤ μ.withDensity p
  rw [Measure.map_map measurable_fst (show Measurable pair from hm),
    Measure.map_map measurable_snd (show Measurable pair from hm)]
  exact ⟨P,Q⟩

/-- The matched branches really have the same child outside the
time collars. Both parents carry their original Gibbs marginal
domination, and the removed common mass is explicit. -/
theorem circle_tent_matched_descendants (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (x w : Leaf SUtwo a n) (mark : Per n) (width : ℕ) (h : 0 < width)
    (lo : width ≤ mark.val) (hi : mark.val+width < n.val)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2) :
    let r := circleCollarRotation x w mark (circleTentProfile mark width h) close
    let common := circlePairedRotationMass β r
    (common.map Prod.fst ≤ circleGibbsLaw a n β ∧ common.map Prod.snd ≤ circleGibbsLaw a n β) ∧
    ENNReal.ofReal (Real.exp (-(β*circleTentEditBudget x w mark width h))/2) ≤
      common Set.univ ∧
    (∀ t : Per n, (width : ℝ) ≤ |(t.val : ℝ)-mark.val| →
      ∀ᵐ pair ∂common, pair.1 t = pair.2 t) := by
  intro r common
  have hr := circle_collar_rotation_continuous x w mark (circleTentProfile mark width h) close
  have cp := circle_rotate_by_thread_continuous r hr
  have cm := circle_rotate_by_thread_continuous _ hr.inv
  have cg : Continuous (circleGibbsDensity (n := n) (a := a) β) :=
    ((bare_cont β).comp (chain_cont a)).div_const _
  let P := fun F => circleGibbsDensity β (circleRotateByThread r F)
  let Q := fun F => circleGibbsDensity β (circleRotateByThread (fun U => (r U)⁻¹) F)
  let pair := fun F => (circleRotateByThread r F,circleRotateByThread (fun U => (r U)⁻¹) F)
  have pairM : Measurable pair := (cp.prodMk cm).measurable
  refine ⟨circle_paired_rotation_marginals β r hr,?_,?_⟩
  · unfold common circlePairedRotationMass
    rw [Measure.map_apply pairM MeasurableSet.univ,Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    have ci : Integrable (fun F => min (P F) (Q F)) (spread n SUtwo a) :=
      ((cg.comp cp).min (cg.comp cm)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have nonneg (F) : 0 ≤ min (P F) (Q F) :=
      le_min (div_pos (bare_pos β _) (partition_pos β)).le
        (div_pos (bare_pos β _) (partition_pos β)).le
    rw [← ofReal_integral_eq_lintegral_ofReal ci (Filter.Eventually.of_forall nonneg)]
    exact ENNReal.ofReal_le_ofReal (circle_tent_gibbs_match hn hβ x w mark width h lo hi close)
  · intro t ht
    unfold common circlePairedRotationMass
    have eqM : MeasurableSet {q : Circle SUtwo a n × Circle SUtwo a n | q.1 t = q.2 t} :=
      measurableSet_eq_fun ((measurable_pi_apply t).comp measurable_fst)
        ((measurable_pi_apply t).comp measurable_snd)
    apply (ae_map_iff pairM.aemeasurable eqM).mpr
    apply Filter.Eventually.of_forall
    intro F
    have z (e) := circle_collar_rotation_zero x w mark (circleTentProfile mark width h) close
      (fun i => (F i).2) t (circle_tent_zero mark t width h ht) e
    change (circleRotateByThread r F) t =
      (circleRotateByThread (fun U => (r U)⁻¹) F) t
    change (bridgeRotateLeaf (r (fun i => (F i).2) t) (F t).1,(F t).2) =
      (bridgeRotateLeaf ((r (fun i => (F i).2))⁻¹ t) (F t).1,(F t).2)
    congr 1
    funext e
    change r (fun i => (F i).2) t e * (F t).1 e =
      ((r (fun i => (F i).2))⁻¹ t e) * (F t).1 e
    simp only [Pi.inv_apply]
    rw [show r (fun i => (F i).2) t e = 1 from z e,inv_one]


private theorem near_inverse_fixed {g : SUtwo.El}
    (near : ‖(lift g : ℍ[ℝ])-1‖ ≤ 1/2) (inv : g = g⁻¹) : g = 1 := by
  let z : ℍ[ℝ] := lift g
  have sq : z*z = 1 := by
    unfold z
    rw [← lift_mul]
    have e : g*g = 1 := mul_eq_one_iff_eq_inv.mpr inv
    rw [e,lift_one]
  have e : (z-1)*(z+1) = 0 := by
    calc
      _ = z*z-1 := by noncomm_ring
      _ = 0 := by rw [sq,sub_self]
  rcases mul_eq_zero.mp e with a | b
  · apply lift_inj
    rw [lift_one]
    exact sub_eq_zero.mp a
  · have hb : z = -1 := eq_neg_of_add_eq_zero_left b
    change ‖z-1‖ ≤ 1/2 at near
    have v : ‖(-1 : ℍ[ℝ])-1‖ = 2 := by
      rw [show (-1 : ℍ[ℝ])-1 = -(1+1) by abel,norm_neg,← two_smul ℝ (1 : ℍ[ℝ]),
        norm_smul,norm_one]
      norm_num
    rw [hb,v] at near
    norm_num at near

/-- With a nontrivial source edit, each accepted pair consists of
distinct marked leaves. The equality outside the collars is a genuine
match of two different parents. -/
theorem circle_tent_matched_parents_distinct {β : ℝ}
    (x w : Leaf SUtwo a n) (different : x ≠ w)
    (mark : Per n) (width : ℕ) (h : 0 < width)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2) :
    let r := circleCollarRotation x w mark (circleTentProfile mark width h) close
    ∀ᵐ pair ∂circlePairedRotationMass β r, (pair.1 mark).1 ≠ (pair.2 mark).1 := by
  intro r
  have hr := circle_collar_rotation_continuous x w mark (circleTentProfile mark width h) close
  have cp := circle_rotate_by_thread_continuous r hr
  have cm := circle_rotate_by_thread_continuous _ hr.inv
  unfold circlePairedRotationMass
  let pair := fun F => (circleRotateByThread r F,circleRotateByThread (fun U => (r U)⁻¹) F)
  have hm : Measurable pair := (cp.prodMk cm).measurable
  have eqM : MeasurableSet {q : Circle SUtwo a n × Circle SUtwo a n |
      (q.1 mark).1 = (q.2 mark).1} :=
    measurableSet_eq_fun (measurable_fst.comp ((measurable_pi_apply mark).comp measurable_fst))
      (measurable_fst.comp ((measurable_pi_apply mark).comp measurable_snd))
  apply (ae_map_iff hm.aemeasurable eqM.compl).mpr
  apply Filter.Eventually.of_forall
  intro F equal
  apply different
  funext e
  let U := fun i => (F i).2
  have edit := circle_collar_rotation_held x w mark (circleTentProfile mark width h) close
    (circle_tent_at_mark mark width h) U e
  have er : r U mark e = w e * (x e)⁻¹ :=
    (eq_mul_inv_iff_mul_eq).mpr edit
  have ee := congrFun equal e
  change r U mark e * (F mark).1 e = (r U mark e)⁻¹ * (F mark).1 e at ee
  have g1 : r U mark e = 1 := near_inverse_fixed (by rw [er]; exact close e) (mul_right_cancel ee)
  change r U mark e * x e = w e at edit
  rwa [g1,one_mul] at edit


/-- Remove the matched descendant measure from either Gibbs copy.
This is the normalized one-step mass loss used in the Pisot counting
argument, now for the two actual Wilson branches. -/
theorem circle_tent_unmatched_mass (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (x w : Leaf SUtwo a n) (mark : Per n) (width : ℕ) (h : 0 < width)
    (lo : width ≤ mark.val) (hi : mark.val+width < n.val)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2) :
    let r := circleCollarRotation x w mark (circleTentProfile mark width h) close
    let common := circlePairedRotationMass β r
    let cost := ENNReal.ofReal (Real.exp (-(β*circleTentEditBudget x w mark width h))/2)
    (circleGibbsLaw a n β - common.map Prod.fst) Set.univ ≤ 1-cost ∧
      (circleGibbsLaw a n β - common.map Prod.snd) Set.univ ≤ 1-cost := by
  intro r common cost
  have lawMass : circleGibbsLaw a n β Set.univ = 1 := by
    have e := congrArg (fun μ : Measure (Config SUtwo n) => μ Set.univ)
      (circle_gibbs_law_is_original (a := a) (n := n) β)
    rw [Measure.map_apply (chain_cont a).measurable MeasurableSet.univ,Set.preimage_univ,
      show (YM.Wilson.law SUtwo n β) Set.univ = 1 from measure_univ] at e
    exact e
  have pair := circle_tent_matched_descendants hn hβ x w mark width h lo hi close
  have : IsProbabilityMeasure (circleGibbsLaw a n β) := ⟨lawMass⟩
  have leftF : IsFiniteMeasure (common.map Prod.fst) := isFiniteMeasure_of_le _ pair.1.1
  have rightF : IsFiniteMeasure (common.map Prod.snd) := isFiniteMeasure_of_le _ pair.1.2
  constructor
  · rw [Measure.sub_apply MeasurableSet.univ pair.1.1,lawMass,
      Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ]
    exact tsub_le_tsub_left pair.2.1 _
  · rw [Measure.sub_apply MeasurableSet.univ pair.1.2,lawMass,
      Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ]
    exact tsub_le_tsub_left pair.2.1 _


/-- A fixed-window action budget for a prescribed edit. It is a
sum over the edited spatial footprint and the two collar profiles. -/
def circleTentChordBudget (x w : Leaf SUtwo a n) (mark : Per n)
    (width : ℕ) (h : 0 < width) : ℝ :=
  4 * (∑ t : Per n, (circleTentProfile mark width h t : ℝ)) *
    (∑ f : SmallFace a n, spatialFaceEditChord x w f) +
  4 * (∑ t : Per n, |(circleTentProfile mark width h t : ℝ) -
      (circleTentProfile mark width h (t+1) : ℝ)|) *
    (∑ e : Tile a n, editChord x w e)

theorem circle_tent_action_chord_bound (hn : 2 ≤ n.val) (x w : Leaf SUtwo a n)
    (mark : Per n) (width : ℕ) (h : 0 < width)
    (lo : width ≤ mark.val) (hi : mark.val+width < n.val)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2)
    (F : Circle SUtwo a n) :
    let τ := circleTentProfile mark width h
    let r := circleCollarRotation x w mark τ close (fun t => (F t).2)
    |energy (chain a (circleRotate r F)) - energy (chain a F)| ≤
      circleTentChordBudget x w mark width h := by
  intro τ r
  let U := fun t : Per n => (F t).2
  refine (circle_rotation_action_chord r F).trans ?_
  have s (t : Per n) (f : SmallFace a n) :
      spatialFaceRotationChord (r t) f ≤
        4*(τ t : ℝ)*spatialFaceEditChord x w f := by
    have b (e : Tile a n) : ‖(lift (r t e) : ℍ[ℝ])-1‖ ≤ 4*((τ t : ℝ)*editChord x w e) :=
      circle_collar_rotation_chord_from_identity x w mark τ close U t e
    unfold spatialFaceRotationChord spatialFaceEditChord
    linarith only [b (f.1,f.2.val.1),b (forward a f.1 f.2.val.1,f.2.val.2),
      b (forward a f.1 f.2.val.2,f.2.val.1),b (f.1,f.2.val.2)]
  have v (t : Per n) (e : Tile a n) :
      ‖(lift (r t e) : ℍ[ℝ]) -
        (lift (temporalRotationAtSource (F t).2 (r (t+1)) e) : ℍ[ℝ])‖ ≤
        4*|(τ t : ℝ)-(τ (t+1) : ℝ)| * editChord x w e := by
    by_cases hc : t.val+1 < n.val
    · have d := circle_collar_rotation_increment hn x w mark τ close U t hc e
      simpa only [mul_assoc,editChord,r,U] using d
    · have tt : t.val+1 = n.val := by have v := t.val_lt; omega
      have tn : (t+1).val = 0 := by rw [ZMod.val_add,TorusPlaquetteOrder.val_one hn,tt,Nat.mod_self]
      have rt : width+mark.val ≤ t.val := by omega
      have rt' : (width : ℝ)+(mark.val : ℝ) ≤ t.val := by exact_mod_cast rt
      have hR : (τ t : ℝ) = 0 :=
        circle_tent_zero mark t width h ((by linarith only [rt'] : (width : ℝ) ≤
          (t.val : ℝ)-mark.val).trans (le_abs_self _))
      have lb : (width : ℝ) ≤ mark.val := by exact_mod_cast lo
      have hL : (τ (t+1) : ℝ) = 0 := by
        apply circle_tent_zero
        rw [tn,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
        exact lb
      rw [show r t e = 1 from circle_collar_rotation_zero x w mark τ close U t hR e,
        temporalRotationAtSource,
        show r (t+1) e = 1 from circle_collar_rotation_zero x w mark τ close U (t+1) hL e]
      simp [hR,hL]
  unfold circleRotationChordBudget circleTentChordBudget
  apply add_le_add
  · rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [← mul_assoc,Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => s t f
  · rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [← mul_assoc,Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => v t e


/-- Exterior weighting can be kept throughout the matching cut.
This is the same common-mass estimate for every bounded measurable
weight fixed by both rotations, including exterior events. -/
theorem circle_symmetric_weighted_gibbs_from_action {β B : ℝ} (hβ : 0 ≤ β)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r)
    (action : ∀ F : Circle SUtwo a n, let R := r (fun t => (F t).2)
      energy (chain a (circleRotate R F)) + energy (chain a (circleRotate R⁻¹ F)) -
        2*energy (chain a F) ≤ B)
    (w : Circle SUtwo a n → ℝ) (hw : BM w) (w0 : ∀ F, 0 ≤ w F)
    (plusFixed : ∀ F, w (circleRotateByThread r F) = w F)
    (minusFixed : ∀ F, w (circleRotateByThread (fun U => (r U)⁻¹) F) = w F) :
    let μ := spread n SUtwo a
    let p := fun F => w F * circleGibbsDensity β (circleRotateByThread r F)
    let q := fun F => w F * circleGibbsDensity β (circleRotateByThread (fun U => (r U)⁻¹) F)
    Real.exp (-(β*B))/2 * (∫ F, w F * circleGibbsDensity β F ∂μ) ≤
      ∫ F, min (p F) (q F) ∂μ := by
  intro μ p q
  let Z := partition SUtwo n β
  let P := fun F : Circle SUtwo a n => w F * circleGibbsDensity β F
  let M := ∫ F, P F ∂μ
  let c := Real.exp (-(β*B)/2)
  have Zp : 0 < Z := partition_pos β
  have cG : Continuous (circleGibbsDensity (n := n) (a := a) β) :=
    ((bare_cont β).comp (chain_cont a)).div_const _
  have g0 (F : Circle SUtwo a n) : 0 ≤ circleGibbsDensity β F := div_nonneg (bare_pos β _).le Zp.le
  have gB : BM (circleGibbsDensity (a := a) (n := n) β) := by
    refine ⟨cG.measurable,Z⁻¹,fun F => ?_⟩
    rw [abs_of_nonneg (g0 F)]
    change bare β (chain a F)/Z ≤ _
    exact (div_le_div_of_nonneg_right (bare_le_one hβ _) Zp.le).trans_eq (one_div _)
  have pB : BM p := hw.mul (Replica.bm_comp gB (circle_rotate_preserving r hr.measurable).measurable)
  have qB : BM q := hw.mul (Replica.bm_comp gB (circle_rotate_preserving _ hr.inv.measurable).measurable)
  have p0 (F) : 0 ≤ p F := mul_nonneg (w0 F) (g0 _)
  have q0 (F) : 0 ≤ q F := mul_nonneg (w0 F) (g0 _)
  have pc : Integrable p μ := pB.int
  have qc : Integrable q μ := qB.int
  have mass (s : WilsonThreadHistory a n → WilsonLeafHistory a n) (hs : Measurable s)
      (fixed : ∀ F, w (circleRotateByThread s F) = w F) :
      (∫ F, w F * circleGibbsDensity β (circleRotateByThread s F) ∂μ) = M := by
    let T := circleRotateByThread s
    have pres := circle_rotate_preserving s hs
    have meas : AEStronglyMeasurable P (μ.map T) := by
      rw [pres.map_eq]
      exact (hw.1.mul gB.1).aestronglyMeasurable
    calc
      _ = ∫ F, P (T F) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun F => by simp [P,T,fixed F]
      _ = _ := by rw [← integral_map pres.measurable.aemeasurable meas,pres.map_eq]
  have ai : Integrable (fun F => √(p F*q F)) μ := by
    obtain ⟨U,hU⟩ := (pB.mul qB).2
    refine Integrable.of_bound ((pB.1.mul qB.1).sqrt.aestronglyMeasurable) (√U)
      (Eventually.of_forall fun F => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hU F))
  have point (F : Circle SUtwo a n) : c * P F ≤ √(p F*q F) := by
    let R := r fun t => (F t).2
    let E := energy (chain a F)
    let Ep := energy (chain a (circleRotate R F))
    let Em := energy (chain a (circleRotate R⁻¹ F))
    have diff : Ep+Em-2*E ≤ B := action F
    have actionBound : c * (Real.exp (-β*E)/Z) ≤ √((Real.exp (-β*Ep)/Z)*(Real.exp (-β*Em)/Z)) := by
      rw [div_mul_div_comm,← Real.exp_add,Real.sqrt_div (Real.exp_pos _).le,
        ← Real.exp_half,← pow_two,Real.sqrt_sq Zp.le,← mul_div_assoc,← Real.exp_add]
      apply div_le_div_of_nonneg_right _ Zp.le
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left diff hβ])
    change c * (w F * (Real.exp (-β*E)/Z)) ≤
      √((w F * (Real.exp (-β*Ep)/Z))*(w F * (Real.exp (-β*Em)/Z)))
    rw [show (w F * (Real.exp (-β*Ep)/Z))*(w F * (Real.exp (-β*Em)/Z)) =
        (w F)^2 * ((Real.exp (-β*Ep)/Z)*(Real.exp (-β*Em)/Z)) by ring,
      Real.sqrt_mul (sq_nonneg (w F)), Real.sqrt_sq (w0 F),mul_left_comm]
    exact mul_le_mul_of_nonneg_left actionBound (w0 F)
  have aff := integral_mono (((hw.mul gB).int (μ := μ)).const_mul c) ai point
  rw [integral_const_mul] at aff
  have result := common_mass_of_affinity p q (Real.exp_pos _) p0 q0 pc qc ai
    (mass r hr.measurable plusFixed) (mass _ hr.inv.measurable minusFixed) aff
  have e : c^2 = Real.exp (-(β*B)) := by
    unfold c
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rwa [e] at result
/-- Exterior weighting can be kept throughout the matching cut.
This is the same common-mass estimate for every bounded measurable
weight fixed by both rotations, including exterior events. -/
theorem circle_symmetric_weighted_gibbs_match {β B : ℝ} (hβ : 0 ≤ β)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r)
    (cells : ∀ F : Circle SUtwo a n, let R := r (fun t => (F t).2)
      ∀ t e, Commute (R t e) (temporalRotationAtSource (F t).2 (R (t+1)) e))
    (budget : ∀ F : Circle SUtwo a n, circleSymmetricBudget (r (fun t => (F t).2)) F ≤ B)
    (w : Circle SUtwo a n → ℝ) (hw : BM w) (w0 : ∀ F, 0 ≤ w F)
    (plusFixed : ∀ F, w (circleRotateByThread r F) = w F)
    (minusFixed : ∀ F, w (circleRotateByThread (fun U => (r U)⁻¹) F) = w F) :
    let μ := spread n SUtwo a
    let p := fun F => w F * circleGibbsDensity β (circleRotateByThread r F)
    let q := fun F => w F * circleGibbsDensity β (circleRotateByThread (fun U => (r U)⁻¹) F)
    Real.exp (-(β*B))/2 * (∫ F, w F * circleGibbsDensity β F ∂μ) ≤
      ∫ F, min (p F) (q F) ∂μ := by
  exact circle_symmetric_weighted_gibbs_from_action hβ r hr
    (fun F => (circle_symmetric_action_bound _ F (cells F)).trans (budget F))
    w hw w0 plusFixed minusFixed

/-- The common descendant pays the same fraction on every measurable
exterior event. An arbitrary exterior observation can be retained,
including the complete configuration outside a collar. -/
theorem circle_exterior_common_minorization {Y : Type*} [MeasurableSpace Y]
    {β B : ℝ} (hβ : 0 ≤ β)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r)
    (read : Circle SUtwo a n → Y) (readM : Measurable read)
    (plusFixed : ∀ F, read (circleRotateByThread r F) = read F)
    (minusFixed : ∀ F, read (circleRotateByThread (fun U => (r U)⁻¹) F) = read F)
    (action : ∀ F : Circle SUtwo a n, let R := r (fun i => (F i).2)
      energy (chain a (circleRotate R F)) + energy (chain a (circleRotate R⁻¹ F)) -
        2*energy (chain a F) ≤ B) :
    let Γ := circlePairedRotationMass β r
    let law := (circleGibbsLaw a n β).map read
    ENNReal.ofReal (Real.exp (-(β*B))/2) • law ≤ Γ.map (read ∘ Prod.fst) ∧
    Γ.map (read ∘ Prod.fst) = Γ.map (read ∘ Prod.snd) := by
  intro Γ law
  let μ := spread n SUtwo a
  let g := circleGibbsDensity (a := a) (n := n) β
  let plus := circleRotateByThread r
  let minus := circleRotateByThread (fun U => (r U)⁻¹)
  let pair := fun F => (plus F, minus F)
  let f := fun F => min (g (plus F)) (g (minus F))
  let ν := μ.withDensity (fun F => ENNReal.ofReal (f F))
  have pc : Continuous plus := circle_rotate_by_thread_continuous r hr
  have mc : Continuous minus := circle_rotate_by_thread_continuous _ hr.inv
  have gc : Continuous g := ((bare_cont β).comp (chain_cont a)).div_const _
  have fc : Continuous f := (gc.comp pc).min (gc.comp mc)
  have pairM : Measurable pair := (pc.prodMk mc).measurable
  have ep : (read ∘ Prod.fst) ∘ pair = read := funext plusFixed
  have em : (read ∘ Prod.snd) ∘ pair = read := funext minusFixed
  change _ ≤ (ν.map pair).map (read ∘ Prod.fst) ∧
    (ν.map pair).map (read ∘ Prod.fst) = (ν.map pair).map (read ∘ Prod.snd)
  rw [Measure.map_map (readM.comp measurable_fst) pairM,
    Measure.map_map (readM.comp measurable_snd) pairM, ep, em]
  refine ⟨Measure.le_iff.mpr fun A hA => ?_, rfl⟩
  let E := read ⁻¹' A
  have hE : MeasurableSet E := readM hA
  let w := E.indicator (fun _ : Circle SUtwo a n => (1 : ℝ))
  have wb : BM w := by
    refine ⟨measurable_const.indicator hE, 1, fun F => ?_⟩
    by_cases hf : F ∈ E <;> simp [w, hf, Set.indicator_of_mem, Set.indicator_of_notMem]
  have w0 (F : Circle SUtwo a n) : 0 ≤ w F := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have wfplus (F : Circle SUtwo a n) : w (plus F) = w F := by
    have e : plus F ∈ E ↔ F ∈ E := by change read (plus F) ∈ A ↔ read F ∈ A; rw [plusFixed]
    by_cases h : F ∈ E
    · rw [show w (plus F) = 1 from Set.indicator_of_mem (e.mpr h) _, show w F = 1 from Set.indicator_of_mem h _]
    · rw [show w (plus F) = 0 from Set.indicator_of_notMem (e.not.mpr h) _,
        show w F = 0 from Set.indicator_of_notMem h _]
  have wfminus (F : Circle SUtwo a n) : w (minus F) = w F := by
    have e : minus F ∈ E ↔ F ∈ E := by change read (minus F) ∈ A ↔ read F ∈ A; rw [minusFixed]
    by_cases h : F ∈ E
    · rw [show w (minus F) = 1 from Set.indicator_of_mem (e.mpr h) _, show w F = 1 from Set.indicator_of_mem h _]
    · rw [show w (minus F) = 0 from Set.indicator_of_notMem (e.not.mpr h) _,
        show w F = 0 from Set.indicator_of_notMem h _]
  have H := circle_symmetric_weighted_gibbs_from_action hβ r hr action w wb w0 wfplus wfminus
  dsimp only at H
  have ew (F : Circle SUtwo a n) (k : Circle SUtwo a n → ℝ) :
      w F * k F = E.indicator k F := by
    by_cases he : F ∈ E <;> simp [w, he, Set.indicator_of_mem, Set.indicator_of_notMem]
  have m (F : Circle SUtwo a n) :
      min (w F * g (plus F)) (w F * g (minus F)) = w F * f F :=
    (mul_min_of_nonneg _ _ (w0 F)).symm
  change Real.exp (-(β*B))/2 * (∫ F, w F * g F ∂μ) ≤
    ∫ F, min (w F * g (plus F)) (w F * g (minus F)) ∂μ at H
  simp_rw [m, ew] at H
  rw [integral_indicator hE, integral_indicator hE] at H
  have gi : Integrable g μ := gc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fi : Integrable f μ := fc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have g0 (F : Circle SUtwo a n) : 0 ≤ g F := (div_pos (bare_pos β _) (partition_pos β)).le
  have f0 (F : Circle SUtwo a n) : 0 ≤ f F := le_min (g0 _) (g0 _)
  change (ENNReal.ofReal (Real.exp (-(β*B))/2) •
    ((μ.withDensity (fun F => ENNReal.ofReal (g F))).map read)) A ≤ (ν.map read) A
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply readM hA, Measure.map_apply readM hA,
    withDensity_apply _ hE, show ν E = ∫⁻ F in E, ENNReal.ofReal (f F) ∂μ from withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal (gi.integrableOn (s := E)) (Eventually.of_forall g0),
    ← ofReal_integral_eq_lintegral_ofReal (fi.integrableOn (s := E)) (Eventually.of_forall f0),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal H


end
end Foundations.Substitutions.WilsonTick
