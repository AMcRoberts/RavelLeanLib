import Foundations.Substitutions.WilsonTick.FieldContinuumSymmetricRotation

/-! Mixed differences of the two Wilson plaquette readings across
a partial exchange. A crossing cost uses a discrepancy on each
side of the actual plaquette. -/

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Orient
open scoped Quaternion
noncomputable section

private structure MixedQuaternionBound (a b : ℝ) (x u v y : ℍ[ℝ]) : Prop where
  nx : ‖x‖ = 1
  nu : ‖u‖ = 1
  nv : ‖v‖ = 1
  ny : ‖y‖ = 1
  a₁ : ‖u-x‖ ≤ a
  a₂ : ‖y-v‖ ≤ a
  b₁ : ‖v-x‖ ≤ b
  b₂ : ‖y-u‖ ≤ b
  cross : ‖x+y-u-v‖ ≤ a*b

private theorem MixedQuaternionBound.mul {a b c d : ℝ} {x u v y X U V Y : ℍ[ℝ]}
    (h : MixedQuaternionBound a b x u v y) (H : MixedQuaternionBound c d X U V Y) :
    MixedQuaternionBound (a+c) (b+d) (x*X) (u*U) (v*V) (y*Y) := by
  have bound {r s t w : ℍ[ℝ]} {A B : ℝ} (rs : ‖r-s‖ ≤ A) (tw : ‖t-w‖ ≤ B)
      (nr : ‖r‖ = 1) (nw : ‖w‖ = 1) : ‖r*t-s*w‖ ≤ A+B := by
    rw [show r*t-s*w = (r-s)*w+r*(t-w) by noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    simpa only [norm_mul,nr,nw,mul_one,one_mul] using add_le_add rs tw
  refine ⟨by rw [norm_mul,h.nx,H.nx,mul_one],by rw [norm_mul,h.nu,H.nu,mul_one],
    by rw [norm_mul,h.nv,H.nv,mul_one],by rw [norm_mul,h.ny,H.ny,mul_one],
    bound h.a₁ H.a₁ h.nu H.nx,bound h.a₂ H.a₂ h.ny H.nv,
    bound h.b₁ H.b₁ h.nv H.nx,bound h.b₂ H.b₂ h.ny H.nu,?_⟩
  have eq : x*X + y*Y - u*U - v*V =
      ((x+y-u-v)*X + y*(X+Y-U-V)) + ((y-u)*(U-X) + (y-v)*(V-X)) := by noncomm_ring
  rw [eq]
  have ax := (norm_nonneg _).trans h.a₁
  have bx := (norm_nonneg _).trans h.b₁
  have cd := mul_le_mul h.b₂ H.a₁ (norm_nonneg _) bx
  have dc := mul_le_mul h.a₂ H.b₁ (norm_nonneg _) ax
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  simp only [norm_mul,H.nx,h.ny,mul_one,one_mul]
  nlinarith only [h.cross,H.cross,cd,dc]

private theorem MixedQuaternionBound.star {a b : ℝ} {x u v y : ℍ[ℝ]}
    (h : MixedQuaternionBound a b x u v y) :
    MixedQuaternionBound a b (star x) (star u) (star v) (star y) := by
  refine ⟨by simpa using h.nx,by simpa using h.nu,by simpa using h.nv,by simpa using h.ny,?_,?_,?_,?_,?_⟩
  · simpa only [← star_sub,norm_star] using h.a₁
  · simpa only [← star_sub,norm_star] using h.a₂
  · simpa only [← star_sub,norm_star] using h.b₁
  · simpa only [← star_sub,norm_star] using h.b₂
  · simpa only [← star_sub,← star_add,norm_star] using h.cross

variable {a : Axis} {n : Side}

/-- The spatial member at each of the four ordered plaquette slots. -/
def smallFaceMember (f : SmallFace a n) (k : Fin 4) : Tile a n :=
  ![(f.1,f.2.val.1), (forward a f.1 f.2.val.1,f.2.val.2),
    (forward a f.1 f.2.val.2,f.2.val.1), (f.1,f.2.val.2)] k

private theorem small_face_exchange_chords (B : Finset (Tile a n))
    (X Y : Leaf SUtwo a n) (f : SmallFace a n) :
    let U := fun e => if e ∈ B then Y e else X e
    let V := fun e => if e ∈ B then X e else Y e
    let d := fun e => ‖(lift (Y e) : ℍ[ℝ]) - (lift (X e) : ℍ[ℝ])‖
    let D := ∑ k : Fin 4, if smallFaceMember f k ∈ B then d (smallFaceMember f k) else 0
    let E := ∑ k : Fin 4, if smallFaceMember f k ∈ B then 0 else d (smallFaceMember f k)
    MixedQuaternionBound D E (lift (smallLoop a X f)) (lift (smallLoop a U f))
      (lift (smallLoop a V f)) (lift (smallLoop a Y f)) := by
  intro U V d D E
  let b (k : Fin 4) := if smallFaceMember f k ∈ B then d (smallFaceMember f k) else 0
  let c (k : Fin 4) := if smallFaceMember f k ∈ B then 0 else d (smallFaceMember f k)
  have ed (k : Fin 4) : MixedQuaternionBound (b k) (c k)
      (lift (X (smallFaceMember f k)) : ℍ[ℝ]) (lift (U (smallFaceMember f k)) : ℍ[ℝ])
      (lift (V (smallFaceMember f k)) : ℍ[ℝ]) (lift (Y (smallFaceMember f k)) : ℍ[ℝ]) := by
    by_cases h : smallFaceMember f k ∈ B
    · simp only [U,V,b,c,if_pos h]
      refine ⟨lift_norm _,lift_norm _,lift_norm _,lift_norm _,le_rfl,le_rfl,?_,?_,?_⟩
      · simp
      · simp
      · simp
    · simp only [U,V,b,c,if_neg h]
      refine ⟨lift_norm _,lift_norm _,lift_norm _,lift_norm _,?_,?_,le_rfl,le_rfl,?_⟩
      · simp
      · simp
      · simp [add_sub_cancel_left]
  have mixed := (((ed 0).mul (ed 1)).mul (ed 2).star).mul (ed 3).star
  simpa [D,E,b,c,Fin.sum_univ_four,smallLoop,smallFaceMember,lift_mul,lift_inv] using mixed

/-- Exact mixed price between a pair of leaves and the same pair
with the selected membership reversed. Its two sums are restricted
to the two sides of the actual plaquette. -/
theorem small_face_exchange_mixed_bound (B : Finset (Tile a n))
    (X Y : Leaf SUtwo a n) (f : SmallFace a n) :
    let U := fun e => if e ∈ B then Y e else X e
    let V := fun e => if e ∈ B then X e else Y e
    let d := fun e => ‖(lift (Y e) : ℍ[ℝ]) - (lift (X e) : ℍ[ℝ])‖
    |SUtwo.price (smallLoop a X f) + SUtwo.price (smallLoop a Y f) -
      SUtwo.price (smallLoop a U f) - SUtwo.price (smallLoop a V f)| ≤
      (∑ k : Fin 4, if smallFaceMember f k ∈ B then d (smallFaceMember f k) else 0) *
      (∑ k : Fin 4, if smallFaceMember f k ∈ B then 0 else d (smallFaceMember f k)) := by
  intro U V d
  let L : Leaf SUtwo a n → ℍ[ℝ] := fun Z => lift (smallLoop a Z f)
  have h := (small_face_exchange_chords B X Y f).cross
  let Q := L X+L Y-L U-L V
  have hre : inner ℝ Q (1 : ℍ[ℝ]) = Q.re := by simp [Quaternion.inner_def]
  have hu : |Q.re| ≤ ‖Q‖ := by
    simpa only [hre,norm_one,mul_one] using abs_real_inner_le_norm Q (1 : ℍ[ℝ])
  have price (Z : Leaf SUtwo a n) : SUtwo.price (smallLoop a Z f) = 1 - (L Z).re := by
    have h := Bridge.price_Φ (lift (smallLoop a Z f))
    simpa only [Φ_lift,L] using h
  rw [price,price,price,price]
  have eq : (1-(L X).re)+(1-(L Y).re)-(1-(L U).re)-(1-(L V).re) = -Q.re := by
    simp only [Q,Quaternion.re_add,Quaternion.re_sub]
    ring
  rw [eq,abs_neg]
  exact hu.trans h

/-- The free arc of a crossing plaquette is controlled by its original
curvature and the held arc. The two free arcs may use different gauges
at all of their interior vertices. -/
theorem wilson_two_arc_exchange_weighted_bound (u v r s : SUtwo.El) {ρ : ℝ} (ρ0 : 0 < ρ) :
    |SUtwo.price (u*r⁻¹) + SUtwo.price (v*s⁻¹) -
      SUtwo.price (v*r⁻¹) - SUtwo.price (u*s⁻¹)| ≤
    (1+ρ⁻¹)*‖(lift u : ℍ[ℝ])-lift v‖^2 + ρ*(SUtwo.price (u*r⁻¹)+SUtwo.price (v*s⁻¹)) := by
  have price (x y : SUtwo.El) :
      SUtwo.price (x*y⁻¹) = 1-inner ℝ (lift x : ℍ[ℝ]) (lift y) := by
    have h := Bridge.price_Φ (lift (x*y⁻¹))
    rw [Φ_lift,lift_mul,lift_inv] at h
    rw [h,Quaternion.inner_def]
  have sq (x y : SUtwo.El) :
      ‖(lift x : ℍ[ℝ])-lift y‖^2 = 2*SUtwo.price (x*y⁻¹) := by
    rw [norm_sub_sq_real,lift_norm,lift_norm,price]
    ring
  let d := ‖(lift u : ℍ[ℝ])-lift v‖
  let c := ‖(lift u : ℍ[ℝ])-lift r‖
  let e := ‖(lift v : ℍ[ℝ])-lift s‖
  have free : ‖(lift r : ℍ[ℝ])-lift s‖ ≤ c+d+e := by
    have hr := dist_triangle (lift r : ℍ[ℝ]) (lift u) (lift s)
    have hu := dist_triangle (lift u : ℍ[ℝ]) (lift v) (lift s)
    simp only [dist_eq_norm] at hr hu
    rw [norm_sub_rev (lift r : ℍ[ℝ]) (lift u)] at hr
    change _ ≤ c+_ at hr
    change _ ≤ d+e at hu
    linarith only [hr,hu]
  have action : SUtwo.price (u*r⁻¹) + SUtwo.price (v*s⁻¹) -
      SUtwo.price (v*r⁻¹) - SUtwo.price (u*s⁻¹) =
      -inner ℝ ((lift u : ℍ[ℝ])-lift v) ((lift r : ℍ[ℝ])-lift s) := by
    simp only [price,inner_sub_left,inner_sub_right]
    ring
  rw [action,abs_neg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  change d * _ ≤ (1+ρ⁻¹)*d^2 + ρ*(SUtwo.price (u*r⁻¹)+SUtwo.price (v*s⁻¹))
  refine (mul_le_mul_of_nonneg_left free (norm_nonneg _)).trans ?_
  have cSq : c^2 = 2*SUtwo.price (u*r⁻¹) := sq u r
  have eSq : e^2 = 2*SUtwo.price (v*s⁻¹) := sq v s
  apply le_of_mul_le_mul_left _ ρ0
  calc
    ρ*(d*(c+d+e)) ≤ ρ*d^2+d^2+(ρ*c)^2/2+(ρ*e)^2/2 := by
      nlinarith only [sq_nonneg (ρ*c-d),sq_nonneg (ρ*e-d)]
    _ = _ := by
      rw [mul_pow,mul_pow,cSq,eSq]
      field_simp [ρ0.ne']
      ring

theorem wilson_two_arc_exchange_bound (u v r s : SUtwo.El) :
    |SUtwo.price (u*r⁻¹) + SUtwo.price (v*s⁻¹) -
      SUtwo.price (v*r⁻¹) - SUtwo.price (u*s⁻¹)| ≤
    2*‖(lift u : ℍ[ℝ])-lift v‖^2 + SUtwo.price (u*r⁻¹) + SUtwo.price (v*s⁻¹) := by
  have b := wilson_two_arc_exchange_weighted_bound u v r s (ρ := 1) zero_lt_one
  norm_num at b ⊢
  linarith only [b]

private theorem wilson_price_chord_sq (x : SUtwo.El) :
    ‖(lift x : ℍ[ℝ])-1‖^2 = 2*SUtwo.price x := by
  have h := Bridge.price_Φ (lift x)
  rw [Φ_lift] at h
  rw [norm_sub_one_sq _ (lift_norm _)]
  linarith only [h]

private theorem wilson_price_change_le (x u : SUtwo.El) {D : ℝ}
    (hD : ‖(lift u : ℍ[ℝ])-lift x‖ ≤ D) :
    |SUtwo.price u-SUtwo.price x| ≤ D*‖(lift x : ℍ[ℝ])-1‖+D^2/2 := by
  let r := ‖(lift x : ℍ[ℝ])-1‖
  let s := ‖(lift u : ℍ[ℝ])-1‖
  have h := abs_norm_sub_norm_le ((lift u : ℍ[ℝ])-1) ((lift x : ℍ[ℝ])-1)
  rw [sub_sub_sub_cancel_right] at h
  have hd : |s-r| ≤ D := h.trans hD
  have sum_bound : s+r ≤ 2*r+D := by
    have hs := (le_abs_self (s-r)).trans hd
    linarith only [hs]
  have square_bound : |s^2-r^2| ≤ D*(2*r+D) := by
    rw [show s^2-r^2 = (s-r)*(s+r) by ring,abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul hd sum_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
      ((abs_nonneg _).trans hd)
  change |SUtwo.price u-SUtwo.price x| ≤ D*r+D^2/2
  have hx : r^2 = 2*SUtwo.price x := wilson_price_chord_sq x
  have hu : s^2 = 2*SUtwo.price u := wilson_price_chord_sq u
  rw [show SUtwo.price u-SUtwo.price x = (s^2-r^2)/2 by linarith only [hx,hu],
    abs_div,abs_two]
  nlinarith only [square_bound]

/-- The native curvature pays the free part of a spatial exchange for any
held mask. The held cost retains all four indexed slots in plaquette order. -/
theorem small_face_exchange_held_weighted_bound (B : Finset (Tile a n))
    (X Y : Leaf SUtwo a n) (f : SmallFace a n) {ρ : ℝ} (ρ0 : 0 < ρ) :
    let U := fun e => if e ∈ B then Y e else X e
    let V := fun e => if e ∈ B then X e else Y e
    let D := ∑ k : Fin 4, if smallFaceMember f k ∈ B then
      ‖(lift (Y (smallFaceMember f k)) : ℍ[ℝ])-lift (X (smallFaceMember f k))‖ else 0
    |SUtwo.price (smallLoop a X f) + SUtwo.price (smallLoop a Y f) -
      SUtwo.price (smallLoop a U f) - SUtwo.price (smallLoop a V f)| ≤
      (1+ρ⁻¹)*D^2 + ρ*(SUtwo.price (smallLoop a X f)+SUtwo.price (smallLoop a Y f)) := by
  intro U V D
  let x := smallLoop a X f
  let y := smallLoop a Y f
  let u := smallLoop a U f
  let v := smallLoop a V f
  let r := ‖(lift x : ℍ[ℝ])-1‖
  let s := ‖(lift y : ℍ[ℝ])-1‖
  have h := small_face_exchange_chords B X Y f
  have hu : |SUtwo.price u-SUtwo.price x| ≤ D*r+D^2/2 :=
    wilson_price_change_le x u h.a₁
  have hv : |SUtwo.price v-SUtwo.price y| ≤ D*s+D^2/2 := by
    apply wilson_price_change_le
    rw [norm_sub_rev]
    exact h.a₂
  change |SUtwo.price x+SUtwo.price y-SUtwo.price u-SUtwo.price v| ≤ _
  rw [show SUtwo.price x+SUtwo.price y-SUtwo.price u-SUtwo.price v =
    -(SUtwo.price u-SUtwo.price x+(SUtwo.price v-SUtwo.price y)) by ring,abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add hu hv).trans ?_)
  change _ ≤ (1+ρ⁻¹)*D^2+ρ*(SUtwo.price x+SUtwo.price y)
  have hx : r^2 = 2*SUtwo.price x := wilson_price_chord_sq x
  have hy : s^2 = 2*SUtwo.price y := wilson_price_chord_sq y
  apply le_of_mul_le_mul_left _ ρ0
  calc
    ρ*(D*r+D^2/2+(D*s+D^2/2)) ≤ ρ*D^2+D^2+(ρ*r)^2/2+(ρ*s)^2/2 := by
      nlinarith only [sq_nonneg (ρ*r-D),sq_nonneg (ρ*s-D)]
    _ = _ := by
      rw [mul_pow,mul_pow,hx,hy]
      field_simp [ρ0.ne']
      ring

theorem small_face_exchange_single_held_weighted_bound (B : Finset (Tile a n))
    (X Y : Leaf SUtwo a n) (f : SmallFace a n) (i : Fin 4)
    (held : ∀ k : Fin 4, smallFaceMember f k ∈ B ↔ k = i) {ρ : ℝ} (ρ0 : 0 < ρ) :
    let U := fun e => if e ∈ B then Y e else X e
    let V := fun e => if e ∈ B then X e else Y e
    |SUtwo.price (smallLoop a X f) + SUtwo.price (smallLoop a Y f) -
      SUtwo.price (smallLoop a U f) - SUtwo.price (smallLoop a V f)| ≤
      (1+ρ⁻¹)*‖(lift (X (smallFaceMember f i)) : ℍ[ℝ])-lift (Y (smallFaceMember f i))‖^2 +
      ρ*(SUtwo.price (smallLoop a X f)+SUtwo.price (smallLoop a Y f)) := by
  intro U V
  have h := small_face_exchange_held_weighted_bound B X Y f ρ0
  dsimp only at h
  simp_rw [held] at h
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true,norm_sub_rev] using h

theorem small_face_exchange_single_held_bound (B : Finset (Tile a n))
    (X Y : Leaf SUtwo a n) (f : SmallFace a n) (i : Fin 4)
    (held : ∀ k : Fin 4, smallFaceMember f k ∈ B ↔ k = i) :
    let U := fun e => if e ∈ B then Y e else X e
    let V := fun e => if e ∈ B then X e else Y e
    |SUtwo.price (smallLoop a X f) + SUtwo.price (smallLoop a Y f) -
      SUtwo.price (smallLoop a U f) - SUtwo.price (smallLoop a V f)| ≤
      2*‖(lift (X (smallFaceMember f i)) : ℍ[ℝ])-lift (Y (smallFaceMember f i))‖^2 +
      SUtwo.price (smallLoop a X f) + SUtwo.price (smallLoop a Y f) := by
  intro U V
  have h := small_face_exchange_single_held_weighted_bound B X Y f i held (ρ := 1) zero_lt_one
  dsimp only at h
  norm_num at h
  change _ ≤ _ + _ + _
  linarith only [h]

end
end Foundations.Substitutions.WilsonTick
