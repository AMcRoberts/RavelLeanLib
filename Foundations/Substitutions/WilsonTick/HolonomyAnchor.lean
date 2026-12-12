import Foundations.Substitutions.WilsonTick.Commutator

/-! Two noncommuting holonomies control the imaginary part of a common frame. -/

namespace Foundations.Substitutions.WilsonTick.SU2

open Quaternion

noncomputable section

set_option autoImplicit false

private def imagCoord (q : ℍ[ℝ]) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

/-- The plaquette mixed derivative in frames carrying both tangent directions to the same corner. -/
theorem plaquette_mixed_pair (q x y : ℍ[ℝ]) (hx : x.re = 0) (hy : y.re = 0) :
    (x * y * q).re = -imDot (q.re • x + cross q x) y := by
  simp [imDot, cross, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, hx, hy]
  ring

/-- The mixed plaquette map has a squared singular-value lower bound of `q.re ^ 2`. -/
theorem plaquette_mixed_norm (q x : ℍ[ℝ]) :
    imSq (q.re • x + cross q x) = ‖q‖ ^ 2 * imSq x - imDot q x ^ 2 := by
  rw [sq ‖q‖, ← normSq_eq_norm_mul_self, normSq_def']
  simp [imSq, imDot, cross, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

theorem plaquette_mixed_lower (q x : ℍ[ℝ]) :
    q.re ^ 2 * imSq x ≤ imSq (q.re • x + cross q x) := by
  rw [plaquette_mixed_norm, sq ‖q‖, ← normSq_eq_norm_mul_self, normSq_def']
  have h := sq_nonneg ‖cross q x‖
  rw [norm_cross_sq] at h
  simp only [imSq, imDot] at h ⊢
  linarith only [h]

/-- Lagrange's identity in a form that controls a common imaginary direction. -/
theorem two_cross_bound (u v x : ℍ[ℝ]) :
    ‖cross u v‖ ^ 2 * imSq x ≤
      (imSq u + imSq v) * (‖cross u x‖ ^ 2 + ‖cross v x‖ ^ 2) := by
  have h :
      (imSq u + imSq v) * (‖cross u x‖ ^ 2 + ‖cross v x‖ ^ 2) -
        ‖cross u v‖ ^ 2 * imSq x =
      imDot (cross u v) x ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (imagCoord u i * imagCoord (cross u x) j +
            imagCoord v i * imagCoord (cross v x) j) ^ 2 := by
    rw [norm_cross_sq u v, norm_cross_sq u x, norm_cross_sq v x]
    simp [Fin.sum_univ_three, imagCoord, imSq, imDot, cross,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    ring
  have hsum : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      (imagCoord u i * imagCoord (cross u x) j +
        imagCoord v i * imagCoord (cross v x) j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [sq_nonneg (imDot (cross u v) x)]

/-- Moving the base frame by a unit holonomy has the norm of its commutator defect. -/
theorem adjoint_defect_sq (u x : ℍ[ℝ]) (hu : ‖u‖ = 1) :
    ‖u * x * u⁻¹ - x‖ ^ 2 = 4 * ‖cross u x‖ ^ 2 := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have h : (u * x * u⁻¹ - x) * u = u * x - x * u := by
    rw [sub_mul, mul_assoc (u * x), inv_mul_cancel₀ hu0, mul_one]
  calc
    ‖u * x * u⁻¹ - x‖ ^ 2 = ‖(u * x * u⁻¹ - x) * u‖ ^ 2 := by
      rw [norm_mul, hu, mul_one]
    _ = 4 * ‖cross u x‖ ^ 2 := by
      rw [h, comm_eq_cross, norm_smul, mul_pow]; norm_num

/-- The two return holonomies give a bound in terms of their Wilson commutator deficit. -/
theorem two_holonomy_bound (u v x : ℍ[ℝ]) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    2 * (1 - (u * v * u⁻¹ * v⁻¹).re) * imSq x ≤
      (imSq u + imSq v) *
        (‖u * x * u⁻¹ - x‖ ^ 2 + ‖v * x * v⁻¹ - x‖ ^ 2) := by
  rw [deficit_cross u v hu hv, adjoint_defect_sq u x hu, adjoint_defect_sq v x hv]
  nlinarith only [two_cross_bound u v x]

/-- Adjoint transport along an oriented edge. -/
def transport (u x : ℍ[ℝ]) : ℍ[ℝ] := u * x * star u

lemma transport_dist (u x y : ℍ[ℝ]) (hu : ‖u‖ = 1) :
    ‖transport u x - transport u y‖ = ‖x - y‖ := by
  rw [transport, transport, ← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_star, hu]
  simp

/-- Each step records the edge transport and the field at its target. -/
abbrev Steps := List (ℍ[ℝ] × ℍ[ℝ])

def lastField : ℍ[ℝ] → Steps → ℍ[ℝ]
  | x, [] => x
  | _, (_, y) :: steps => lastField y steps

def walkError : ℍ[ℝ] → Steps → ℝ
  | _, [] => 0
  | x, (u, y) :: steps => ‖transport u x - y‖ + walkError y steps

/-- A witnessed walk accumulates only the local covariant discrepancies along that walk. -/
theorem walk_bound (steps : Steps) (hunit : ∀ p ∈ steps, ‖p.1‖ = 1) (x y : ℍ[ℝ]) :
    ‖steps.foldl (fun z p => transport p.1 z) x - lastField y steps‖ ≤
      ‖x - y‖ + walkError y steps := by
  induction steps generalizing x y with
  | nil => simp [lastField, walkError]
  | cons p tail ih =>
      rcases p with ⟨u, z⟩
      simp only [List.foldl_cons, lastField, walkError]
      have hu : ‖u‖ = 1 := hunit (u, z) (List.mem_cons_self)
      have htail : ∀ q ∈ tail, ‖q.1‖ = 1 := fun q hq => hunit q (List.mem_cons_of_mem _ hq)
      have hstep : ‖transport u x - z‖ ≤ ‖x - y‖ + ‖transport u y - z‖ := by
        rw [show transport u x - z =
          (transport u x - transport u y) + (transport u y - z) by abel]
        exact (norm_add_le _ _).trans_eq (by rw [transport_dist _ _ _ hu])
      exact (ih htail (transport u x) z).trans (by linarith)

/-- The product in transport order, with the last edge acting on the left. -/
def walkHol : Steps → ℍ[ℝ]
  | [] => 1
  | (u, _) :: steps => walkHol steps * u

lemma norm_walkHol (steps : Steps) (hunit : ∀ p ∈ steps, ‖p.1‖ = 1) :
    ‖walkHol steps‖ = 1 := by
  induction steps with
  | nil => simp [walkHol]
  | cons p tail ih =>
      rcases p with ⟨u, y⟩
      have hu : ‖u‖ = 1 := hunit (u, y) (List.mem_cons_self)
      have ht := ih (fun q hq => hunit q (List.mem_cons_of_mem _ hq))
      simp [walkHol, norm_mul, ht, hu]

lemma fold_transport (steps : Steps) (x : ℍ[ℝ]) :
    steps.foldl (fun z p => transport p.1 z) x = transport (walkHol steps) x := by
  induction steps generalizing x with
  | nil => simp [walkHol, transport]
  | cons p tail ih =>
      rcases p with ⟨u, y⟩
      rw [List.foldl_cons, ih, walkHol]
      simp only [transport, star_mul, mul_assoc]

/-- Any common imaginary field at two closed walks is controlled by their realized discrepancies. -/
theorem two_closed_walks (left right : Steps) (x : ℍ[ℝ])
    (hl : ∀ p ∈ left, ‖p.1‖ = 1) (hr : ∀ p ∈ right, ‖p.1‖ = 1)
    (hleft : lastField x left = x) (hright : lastField x right = x) :
    let u := walkHol left
    let v := walkHol right
    2 * (1 - (u * v * u⁻¹ * v⁻¹).re) * imSq x ≤
      (imSq u + imSq v) * (walkError x left ^ 2 + walkError x right ^ 2) := by
  dsimp
  have close (steps : Steps) (hunit : ∀ p ∈ steps, ‖p.1‖ = 1)
      (hclose : lastField x steps = x) :
      ‖walkHol steps * x * (walkHol steps)⁻¹ - x‖ ≤ walkError x steps := by
    have hb := walk_bound steps hunit x x
    rw [fold_transport, hclose, sub_self, norm_zero, zero_add] at hb
    simpa only [transport, inv_unit _ (norm_walkHol steps hunit)] using hb
  calc
    _ ≤ (imSq (walkHol left) + imSq (walkHol right)) *
          (‖walkHol left * x * (walkHol left)⁻¹ - x‖ ^ 2 +
            ‖walkHol right * x * (walkHol right)⁻¹ - x‖ ^ 2) :=
      two_holonomy_bound _ _ x (norm_walkHol left hl) (norm_walkHol right hr)
    _ ≤ _ := by
      have hnonneg (u : ℍ[ℝ]) : 0 ≤ imSq u := by unfold imSq; positivity
      gcongr
      · exact add_nonneg (hnonneg _) (hnonneg _)
      · exact close left hl hleft
      · exact close right hr hright

/-- Transport to the common base of two loops and charge only the three witnessed walks. -/
theorem transport_to_anchor (path left right : Steps) (x y : ℍ[ℝ]) (hy : y.re = 0)
    (hp : ∀ p ∈ path, ‖p.1‖ = 1) (hl : ∀ p ∈ left, ‖p.1‖ = 1)
    (hr : ∀ p ∈ right, ‖p.1‖ = 1) (hpath : lastField x path = y)
    (hleft : lastField y left = y) (hright : lastField y right = y)
    {γ : ℝ} (hγ : 0 < γ)
    (hangle : let u := walkHol left; let v := walkHol right
      γ * (imSq u + imSq v) ≤ 2 * (1 - (u * v * u⁻¹ * v⁻¹).re))
    (hnonzero : 0 < imSq (walkHol left) + imSq (walkHol right)) :
    ‖x‖ ^ 2 ≤ 2 * walkError x path ^ 2 +
      2 * (walkError y left ^ 2 + walkError y right ^ 2) / γ := by
  have hloop := two_closed_walks left right y hl hr hleft hright
  have hn : ‖y‖ ^ 2 = imSq y := by rw [norm_sq_eq, imSq, hy]; ring
  have hybound : γ * ‖y‖ ^ 2 ≤ walkError y left ^ 2 + walkError y right ^ 2 := by
    have hy0 : 0 ≤ imSq y := by rw [← hn]; positivity
    rw [hn]
    apply le_of_mul_le_mul_left _ hnonzero
    calc
      _ = (γ * (imSq (walkHol left) + imSq (walkHol right))) * imSq y := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hangle hy0).trans hloop
  have hb := walk_bound path hp x x
  rw [fold_transport, hpath, sub_self, norm_zero, zero_add] at hb
  have ht : ‖transport (walkHol path) x‖ = ‖x‖ := by
    simp [transport, norm_mul, norm_walkHol path hp]
  have hnorm : ‖x‖ ≤ walkError x path + ‖y‖ := by
    rw [← ht]
    exact (norm_le_norm_sub_add _ y).trans (add_le_add hb le_rfl)
  have hsum : 0 ≤ walkError x path + ‖y‖ := (norm_nonneg _).trans hnorm
  calc
    ‖x‖ ^ 2 ≤ (walkError x path + ‖y‖) ^ 2 := by gcongr
    _ ≤ 2 * walkError x path ^ 2 + 2 * ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg (walkError x path - ‖y‖)]
    _ ≤ _ := by
      have h := (le_div_iff₀ hγ).2 (by simpa [mul_comm] using hybound)
      rw [mul_div_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))

/-- Two realized return holonomies read every imaginary direction at
their shared base. The estimate is a lower bound on the returned
moments themselves, expressed in the common quaternion frame. -/
theorem two_return_moment_bound (u v x : ℍ[ℝ]) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x.re = 0) {γ : ℝ}
    (angle : γ * (imSq u + imSq v) ≤ 2 * (1 - (u * v * u⁻¹ * v⁻¹).re))
    (nonzero : 0 < imSq u + imSq v) :
    γ * ‖x‖ ^ 2 ≤
      -2 * (inner ℝ (transport u x - x) x + inner ℝ (transport v x - x) x) := by
  have moment (q : ℍ[ℝ]) (hq : ‖q‖ = 1) :
      ‖q * x * q⁻¹ - x‖ ^ 2 = -2 * inner ℝ (transport q x - x) x := by
    rw [inv_unit _ hq]
    change ‖transport q x - x‖ ^ 2 = _
    have norm : ‖transport q x‖ = ‖x‖ := by
      simp [transport, norm_mul, hq]
    rw [norm_sub_sq_real, norm, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  have him : imSq x = ‖x‖ ^ 2 := by rw [norm_sq_eq, imSq, hx]; ring
  have h := two_holonomy_bound u v x hu hv
  rw [him, moment u hu, moment v hv] at h
  apply le_of_mul_le_mul_left _ nonzero
  calc
    _ = (γ * (imSq u + imSq v)) * ‖x‖ ^ 2 := by ring
    _ ≤ 2 * (1 - (u * v * u⁻¹ * v⁻¹).re) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right angle (sq_nonneg _)
    _ ≤ _ := by linarith only [h]

/-- A functional on imaginary directions that annihilates both return
moment families is zero as soon as the commutator is nontrivial. -/
theorem two_return_moments_detect (u v x : ℍ[ℝ]) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x.re = 0) (angle : 0 < 1 - (u * v * u⁻¹ * v⁻¹).re)
    (nonzero : 0 < imSq u + imSq v)
    (uSilent : ∀ y : ℍ[ℝ], y.re = 0 → inner ℝ (transport u y - y) x = 0)
    (vSilent : ∀ y : ℍ[ℝ], y.re = 0 → inner ℝ (transport v y - y) x = 0) :
    x = 0 := by
  let γ := 2 * (1 - (u * v * u⁻¹ * v⁻¹).re) / (imSq u + imSq v)
  have gp : 0 < γ := div_pos (mul_pos (by norm_num) angle) nonzero
  have a : γ * (imSq u + imSq v) ≤ 2 * (1 - (u * v * u⁻¹ * v⁻¹).re) := by
    unfold γ
    rw [div_mul_cancel₀ _ nonzero.ne']
  have h := two_return_moment_bound u v x hu hv hx a nonzero
  rw [uSilent x hx, vSilent x hx, add_zero, mul_zero] at h
  have zero := (le_antisymm h (mul_nonneg gp.le (sq_nonneg _)))
  exact norm_eq_zero.mp (by
    have z := (mul_eq_zero.mp zero).resolve_left gp.ne'
    rwa [pow_two, mul_self_eq_zero] at z)

end

end Foundations.Substitutions.WilsonTick.SU2
