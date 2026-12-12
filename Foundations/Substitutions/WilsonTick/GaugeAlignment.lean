import Foundations.Substitutions.WilsonTick.HolonomyAnchor

/-! Finite relative frame alignment controlled by an adjoint transport estimate. -/

namespace Foundations.Substitutions.WilsonTick.SU2

open Quaternion

noncomputable section

set_option autoImplicit false

private lemma star_unit_mul (u : ℍ[ℝ]) (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu]
  norm_num

theorem edge_orbit_norm (u a b : ℍ[ℝ]) (hu : ‖u‖ = 1) (hb : ‖b‖ = 1) :
    ‖a * u * star b - u‖ = ‖a - transport u b‖ := by
  have hu' : u * star u = 1 := by
    simpa only [star_star] using star_unit_mul (star u) (by simpa using hu)
  have h : (a * u * star b - u) * b * star u = a - transport u b := by
    simp only [sub_mul, transport]
    rw [mul_assoc (a * u), star_unit_mul b hb, mul_one, mul_assoc a, hu', mul_one]
  rw [← h, norm_mul, norm_mul, Quaternion.norm_star, hb, hu, mul_one, mul_one]

theorem imSq_le_norm_sq (q : ℍ[ℝ]) : imSq q ≤ ‖q‖ ^ 2 := by
  rw [norm_sq_eq, imSq]
  linarith [sq_nonneg q.re]

/-- The distance of a unit frame to the centre is controlled by its imaginary part. -/
theorem center_dist_sq (g : ℍ[ℝ]) (hg : ‖g‖ = 1) :
    min (‖g - 1‖ ^ 2) (‖g + 1‖ ^ 2) ≤ 2 * imSq g := by
  have h : g.re ^ 2 + imSq g = 1 := by
    calc
      _ = ‖g‖ ^ 2 := by rw [norm_sq_eq, imSq]; ring
      _ = 1 := by rw [hg]; norm_num
  have hr : g.re ^ 2 ≤ 1 := by
    have h0 : 0 ≤ imSq g := by unfold imSq; positivity
    linarith
  have habs : |g.re| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  by_cases hs : 0 ≤ g.re
  · have h1 : g.re ≤ 1 := (le_abs_self _).trans habs
    apply (min_le_left _ _).trans
    rw [norm_sq_eq]
    simp only [Quaternion.re_sub, Quaternion.re_one, Quaternion.imI_sub, Quaternion.imI_one,
      Quaternion.imJ_sub, Quaternion.imJ_one, Quaternion.imK_sub, Quaternion.imK_one, sub_zero]
    have := mul_nonneg hs (sub_nonneg.mpr h1)
    nlinarith [show g.re ^ 2 + (g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2) = 1 from h]
  · have h0 : -1 ≤ g.re := (abs_le.mp habs).1
    apply (min_le_right _ _).trans
    rw [norm_sq_eq]
    simp only [Quaternion.re_add, Quaternion.re_one, Quaternion.imI_add, Quaternion.imI_one,
      Quaternion.imJ_add, Quaternion.imJ_one, Quaternion.imK_add, Quaternion.imK_one, add_zero]
    have := mul_nonneg (neg_nonneg.mpr (le_of_not_ge hs)) (by linarith : 0 ≤ 1 + g.re)
    nlinarith [show g.re ^ 2 + (g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2) = 1 from h]

theorem center_dist_eq (g : ℍ[ℝ]) (hg : ‖g‖ = 1) :
    min (‖g - 1‖ ^ 2) (‖g + 1‖ ^ 2) = 2 * (1 - |g.re|) := by
  have hn := norm_sq_eq g
  rw [hg] at hn
  have hm : ‖g - 1‖ ^ 2 = 2 * (1 - g.re) := by
    rw [norm_sq_eq]
    simp only [Quaternion.re_sub, Quaternion.re_one, Quaternion.imI_sub, Quaternion.imI_one,
      Quaternion.imJ_sub, Quaternion.imJ_one, Quaternion.imK_sub, Quaternion.imK_one, sub_zero]
    nlinarith
  have hp : ‖g + 1‖ ^ 2 = 2 * (1 + g.re) := by
    rw [norm_sq_eq]
    simp only [Quaternion.re_add, Quaternion.re_one, Quaternion.imI_add, Quaternion.imI_one,
      Quaternion.imJ_add, Quaternion.imJ_one, Quaternion.imK_add, Quaternion.imK_one, add_zero]
    nlinarith
  rw [hm, hp]
  by_cases hr : 0 ≤ g.re
  · rw [abs_of_nonneg hr, min_eq_left (by linarith)]
  · have hh := le_of_not_ge hr
    rw [abs_of_nonpos hh, min_eq_right (by linarith)]
    ring

theorem transport_re (u q : ℍ[ℝ]) (hu : ‖u‖ = 1) : (transport u q).re = q.re := by
  have hcyc (x y : ℍ[ℝ]) : (x * y).re = (y * x).re := by
    simp only [Quaternion.re_mul]
    ring
  rw [transport, hcyc (u * q), ← mul_assoc, star_unit_mul _ hu, one_mul]

/-- Adjacent near-central frames must have the same central sign if their
adjoint edge discrepancy is small. -/
theorem center_sign_on_edge (u a b : ℍ[ℝ]) (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hA : min (‖a - 1‖ ^ 2) (‖a + 1‖ ^ 2) ≤ 1 / 4)
    (hB : min (‖b - 1‖ ^ 2) (‖b + 1‖ ^ 2) ≤ 1 / 4)
    (he : ‖a - transport u b‖ ^ 2 < 1) : 0 ≤ a.re ↔ 0 ≤ b.re := by
  rw [center_dist_eq _ ha] at hA
  rw [center_dist_eq _ hb] at hB
  have hdiff : (a.re - b.re) ^ 2 < 1 := by
    have hw := norm_sq_eq (a - transport u b)
    rw [Quaternion.re_sub, transport_re u b hu] at hw
    nlinarith [sq_nonneg (a - transport u b).imI, sq_nonneg (a - transport u b).imJ,
      sq_nonneg (a - transport u b).imK]
  constructor
  · intro h1
    by_contra! h2
    rw [abs_of_nonneg h1] at hA
    rw [abs_of_neg h2] at hB
    nlinarith [sq_nonneg (a.re - b.re - 1)]
  · intro h2
    by_contra! h1
    rw [abs_of_neg h1] at hA
    rw [abs_of_nonneg h2] at hB
    nlinarith [sq_nonneg (b.re - a.re - 1)]

variable {Site Link : Type*} [Fintype Site] [Fintype Link]

def frameCost (src dst : Link → Site) (U V : Link → ℍ[ℝ]) (g : Site → ℍ[ℝ]) : ℝ :=
  ∑ e, ‖g (src e) * V e * star (g (dst e)) - U e‖ ^ 2

def adjointFrameEnergy (src dst : Link → Site) (U : Link → ℍ[ℝ]) (g : Site → ℍ[ℝ]) : ℝ :=
  ∑ e, imSq (g (src e) - transport (U e) (g (dst e)))

/-- Conjugating shared noise by a near-central frame only uses the two imaginary parts. -/
theorem frame_noise_defect (g y : ℍ[ℝ]) (hg : ‖g‖ = 1) :
    ‖transport g y - y‖ ^ 2 ≤ 4 * imSq g * imSq y := by
  rw [transport, ← inv_unit g hg, adjoint_defect_sq g y hg, cross_lagrange]
  nlinarith [sq_nonneg (imDot g y)]

omit [Fintype Site] in
/-- The full adjoint discrepancy of an improving frame is at most four times the
unrotated discrepancy. -/
theorem alignment_full_le (src dst : Link → Site) (U V : Link → ℍ[ℝ]) (g : Site → ℍ[ℝ])
    (hu : ∀ e, ‖U e‖ = 1) (hg : ∀ v, ‖g v‖ = 1)
    (hcost : frameCost src dst U V g ≤ ∑ e, ‖U e - V e‖ ^ 2) :
    (∑ e, ‖g (src e) - transport (U e) (g (dst e))‖ ^ 2) ≤ 4 * ∑ e, ‖U e - V e‖ ^ 2 := by
  have edge (e : Link) : ‖g (src e) - transport (U e) (g (dst e))‖ ^ 2 ≤
      2 * ‖U e - V e‖ ^ 2 + 2 * ‖g (src e) * V e * star (g (dst e)) - U e‖ ^ 2 := by
    rw [← edge_orbit_norm _ _ _ (hu e) (hg _)]
    have split : g (src e) * U e * star (g (dst e)) - U e =
        g (src e) * (U e - V e) * star (g (dst e)) +
          (g (src e) * V e * star (g (dst e)) - U e) := by
      simp only [mul_sub, sub_mul]; abel
    have h := norm_add_le (g (src e) * (U e - V e) * star (g (dst e)))
      (g (src e) * V e * star (g (dst e)) - U e)
    rw [← split, norm_mul, norm_mul, norm_star, hg, hg, one_mul, mul_one] at h
    calc
      _ ≤ (‖U e - V e‖ + ‖g (src e) * V e * star (g (dst e)) - U e‖) ^ 2 := by gcongr
      _ ≤ _ := by
        nlinarith [sq_nonneg (‖U e - V e‖ - ‖g (src e) * V e * star (g (dst e)) - U e‖)]
  calc
    _ ≤ ∑ e, (2 * ‖U e - V e‖ ^ 2 + 2 * ‖g (src e) * V e * star (g (dst e)) - U e‖ ^ 2) :=
      Finset.sum_le_sum fun e _ => edge e
    _ = 2 * (∑ e, ‖U e - V e‖ ^ 2) + 2 * frameCost src dst U V g := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, frameCost]
    _ ≤ _ := by linarith

omit [Fintype Site] in
theorem alignment_energy_le (src dst : Link → Site) (U V : Link → ℍ[ℝ]) (g : Site → ℍ[ℝ])
    (hu : ∀ e, ‖U e‖ = 1) (hg : ∀ v, ‖g v‖ = 1)
    (hcost : frameCost src dst U V g ≤ ∑ e, ‖U e - V e‖ ^ 2) :
    adjointFrameEnergy src dst U g ≤ 4 * ∑ e, ‖U e - V e‖ ^ 2 :=
  (Finset.sum_le_sum fun _ _ => imSq_le_norm_sq _).trans
    (alignment_full_le src dst U V g hu hg hcost)

/-- The adjoint gap bounds the total distance to the centre of any improving
finite alignment. No infinitesimal approximation of the frame is used. -/
theorem alignment_center_le (src dst : Link → Site) (U V : Link → ℍ[ℝ]) (g : Site → ℍ[ℝ])
    (hu : ∀ e, ‖U e‖ = 1) (hg : ∀ v, ‖g v‖ = 1)
    (hcost : frameCost src dst U V g ≤ ∑ e, ‖U e - V e‖ ^ 2)
    {γ : ℝ} (hγ : 0 < γ) (hgap : γ * (∑ v, imSq (g v)) ≤ adjointFrameEnergy src dst U g) :
    (∑ v, min (‖g v - 1‖ ^ 2) (‖g v + 1‖ ^ 2)) ≤ (8 / γ) * ∑ e, ‖U e - V e‖ ^ 2 := by
  have hm := Finset.sum_le_sum (s := (Finset.univ : Finset Site))
    (fun v _ => center_dist_sq (g v) (hg v))
  rw [← Finset.mul_sum] at hm
  have he := hgap.trans (alignment_energy_le src dst U V g hu hg hcost)
  apply le_of_mul_le_mul_right _ hγ
  calc
    (∑ v, min (‖g v - 1‖ ^ 2) (‖g v + 1‖ ^ 2)) * γ ≤ 2 * (γ * ∑ v, imSq (g v)) := by
      rw [mul_comm _ γ]
      exact (mul_le_mul_of_nonneg_left hm hγ.le).trans_eq (by ring)
    _ ≤ 2 * (4 * ∑ e, ‖U e - V e‖ ^ 2) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by field_simp; ring

/-- A sufficiently small comparison on a connected block fixes one central
sign. The sign at a specified exterior site determines it everywhere. -/
theorem alignment_single_sign (src dst : Link → Site) (U V : Link → ℍ[ℝ]) (g : Site → ℍ[ℝ])
    (base : Site) (hu : ∀ e, ‖U e‖ = 1) (hg : ∀ v, ‖g v‖ = 1)
    (hcost : frameCost src dst U V g ≤ ∑ e, ‖U e - V e‖ ^ 2)
    {γ : ℝ} (hγ : 0 < γ) (hgap : γ * (∑ v, imSq (g v)) ≤ adjointFrameEnergy src dst U g)
    (hsmall : (8 / γ) * ∑ e, ‖U e - V e‖ ^ 2 ≤ 1 / 4)
    (hclose : 4 * ∑ e, ‖U e - V e‖ ^ 2 < 1)
    (hconn : ∀ v, Relation.ReflTransGen (fun x y : Site => ∃ e,
      (x = src e ∧ y = dst e) ∨ (x = dst e ∧ y = src e)) base v) :
    ∀ v, 0 ≤ (g base).re ↔ 0 ≤ (g v).re := by
  classical
  have hnear (v : Site) : min (‖g v - 1‖ ^ 2) (‖g v + 1‖ ^ 2) ≤ 1 / 4 := by
    have hsingle : min (‖g v - 1‖ ^ 2) (‖g v + 1‖ ^ 2) ≤
        ∑ i, min (‖g i - 1‖ ^ 2) (‖g i + 1‖ ^ 2) :=
      Finset.single_le_sum (f := fun i => min (‖g i - 1‖ ^ 2) (‖g i + 1‖ ^ 2))
        (fun _ _ => le_min (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ v)
    exact hsingle.trans ((alignment_center_le src dst U V g hu hg hcost hγ hgap).trans hsmall)
  have hedge (e : Link) : 0 ≤ (g (src e)).re ↔ 0 ≤ (g (dst e)).re := by
    apply center_sign_on_edge (U e) _ _ (hu e) (hg _) (hg _) (hnear _) (hnear _)
    have hsingle : ‖g (src e) - transport (U e) (g (dst e))‖ ^ 2 ≤
        ∑ j, ‖g (src j) - transport (U j) (g (dst j))‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖g (src j) - transport (U j) (g (dst j))‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
    exact hsingle.trans_lt ((alignment_full_le src dst U V g hu hg hcost).trans_lt hclose)
  intro v
  induction hconn v with
  | refl => rfl
  | tail _ hxy ih =>
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hxy
      · exact ih.trans (hedge e)
      · exact ih.trans (hedge e).symm

/-- A central sign change is charged either to the edge discrepancy or to a
frame which lies outside the quarter-distance threshold. -/
theorem center_wall_weight (u a b : ℍ[ℝ]) (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (if (0 ≤ a.re ↔ 0 ≤ b.re) then (0 : ℝ) else 1) ≤
      ‖a - transport u b‖ ^ 2 +
        4 * (min (‖a - 1‖ ^ 2) (‖a + 1‖ ^ 2) + min (‖b - 1‖ ^ 2) (‖b + 1‖ ^ 2)) := by
  classical
  have ha0 : 0 ≤ min (‖a - 1‖ ^ 2) (‖a + 1‖ ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  have hb0 : 0 ≤ min (‖b - 1‖ ^ 2) (‖b + 1‖ ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  have he0 := sq_nonneg ‖a - transport u b‖
  by_cases hsign : 0 ≤ a.re ↔ 0 ≤ b.re
  · rw [if_pos hsign]; linarith
  · rw [if_neg hsign]
    by_cases hA : min (‖a - 1‖ ^ 2) (‖a + 1‖ ^ 2) ≤ 1 / 4
    · by_cases hB : min (‖b - 1‖ ^ 2) (‖b + 1‖ ^ 2) ≤ 1 / 4
      · have he : 1 ≤ ‖a - transport u b‖ ^ 2 :=
          le_of_not_gt fun h => hsign (center_sign_on_edge u a b hu ha hb hA hB h)
        linarith
      · linarith [lt_of_not_ge hB]
    · linarith [lt_of_not_ge hA]

end

end Foundations.Substitutions.WilsonTick.SU2
