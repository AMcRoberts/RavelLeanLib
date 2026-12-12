import Foundations.Substitutions.WilsonTick.PairLift

/-! A signed return of a Wilson pair in three acute turns. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin Orient Bridge
open scoped Quaternion

noncomputable section

variable {n : Side} {a : Axis}

private theorem perpendicular_with_norm (m d : ℍ[ℝ]) :
    ∃ e : ℍ[ℝ], inner ℝ m e = 0 ∧ inner ℝ d e = 0 ∧ ‖e‖ = ‖d‖ := by
  classical
  let s : Finset ℍ[ℝ] := {m,d}
  let S := Submodule.span ℝ (s : Set ℍ[ℝ])
  have top : S ≠ ⊤ := by
    intro h
    have hs : Module.finrank ℝ S ≤ s.card := finrank_span_finset_le_card s
    rw [h, finrank_top, Quaternion.finrank_eq_four] at hs
    have hcap : s.card ≤ 2 := by
      unfold s
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  have notbot : Sᗮ ≠ ⊥ := fun h => top (Submodule.orthogonal_eq_bot_iff.mp h)
  have existsNonzero : ∃ e ∈ Sᗮ, e ≠ 0 := by
    by_contra! gn
    exact notbot ((Submodule.eq_bot_iff _).mpr gn)
  obtain ⟨v, hv, vne⟩ := existsNonzero
  have hm : m ∈ S := Submodule.subset_span (by simp [s])
  have hd : d ∈ S := Submodule.subset_span (by simp [s])
  have em := ((S.mem_orthogonal v).mp hv) m hm
  have ed := ((S.mem_orthogonal v).mp hv) d hd
  refine ⟨(‖d‖ / ‖v‖) • v, by rw [real_inner_smul_right, em, mul_zero],
    by rw [real_inner_smul_right, ed, mul_zero], ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_pos_iff.mpr vne).ne']

/-- Any ordered pair of unit quaternions has a three-step return to the
reverse ordering. Each seam has half the original squared difference. -/
private theorem local_acute_turn (x w : S3) :
    ∃ x₁ w₁ x₂ w₂ : S3,
      let d₀ := (x : ℍ[ℝ]) - (w : ℍ[ℝ])
      let d₁ := (x₁ : ℍ[ℝ]) - (w₁ : ℍ[ℝ])
      let d₂ := (x₂ : ℍ[ℝ]) - (w₂ : ℍ[ℝ])
      inner ℝ d₀ d₁ = ‖d₀‖ ^ 2 / 2 ∧
      inner ℝ d₁ d₂ = ‖d₀‖ ^ 2 / 2 ∧
      inner ℝ d₂ (-d₀) = ‖d₀‖ ^ 2 / 2 := by
  let m := (1/2 : ℝ) • ((x : ℍ[ℝ]) + (w : ℍ[ℝ]))
  let d := (1/2 : ℝ) • ((x : ℍ[ℝ]) - (w : ℍ[ℝ]))
  have nx : ‖(x : ℍ[ℝ])‖ = 1 := by simp
  have nw : ‖(w : ℍ[ℝ])‖ = 1 := by simp
  have ortho : inner ℝ m d = 0 := by
    unfold m d
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      inner_add_left, real_inner_self_eq_norm_sq, nx, nw]
    rw [real_inner_comm (w : ℍ[ℝ]) (x : ℍ[ℝ])]
    ring
  have size : ‖m‖ ^ 2 + ‖d‖ ^ 2 = 1 := by
    unfold m d
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      mul_pow, mul_pow, norm_add_sq_real, norm_sub_sq_real, nx, nw]
    ring
  obtain ⟨e, me, de, en⟩ := perpendicular_with_norm m d
  let c := Real.sqrt 3 / 2
  have c2 : c ^ 2 = 3/4 := by
    unfold c
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  let v (r : ℝ) := r • d + c • e
  have mv (r : ℝ) : inner ℝ m (v r) = 0 := by
    simp [v, inner_add_right, real_inner_smul_right, ortho, me]
  have vv (r s : ℝ) : inner ℝ (v r) (v s) = (r*s+c^2)*‖d‖^2 := by
    unfold v
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have ed : inner ℝ e d = 0 := (real_inner_comm d e).trans de
    rw [de, ed, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, en]
    ring
  have dv (r : ℝ) : inner ℝ d (v r) = r * ‖d‖ ^ 2 := by
    change inner ℝ d (r • d + c • e) = _
    simp only [inner_add_right, real_inner_smul_right, de, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have vd (r : ℝ) : inner ℝ (v r) d = r * ‖d‖ ^ 2 :=
    (real_inner_comm d (v r)).trans (dv r)
  have sizev (r : ℝ) (hr : r ^ 2 = 1/4) : ‖v r‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, vv, ← pow_two, hr, c2]
    ring
  have splus (r : ℝ) (hr : r ^ 2 = 1/4) : ‖m + v r‖ = 1 := by
    have h := norm_add_sq_real m (v r)
    rw [mv, sizev r hr] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith only [h,size])
  have sminus (r : ℝ) (hr : r ^ 2 = 1/4) : ‖m - v r‖ = 1 := by
    have h := norm_sub_sq_real m (v r)
    rw [mv, sizev r hr] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith only [h,size])
  let x₁ : S3 := ⟨m + v (1/2), by simpa using splus (1/2) (by norm_num)⟩
  let w₁ : S3 := ⟨m - v (1/2), by simpa using sminus (1/2) (by norm_num)⟩
  let x₂ : S3 := ⟨m + v (-1/2), by simpa using splus (-1/2) (by norm_num)⟩
  let w₂ : S3 := ⟨m - v (-1/2), by simpa using sminus (-1/2) (by norm_num)⟩
  refine ⟨x₁,w₁,x₂,w₂,?_⟩
  have h₀ : (x : ℍ[ℝ]) - (w : ℍ[ℝ]) = (2 : ℝ) • d := by
    unfold d
    rw [smul_smul]
    norm_num
  have h₁ : (x₁ : ℍ[ℝ]) - (w₁ : ℍ[ℝ]) = (2 : ℝ) • v (1/2) := by
    change m + v (1/2) - (m - v (1/2)) = _
    rw [two_smul]
    abel
  have h₂ : (x₂ : ℍ[ℝ]) - (w₂ : ℍ[ℝ]) = (2 : ℝ) • v (-1/2) := by
    change m + v (-1/2) - (m - v (-1/2)) = _
    rw [two_smul]
    abel
  simp only [h₀, h₁, h₂, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    real_inner_smul_left, real_inner_smul_right, inner_neg_right, vv, c2, dv, vd]
  exact ⟨by ring, by ring, by ring⟩

abbrev SlicePair (a : Axis) (n : Side) := Leaf SUtwo a n × Leaf SUtwo a n

def disagreementSq (p : SlicePair a n) : ℝ :=
  ∑ e, ‖(lift (p.1 e) : ℍ[ℝ]) - (lift (p.2 e) : ℍ[ℝ])‖ ^ 2

def contact (p q : SlicePair a n) : ℝ := stripContact p.1 p.2 q.1 q.2

/-- Every pair of full leaves, including pairs with disagreement on
many links, has a short chain to the opposite ordering. -/
theorem three_acute_turns (p : SlicePair a n) :
    ∃ q r : SlicePair a n,
      contact p q = disagreementSq p / 2 ∧
      contact q r = disagreementSq p / 2 ∧
      contact r p.swap = disagreementSq p / 2 := by
  classical
  choose x₁ w₁ x₂ w₂ law using fun (e : Tile a n) =>
    local_acute_turn (lift (p.1 e)) (lift (p.2 e))
  refine ⟨(fun e => Φ (x₁ e), fun e => Φ (w₁ e)),
    (fun e => Φ (x₂ e), fun e => Φ (w₂ e)), ?_, ?_, ?_⟩
  all_goals unfold contact stripContact disagreementSq
  all_goals rw [Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro e _
    simpa only [lift_Φ] using (law e).1
  · apply Finset.sum_congr rfl
    intro e _
    simpa only [lift_Φ] using (law e).2.1
  · apply Finset.sum_congr rfl
    intro e _
    simpa only [lift_Φ, Prod.fst_swap, Prod.snd_swap, neg_sub] using (law e).2.2

/-- The actual temporal-gauge pair kernel retains the forward density
times the exact rejection of the crossed seam. -/
theorem temporal_pair_contact_factor {β : ℝ} (hβ : 0 ≤ β) (p q : SlicePair a n) :
    let μ := trans n SUtwo a
    let h := top μ (heatR (G := SUtwo) (n := n) a β)
    let K := fun X Y => Slice.weight a β X Y 1
    unmatchedPair μ K h p q =
      (1 - min 1 (Real.exp (-β * contact p q))) *
        (temporalRow β p.1 q.1 * temporalRow β p.2 q.2) := by
  intro μ h K
  have e (X Y : Leaf SUtwo a n) : rowDensity μ K h X Y = temporalRow β X Y :=
    (temporal_row_ground_density β X Y).symm
  unfold unmatchedPair
  simp_rw [e, ← accepted_seam_mass hβ p.1 p.2 q.1 q.2]
  change (temporalRow β p.1 q.1 * temporalRow β p.2 q.2) -
    min 1 (Real.exp (-β * contact p q)) * (temporalRow β p.1 q.1 * temporalRow β p.2 q.2) = _
  ring

set_option maxHeartbeats 500000 in
/-- The three turns are genuine surviving edges. Their relative
weight is determined by the original discrepancy, for every pair of
Wilson leaves. -/
theorem three_temporal_surviving_turns {β : ℝ} (hβ : 0 < β) (p : SlicePair a n)
    (hne : p.1 ≠ p.2) :
    let μ := trans n SUtwo a
    let h := top μ (heatR (G := SUtwo) (n := n) a β)
    let K := fun X Y => Slice.weight a β X Y 1
    ∃ q r : SlicePair a n,
      0 < unmatchedPair μ K h p q ∧
      0 < unmatchedPair μ K h q r ∧
      0 < unmatchedPair μ K h r p.swap := by
  intro μ h K
  classical
  have ex : ∃ e, p.1 e ≠ p.2 e := by
    by_contra! no
    exact hne (funext no)
  obtain ⟨e, eNe⟩ := ex
  have lne : (lift (p.1 e) : ℍ[ℝ]) ≠ (lift (p.2 e) : ℍ[ℝ]) := by
    intro h'
    have eq := congrArg Φ (Subtype.ext h' : lift (p.1 e) = lift (p.2 e))
    exact eNe (by simpa only [Φ_lift] using eq)
  have hpos : 0 < disagreementSq p := by
    unfold disagreementSq
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr lne)))
      (Finset.single_le_sum
        (f := fun j => ‖(lift (p.1 j) : ℍ[ℝ]) - (lift (p.2 j) : ℍ[ℝ])‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ e))
  obtain ⟨q,r,h₁,h₂,h₃⟩ := three_acute_turns p
  let kh := heatR (G := SUtwo) (n := n) a β
  have hg : Ground μ kh (lam μ kh) h := heat_ground hβ.le
  have hp (Y Z : Leaf SUtwo a n) : 0 < temporalRow β Y Z := by
    unfold temporalRow temporalWeight kin evenPart
    exact div_pos (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (hg.weight.pos Z)))
      (temporalNormalizer_pos hβ.le Y)
  have positive (x y : SlicePair a n) (hxy : contact x y = disagreementSq p / 2) :
      0 < unmatchedPair μ K h x y := by
    have eq : unmatchedPair μ K h x y =
      (1 - min 1 (Real.exp (-β * contact x y))) *
        (temporalRow β x.1 y.1 * temporalRow β x.2 y.2) :=
      temporal_pair_contact_factor hβ.le x y
    rw [eq, hxy]
    have hExp : Real.exp (-β * (disagreementSq p / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (by positivity))
    rw [min_eq_right hExp.le]
    exact mul_pos (sub_pos.mpr hExp) (mul_pos (hp _ _) (hp _ _))
  exact ⟨q,r,positive p q h₁,positive q r h₂,positive r p.swap h₃⟩

/-- The temporal part of the Wilson action is exactly half the squared
chordal displacement in the common frame. -/
theorem temporal_chordal_action (X Y : Leaf SUtwo a n) :
    transition a X Y 1 = ∑ e, ‖(lift (X e) : ℍ[ℝ]) - (lift (Y e) : ℍ[ℝ])‖ ^ 2 / 2 := by
  unfold transition
  apply Finset.sum_congr rfl
  intro e _
  simp only [connect, Pi.one_apply, inv_one, mul_one]
  have h := price_Φ (lift (X e * (Y e)⁻¹))
  rw [Φ_lift, lift_mul, lift_inv] at h
  rw [h, norm_sub_sq_real, lift_norm, lift_norm, Quaternion.inner_def]
  ring

private theorem path_length_energy (v : ℕ → ℍ[ℝ]) (N : ℕ) :
    ‖v N - v 0‖ ^ 2 ≤ (N : ℝ) * ∑ j ∈ Finset.range N, ‖v (j+1) - v j‖ ^ 2 := by
  have h : ‖v N - v 0‖ ≤ ∑ j ∈ Finset.range N, ‖v (j+1) - v j‖ := by
    rw [← Finset.sum_range_sub v N]
    exact norm_sum_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have c := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
    (r := fun j => ‖v (j+1) - v j‖)
    (f := fun _ => (1 : ℝ)) (g := fun j => ‖v (j+1) - v j‖ ^ 2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using c

/-- Reversing all links with a single common-frame path has an action
cost proportional to the original full disagreement. This applies to
every choice of intermediate leaves. -/
theorem temporal_reversal_action (X W : History a n) (N : ℕ)
    (swapX : X N = W 0) (swapW : W N = X 0) :
    disagreementSq (X 0, W 0) ≤ (N : ℝ) *
      ∑ j ∈ Finset.range N, (transition a (X j) (X (j+1)) 1 +
        transition a (W j) (W (j+1)) 1) := by
  classical
  let eX := fun j (e : Tile a n) =>
    ‖(lift (X (j+1) e) : ℍ[ℝ]) - (lift (X j e) : ℍ[ℝ])‖ ^ 2
  let eW := fun j (e : Tile a n) =>
    ‖(lift (W (j+1) e) : ℍ[ℝ]) - (lift (W j e) : ℍ[ℝ])‖ ^ 2
  have hX (e : Tile a n) :
      ‖(lift (X 0 e) : ℍ[ℝ]) - (lift (W 0 e) : ℍ[ℝ])‖ ^ 2 ≤
        (N : ℝ) * ∑ j ∈ Finset.range N, eX j e := by
    have h := path_length_energy (fun j => (lift (X j e) : ℍ[ℝ])) N
    simpa only [swapX, norm_sub_rev (lift (W 0 e) : ℍ[ℝ]) (lift (X 0 e) : ℍ[ℝ])] using h
  have hW (e : Tile a n) :
      ‖(lift (X 0 e) : ℍ[ℝ]) - (lift (W 0 e) : ℍ[ℝ])‖ ^ 2 ≤
        (N : ℝ) * ∑ j ∈ Finset.range N, eW j e := by
    have h := path_length_energy (fun j => (lift (W j e) : ℍ[ℝ])) N
    simpa only [swapW] using h
  have eqX (j : ℕ) :
      transition a (X j) (X (j+1)) 1 = ∑ e, eX j e / 2 := by
    rw [temporal_chordal_action]
    exact Finset.sum_congr rfl fun e _ => by unfold eX; rw [norm_sub_rev]
  have eqW (j : ℕ) :
      transition a (W j) (W (j+1)) 1 = ∑ e, eW j e / 2 := by
    rw [temporal_chordal_action]
    exact Finset.sum_congr rfl fun e _ => by unfold eW; rw [norm_sub_rev]
  unfold disagreementSq
  simp_rw [eqX, eqW, ← Finset.sum_add_distrib, ← add_div]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  nlinarith only [hX e, hW e]

end

end Foundations.Substitutions.WilsonTick
