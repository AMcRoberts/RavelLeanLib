import Foundations.Substitutions.Dynamics.NativePhaseCoupling

/-! Exact separation of original count erasure from word-order
disagreement. This applies to arbitrary legal words and substitutions;
it imposes no unit condition on the Perron root. -/

namespace PisotSpec.Subst

open Matrix Polynomial Foundations.FiniteAdelicCarrier.Fourier

variable {n : ℕ} (σ : Subst n)

/-- Two distinct original counts coalesce after some substitution depth. -/
def ErasesOriginalCounts (x y : List (Fin n)) : Prop :=
  ab x ≠ ab y ∧ ∃ r : ℕ, ab (x.flatMap (σ.iter r)) = ab (y.flatMap (σ.iter r))

/-- A word-order witness carried past the point of original count
erasure. This records the structural mechanism, independently of
whether those words form a trap. -/
def OrderedAfterCountErasure (x y : List (Fin n)) : Prop :=
  ab x ≠ ab y ∧ ∃ r : ℕ,
    ab (x.flatMap (σ.iter r)) = ab (y.flatMap (σ.iter r)) ∧
    x.flatMap (σ.iter r) ≠ y.flatMap (σ.iter r)

/-- Every power of a nonsingular original incidence is injective on
integer counts, also when the determinant is a nonunit. -/
theorem inflated_counts_eq_iff {x y : List (Fin n)} (det : σ.mat.det ≠ 0) (r : ℕ) :
    ab (x.flatMap (σ.iter r)) = ab (y.flatMap (σ.iter r)) ↔ ab x = ab y := by
  rw [iterWord_counts σ, iterWord_counts σ]
  exact (Matrix.mulVec_injective_of_det_ne_zero (M := σ.mat ^ r)
    (by rw [Matrix.det_pow]; exact pow_ne_zero _ det)).eq_iff

theorem no_original_count_erasure (det : σ.mat.det ≠ 0) (x y : List (Fin n)) :
    ¬ σ.ErasesOriginalCounts x y := by
  rintro ⟨different, r, equal⟩
  exact different ((σ.inflated_counts_eq_iff det r).mp equal)

theorem no_ordered_after_count_erasure (det : σ.mat.det ≠ 0) (x y : List (Fin n)) :
    ¬ σ.OrderedAfterCountErasure x y := by
  rintro ⟨different, r, equal, _⟩
  exact σ.no_original_count_erasure det x y ⟨different, r, equal⟩

/-- In the Pisot characteristic-polynomial setting, count erasure
between words of distinct original counts is exactly a length alias.
The alphabet power always suffices. -/
theorem count_erasure_at_dimension_iff_equal_length {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (x y : List (Fin n)) :
    ab (x.flatMap (σ.iter n)) = ab (y.flatMap (σ.iter n)) ↔ len ℓ x = len ℓ y := by
  have atDepth (w : List (Fin n)) :
      len ℓ (w.flatMap (σ.iter n)) = β ^ n * len ℓ w :=
    len_flatMap ℓ _ _ (σ.len_iter hℓ n) _
  constructor
  · intro eq
    have equalLength : len ℓ (x.flatMap (σ.iter n)) = len ℓ (y.flatMap (σ.iter n)) := by
      unfold len
      rw [sum_map_eq_ab, sum_map_eq_ab, eq]
    rw [atDepth, atDepth] at equalLength
    exact mul_left_cancel₀ (pow_ne_zero _ (zero_lt_one.trans pisot.2.1).ne') equalLength
  · intro equalLength
    let cast := Int.castRingHom ℚ
    let delta : Fin n → ℚ := fun a => cast ((ab x - ab y) a)
    have invisible : Lam ℓ delta = 0 := by
      unfold Lam
      simp only [delta, cast, Int.coe_castRingHom, Pi.sub_apply]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib, ← sum_map_eq_ab]
      exact sub_eq_zero.mpr equalLength
    have killed := lam_zero_imp_nilpotent σ.mat pisot ℓ hℓ.1 hℓ.2 delta invisible
    rw [iterWord_counts σ, iterWord_counts σ, ← sub_eq_zero, ← mulVec_sub]
    funext a
    have entry : cast (((σ.mat ^ n) *ᵥ (ab x - ab y)) a) =
        (((σ.mat.map cast) ^ n) *ᵥ delta) a := by
      rw [← Matrix.map_pow]
      exact cast.map_mulVec (σ.mat ^ n) (ab x - ab y) a
    rw [killed] at entry
    change (((σ.mat ^ n) *ᵥ (ab x - ab y)) a : ℚ) = 0 at entry
    change ((σ.mat ^ n) *ᵥ (ab x - ab y)) a = 0
    exact_mod_cast entry

/-- Under the Pisot spectral hypothesis, the entire erasure mechanism
can be recognized before doing any further indexed child expansion. -/
theorem original_count_erasure_iff_length_alias {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (x y : List (Fin n)) :
    σ.ErasesOriginalCounts x y ↔ ab x ≠ ab y ∧ len ℓ x = len ℓ y := by
  constructor
  · rintro ⟨different, r, erased⟩
    refine ⟨different, ?_⟩
    have equality : len ℓ (x.flatMap (σ.iter r)) = len ℓ (y.flatMap (σ.iter r)) := by
      unfold len
      rw [sum_map_eq_ab, sum_map_eq_ab, erased]
    rw [len_flatMap ℓ _ _ (σ.len_iter hℓ r), len_flatMap ℓ _ _ (σ.len_iter hℓ r)] at equality
    exact mul_left_cancel₀ (pow_ne_zero _ (zero_lt_one.trans pisot.2.1).ne') equality
  · rintro ⟨different, same⟩
    exact ⟨different, n, (σ.count_erasure_at_dimension_iff_equal_length pisot hℓ x y).mpr same⟩

theorem zero_factor_of_original_count_erasure {x y : List (Fin n)}
    (erasure : σ.ErasesOriginalCounts x y) : X ∣ σ.mat.charpoly := by
  have singular : σ.mat.det = 0 := by
    by_contra invertible
    exact σ.no_original_count_erasure invertible x y erasure
  rw [Matrix.det_eq_sign_charpoly_coeff] at singular
  exact X_dvd_iff.mpr ((mul_eq_zero.mp singular).resolve_left (pow_ne_zero _ (by norm_num)))

private theorem iter_commutes_with_relabeling (τ : Equiv.Perm (Fin n))
    (commutes : ∀ a, σ.img (τ a) = (σ.img a).map τ) (r : ℕ) (a : Fin n) :
    σ.iter r (τ a) = (σ.iter r a).map τ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Subst.iter, ih, List.flatMap_map, List.map_flatMap, commutes]

/-- A fixed-point-free, length-preserving letter relabeling commuting
with the source produces an order difference after the original
counts have merged. The conclusion is uniform over such sources. -/
theorem fixed_point_free_relabeling_produces_erasure {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    (τ : Equiv.Perm (Fin n)) (moves : ∀ a, τ a ≠ a)
    (lengths : ∀ a, ℓ (τ a) = ℓ a)
    (commutes : ∀ a, σ.img (τ a) = (σ.img a).map τ) (a : Fin n) :
    σ.OrderedAfterCountErasure [a] [τ a] := by
  have different : ab [a] ≠ ab [τ a] := by
    intro equal
    have atA := congrFun equal a
    simp [ab, moves a] at atA
  have same : len ℓ [a] = len ℓ [τ a] := by simp [len, lengths]
  have merged := (σ.count_erasure_at_dimension_iff_equal_length pisot hℓ [a] [τ a]).mpr same
  refine ⟨different, n, merged, ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    σ.iter_commutes_with_relabeling τ commutes]
  have nonempty : σ.iter n a ≠ [] := by
    intro empty
    have width := σ.len_iter hℓ n a
    rw [empty] at width
    have hp : 0 < β ^ n * ℓ a := mul_pos (pow_pos (zero_lt_one.trans pisot.2.1) _) (hℓ.1 a)
    exact hp.ne' (by simpa [len] using width.symm)
  obtain ⟨b, rest, eq⟩ := List.exists_cons_of_ne_nil nonempty
  rw [eq, List.map_cons]
  intro equal
  exact (moves b) (List.cons.inj equal).1.symm

end PisotSpec.Subst
