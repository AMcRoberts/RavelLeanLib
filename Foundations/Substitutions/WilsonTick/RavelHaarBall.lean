import Foundations.Substitutions.WilsonTick.RavelClosedSubgroup
import Foundations.Substitutions.WilsonTick.RavelBallCounting

/-!
# Haar measure of exponential balls: the upper bound

`expBall g r` is the set of group elements `exp X` with `X` in the Lie algebra and `‖X‖ ≤ r`.
With `d = dim g`, its Haar measure is `O(r^d)`:

* the translates `exp(Z_i) · expBall r`, over an `8(c₁+2)² r`-separated set `{Z_i}` in a fixed
  small Lie-algebra ball, are pairwise disjoint (bi-Lipschitz `exp`, no unitary norm estimates);
* Haar is left invariant of total mass one, so `#{Z_i} · Haar(expBall r) ≤ 1`;
* `#{Z_i} ≥ (ρ₀ / (8(c₁+2)² r))^d` by `exists_counted_net`.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Module Set Filter Topology

noncomputable section

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable (g : GaugeGroup)

/-- The matrix of a group element. -/
abbrev gm (u : g.image) : MatC g.n := (u.1 : MatC g.n)

theorem gm_mul (u v : g.image) : gm g (u * v) = gm g u * gm g v := rfl

/-- Group elements `exp X`, `X ∈ g`, `‖X‖ ≤ r`. -/
def expBall (r : ℝ) : Set g.image :=
  {u | ∃ X ∈ g.lieAlgebra, ‖X‖ ≤ r ∧ NormedSpace.exp X = gm g u}

theorem expBall_closed (r : ℝ) : IsClosed (expBall g r) := by
  have hK : IsCompact (NormedSpace.exp '' ((Subtype.val : g.lieAlgebra → MatC g.n) '' Metric.closedBall (0 : g.lieAlgebra) r)) :=
    ((isCompact_closedBall (0 : g.lieAlgebra) r).image continuous_subtype_val).image
      NormedSpace.exp_continuous
  have hc : Continuous (gm g) := continuous_subtype_val.comp continuous_subtype_val
  have : expBall g r = gm g ⁻¹' (NormedSpace.exp '' ((Subtype.val : g.lieAlgebra → MatC g.n) '' Metric.closedBall (0 : g.lieAlgebra) r)) := by
    ext u
    simp only [expBall, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Metric.mem_closedBall,
      dist_zero_right]
    constructor
    · rintro ⟨X, hX, hXr, he⟩
      exact ⟨X, ⟨⟨X, hX⟩, hXr, rfl⟩, he⟩
    · rintro ⟨_, ⟨Y, hYr, rfl⟩, he⟩
      exact ⟨Y, Y.2, hYr, he⟩
  rw [this]
  exact hK.isClosed.preimage hc

/-- `‖exp W‖ ≤ ‖1‖ + 3/2 ‖W‖` near `0`. -/
theorem norm_exp_le {δ : ℝ}
    (hbl : ∀ x y : MatC g.n, ‖x‖ < δ → ‖y‖ < δ →
      ‖x - y‖ / 2 ≤ ‖NormedSpace.exp x - NormedSpace.exp y‖ ∧
        ‖NormedSpace.exp x - NormedSpace.exp y‖ ≤ 3 / 2 * ‖x - y‖)
    (hδ : 0 < δ) {W : MatC g.n} (hW : ‖W‖ < δ) :
    ‖NormedSpace.exp W‖ ≤ ‖(1 : MatC g.n)‖ + 3 / 2 * ‖W‖ := by
  have h := (hbl W 0 hW (by simpa using hδ)).2
  rw [NormedSpace.exp_zero, sub_zero] at h
  calc ‖NormedSpace.exp W‖ = ‖(NormedSpace.exp W - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖NormedSpace.exp W - 1‖ + ‖(1 : MatC g.n)‖ := norm_add_le _ _
    _ ≤ ‖(1 : MatC g.n)‖ + 3 / 2 * ‖W‖ := by linarith

theorem exp_mul_exp_neg (X : MatC g.n) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- **Haar measure of exponential balls is `O(r^d)`.** -/
theorem haar_expBall_le (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      (haar (expBall g r)).toReal ≤ C * r ^ finrank ℝ g.lieAlgebra := by
  classical
  obtain ⟨δ, hδ, hbl⟩ := exp_bilipschitz g.n
  set c1 := ‖(1 : MatC g.n)‖
  have hc1 : 0 ≤ c1 := norm_nonneg _
  set ρ0 := min (δ / 2) 1
  have hρ0 : 0 < ρ0 := lt_min (half_pos hδ) one_pos
  have hρ0δ : ρ0 < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hρ01 : ρ0 ≤ 1 := min_le_right _ _
  set κ := 8 * (c1 + 2) ^ 2
  have hκ : 0 < κ := by positivity
  set d := finrank ℝ g.lieAlgebra
  refine ⟨(κ / ρ0) ^ d, by positivity, ρ0, hρ0, fun r hr hrρ => ?_⟩
  have hrδ : r < δ := lt_of_le_of_lt hrρ hρ0δ
  set ε := κ * r
  have hε : 0 < ε := by positivity
  obtain ⟨S, hS, hsep, -, hcard, -⟩ :=
    exists_finiteDimensional_counted_net (E := g.lieAlgebra) hε hρ0.le
  -- group elements exp Z
  have hu : ∀ Z : g.lieAlgebra, ∃ u : g.image, gm g u = NormedSpace.exp (Z : MatC g.n) := fun Z => by
    obtain ⟨u, hu⟩ := exp_mem_groupMats g Z.2
    exact ⟨u, hu⟩
  choose u hu using hu
  set T : g.lieAlgebra → Set g.image := fun Z => (fun h => (u Z)⁻¹ * h) ⁻¹' expBall g r
  have hTm : ∀ Z, MeasurableSet (T Z) := fun Z =>
    (expBall_closed g r).measurableSet.preimage (measurable_const_mul _)
  have hTμ : ∀ Z, haar (T Z) = haar (expBall g r) := fun Z => measure_preimage_mul haar _ _
  -- disjointness
  have hdisj : (S : Set g.lieAlgebra).PairwiseDisjoint T := by
    intro Zi hZi Zj hZj hne
    refine Set.disjoint_left.mpr fun h hi hj => ?_
    obtain ⟨X, hXg, hXr, hX⟩ := hi
    obtain ⟨Y, hYg, hYr, hY⟩ := hj
    have hhX : gm g h = NormedSpace.exp (Zi : MatC g.n) * NormedSpace.exp X := by
      rw [hX, ← hu Zi, ← gm_mul, mul_inv_cancel_left]
    have hhY : gm g h = NormedSpace.exp (Zj : MatC g.n) * NormedSpace.exp Y := by
      rw [hY, ← hu Zj, ← gm_mul, mul_inv_cancel_left]
    have hZin : ‖(Zi : MatC g.n)‖ ≤ ρ0 := hS Zi hZi
    have hZjn : ‖(Zj : MatC g.n)‖ ≤ ρ0 := hS Zj hZj
    have key : NormedSpace.exp (Zi : MatC g.n) - NormedSpace.exp (Zj : MatC g.n) =
        NormedSpace.exp (Zj : MatC g.n) * (NormedSpace.exp Y - NormedSpace.exp X) *
          NormedSpace.exp (-X) := by
      have e1 : NormedSpace.exp (Zi : MatC g.n) =
          NormedSpace.exp (Zj : MatC g.n) * NormedSpace.exp Y * NormedSpace.exp (-X) := by
        rw [← hhY, hhX, mul_assoc, exp_mul_exp_neg, mul_one]
      rw [e1, mul_sub, sub_mul, mul_assoc (NormedSpace.exp (Zj : MatC g.n)) (NormedSpace.exp X),
        exp_mul_exp_neg, mul_one]
    have hup : ‖NormedSpace.exp (Zi : MatC g.n) - NormedSpace.exp (Zj : MatC g.n)‖ ≤
        (c1 + 2) * (3 / 2 * (2 * r)) * (c1 + 2) := by
      rw [key]
      have b1 := norm_exp_le g hbl hδ (lt_of_le_of_lt hZjn hρ0δ)
      have b2 := (hbl Y X (by linarith) (by linarith)).2
      have b3 := norm_exp_le g hbl hδ (W := -X) (by rw [norm_neg]; linarith)
      rw [norm_neg] at b3
      have hYX : ‖Y - X‖ ≤ 2 * r := (norm_sub_le Y X).trans (by linarith)
      calc ‖NormedSpace.exp (Zj : MatC g.n) * (NormedSpace.exp Y - NormedSpace.exp X) *
            NormedSpace.exp (-X)‖
          ≤ ‖NormedSpace.exp (Zj : MatC g.n)‖ * ‖NormedSpace.exp Y - NormedSpace.exp X‖ *
              ‖NormedSpace.exp (-X)‖ := by
            refine (norm_mul_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (c1 + 2) * (3 / 2 * (2 * r)) * (c1 + 2) := by
            gcongr
            · linarith
            · linarith
            · linarith
    have hlow : ε / 2 ≤ ‖NormedSpace.exp (Zi : MatC g.n) - NormedSpace.exp (Zj : MatC g.n)‖ := by
      have hs := hsep Zi hZi Zj hZj hne
      have hb := (hbl (Zi : MatC g.n) (Zj : MatC g.n) (by linarith) (by linarith)).1
      have : ‖Zi - Zj‖ = ‖(Zi : MatC g.n) - (Zj : MatC g.n)‖ := rfl
      linarith
    have : ε / 2 ≤ (c1 + 2) * (3 / 2 * (2 * r)) * (c1 + 2) := hlow.trans hup
    simp only [ε, κ] at this
    nlinarith [sq_nonneg (c1 + 2)]
  -- counting
  have hsum : (S.card : ENNReal) * haar (expBall g r) ≤ 1 := by
    have h1 := measure_biUnion_finset (μ := haar) hdisj (fun Z _ => hTm Z)
    simp_rw [hTμ, Finset.sum_const, nsmul_eq_mul] at h1
    rw [← h1, ← measure_univ (μ := haar)]
    exact measure_mono (Set.subset_univ _)
  have hfin : haar (expBall g r) ≠ ⊤ := measure_ne_top _ _
  have hreal : (S.card : ℝ) * (haar (expBall g r)).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hsum
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
  have hpos : 0 < (ρ0 / ε) ^ d := by positivity
  have hcardpos : 0 < (S.card : ℝ) := lt_of_lt_of_le hpos hcard
  have hle : (haar (expBall g r)).toReal ≤ 1 / S.card := by
    rw [le_div_iff₀ hcardpos]; linarith
  calc (haar (expBall g r)).toReal ≤ 1 / S.card := hle
    _ ≤ 1 / (ρ0 / ε) ^ d := one_div_le_one_div_of_le hpos hcard
    _ = (κ / ρ0) ^ d * r ^ d := by
        simp only [ε]
        rw [one_div, ← inv_pow, inv_div, ← mul_pow]
        congr 1
        field_simp

/-- The same Lie-algebra dimension also gives a lower Haar mass bound.
A net in the logarithm chart covers a fixed group neighborhood with
left translates of the small exponential ball. -/
theorem haar_expBall_ge (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] :
    ∃ c > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      c * r ^ finrank ℝ g.lieAlgebra ≤ (haar (expBall g r)).toReal := by
  classical
  obtain ⟨δ, hδ, hbl⟩ := exp_bilipschitz g.n
  let ρ := min (δ / 2) 1
  have hρ : 0 < ρ := lt_min (half_pos hδ) one_pos
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hρone : ρ ≤ 1 := min_le_right _ _
  obtain ⟨chart, hchart, log⟩ := group_near_one_small g hρ
  obtain ⟨ε, hε, hchartε⟩ := Metric.mem_nhds_iff.mp hchart
  let V : Set g.image := gm g ⁻¹' Metric.ball 1 ε
  have hVo : IsOpen V := Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hV0 : 1 ∈ V := by
    change (1 : MatC g.n) ∈ Metric.ball 1 ε
    simpa using hε
  have hVpos : 0 < (haar V).toReal :=
    ENNReal.toReal_pos (hVo.measure_pos haar ⟨1, hV0⟩).ne' (measure_ne_top _ _)
  let D := ‖(1 : MatC g.n)‖ + 2
  let κ := 3 * D
  have hκ : 0 < κ := by dsimp [κ, D]; positivity
  have hκone : 1 ≤ κ := by dsimp [κ, D]; linarith [norm_nonneg (1 : MatC g.n)]
  let A := κ * (2 * ρ + 1)
  let d := finrank ℝ g.lieAlgebra
  have hA : 0 < A := mul_pos hκ (by linarith)
  refine ⟨(haar V).toReal / A ^ d, by positivity, min ε 1, lt_min hε one_pos, ?_⟩
  intro r hr hrr
  let a := r / κ
  have ha : 0 < a := div_pos hr hκ
  have haone : a ≤ 1 := (div_le_one hκ).2 (hrr.trans ((min_le_right _ _).trans hκone))
  obtain ⟨S, hS, _, hnet, _, hcard⟩ := exists_finiteDimensional_counted_net (E := g.lieAlgebra) ha hρ.le
  have hcard' : (S.card : ℝ) ≤ (A / r) ^ d := by
    refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    dsimp only [a, A]
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hr.le
  have existsExp (X : g.lieAlgebra) : ∃ u : g.image,
      gm g u = NormedSpace.exp (X : MatC g.n) := exp_mem_groupMats g X.2
  choose u hu using existsExp
  let W (Z : g.lieAlgebra) : Set g.image := (fun k => (u Z)⁻¹ * k) ⁻¹' expBall g r
  have cover : V ⊆ ⋃ Z ∈ S, W Z := by
    intro v hv
    obtain ⟨X, hX, hXρ, hXv⟩ := log (gm g v) ⟨v, rfl⟩ (hchartε hv)
    let X' : g.lieAlgebra := ⟨X, hX⟩
    obtain ⟨Z, hZS, hXZ⟩ := hnet X' hXρ.le
    let k := (u Z)⁻¹ * v
    have hZρ : ‖(Z : MatC g.n)‖ ≤ ρ := hS Z hZS
    have hXZ' : ‖X - (Z : MatC g.n)‖ < a := hXZ
    have hZδ : ‖(Z : MatC g.n)‖ < δ := hZρ.trans_lt hρδ
    have huinv : gm g (u Z)⁻¹ = NormedSpace.exp (-(Z : MatC g.n)) := by
      have h := exp_mul_exp_neg g (Z : MatC g.n)
      rw [← hu Z] at h
      calc
        gm g (u Z)⁻¹ = gm g (u Z)⁻¹ * 1 := (mul_one _).symm
        _ = NormedSpace.exp (-(Z : MatC g.n)) := by
          rw [← h, ← mul_assoc, ← gm_mul, inv_mul_cancel]
          exact one_mul _
    have e : gm g k - 1 = NormedSpace.exp (-(Z : MatC g.n)) *
        (NormedSpace.exp X - NormedSpace.exp (Z : MatC g.n)) := by
      have he : gm g (u Z)⁻¹ * gm g (u Z) = 1 := by rw [← gm_mul, inv_mul_cancel]; rfl
      rw [mul_sub, ← huinv, ← hu Z, he, hXv]
      rfl
    have hU : ‖gm g k - 1‖ < r / 2 := by
      have hb := (hbl X (Z : MatC g.n) (hXρ.trans hρδ) hZδ).2
      have hD := norm_exp_le g hbl hδ (W := -(Z : MatC g.n)) (by rw [norm_neg]; exact hZδ)
      rw [norm_neg] at hD
      have hD' : ‖NormedSpace.exp (-(Z : MatC g.n))‖ ≤ D := by dsimp [D]; linarith
      rw [e]
      calc
        _ ≤ D * (3 / 2 * ‖X - (Z : MatC g.n)‖) :=
          (norm_mul_le _ _).trans (mul_le_mul hD' hb (norm_nonneg _) (by dsimp [D]; positivity))
        _ < D * (3 / 2 * a) := by gcongr
        _ = r / 2 := by
          have hd : D ≠ 0 := by dsimp [D]; positivity
          dsimp only [a, κ]
          field_simp
    have hkV : k ∈ V := by
      change dist (gm g k) 1 < ε
      rw [dist_eq_norm]
      have hre := hrr.trans (min_le_left ε 1)
      linarith
    obtain ⟨Y, hY, hYρ, hYk⟩ := log (gm g k) ⟨k, rfl⟩ (hchartε hkV)
    have hb := (hbl Y 0 (hYρ.trans hρδ) (by simpa using hδ)).1
    rw [NormedSpace.exp_zero, sub_zero, hYk] at hb
    have hYle : ‖Y‖ ≤ r := by linarith
    exact mem_iUnion₂.mpr ⟨Z, hZS, ⟨Y, hY, hYle, hYk⟩⟩
  have hμZ (Z : g.lieAlgebra) : haar (W Z) = haar (expBall g r) :=
    measure_preimage_mul haar _ _
  have hvol := (measure_mono (μ := haar) cover).trans (measure_biUnion_finset_le S W)
  simp_rw [hμZ, Finset.sum_const, nsmul_eq_mul] at hvol
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  have hh := hreal.trans (mul_le_mul_of_nonneg_right hcard' ENNReal.toReal_nonneg)
  have hrp : 0 < r ^ d := pow_pos hr _
  have hAp : 0 < A ^ d := pow_pos hA _
  rw [div_pow] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ hrp] at hh
  rw [div_mul_eq_mul_div, div_le_iff₀ hAp]
  simpa only [mul_comm (A ^ d)] using hh

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.haar_expBall_le
#print axioms Foundations.Substitutions.WilsonTick.haar_expBall_ge
