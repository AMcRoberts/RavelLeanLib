import Foundations.Substitutions.WilsonTick.RavelWilsonMoments

/-!
# Lattice-scale decoupling for every gauge group

The expected Wilson energy is controlled by the partition function:

* `wilson_energy_le_log_ratio`: for `β' < β`,
  `(β - β') · E_β[S] ≤ log Z(β') - log Z(β)`.
  Proof: `Z(β') / Z(β) = E_β[exp ((β - β') S)]` exactly, and Jensen.

With `β' = β / 2` and `Z ≤ 1` this gives `E_β[S] ≤ (2 / β) · (-log Z(β))`; a lower bound on
`Z(β)` from the Haar mass near the identity then makes the energy per plaquette
`O(log β / β)`. This is the lattice-scale form of "the bits decouple": plaquette fluctuations die
like the inverse coupling.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter

noncomputable section

variable {g : GaugeGroup}

/-- The unnormalized Wilson partition function over a product prior. -/
def wilsonPartition (l : ℕ+) (β : ℝ) (haar : Measure g.image) : ℝ :=
  ∫ U, Real.exp (-β * wilsonEnergy U) ∂(Measure.pi fun _ : Site l × Axis => haar)

theorem wilsonEnergy_bounded (l : ℕ+) :
    ∃ C, ∀ U : Configuration g l, |wilsonEnergy U| ≤ C :=
  IsCompact.exists_bound_of_continuousOn isCompact_univ
    (wilsonEnergy_continuous (g := g) (l := l)).continuousOn |>.imp fun C h U => by
      simpa [Real.norm_eq_abs] using h U (Set.mem_univ _)

theorem wilsonPartition_pos (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] : 0 < wilsonPartition l β haar := by
  unfold wilsonPartition
  have hD : Continuous fun U : Configuration g l => Real.exp (-β * wilsonEnergy U) :=
    Real.continuous_exp.comp (continuous_const.mul wilsonEnergy_continuous)
  have hint := hD.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := Measure.pi fun _ : Site l × Axis => haar)
  apply (integral_pos_iff_support_of_nonneg (fun U => (Real.exp_pos _).le) hint).mpr
  have hs : Function.support (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)) =
      Set.univ := Set.eq_univ_of_forall fun x => (Real.exp_pos _).ne'
  rw [hs, measure_univ]; exact zero_lt_one

/-- Integrals against the Wilson law are prior integrals weighted by the normalized density. -/
theorem integral_wilsonLaw (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (F : Configuration g l → ℝ) :
    ∫ U, F U ∂wilsonLaw g l β haar =
      ∫ U, (Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar) * F U
        ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  have hmeas : Measurable fun U : Configuration g l =>
      (Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar).toNNReal :=
    ((Real.continuous_exp.comp (continuous_const.mul wilsonEnergy_continuous)).div_const _
      |>.measurable).real_toNNReal
  change ∫ U, F U ∂((Measure.pi fun _ => haar).withDensity fun U =>
    ((Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar).toNNReal : ENNReal)) = _
  rw [integral_withDensity_eq_integral_smul hmeas]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (div_pos (Real.exp_pos _) (wilsonPartition_pos l β haar)).le]

/-- **Energy against the partition function.** For `β' < β`,
`(β - β') · E_β[S] ≤ log Z(β') - log Z(β)`. -/
theorem wilson_energy_le_log_ratio (l : ℕ+) {β β' : ℝ} (hβ : β' < β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    (β - β') * ∫ U, wilsonEnergy U ∂wilsonLaw g l β haar ≤
      Real.log (wilsonPartition l β' haar) - Real.log (wilsonPartition l β haar) := by
  set μ := wilsonLaw g l β haar
  set prior : Measure (Configuration g l) := Measure.pi fun _ : Site l × Axis => haar
  have hS : Continuous (wilsonEnergy : Configuration g l → ℝ) := wilsonEnergy_continuous
  have hX : Continuous fun U : Configuration g l => (β - β') * wilsonEnergy U :=
    continuous_const.mul hS
  have hEX : Continuous fun U : Configuration g l => Real.exp ((β - β') * wilsonEnergy U) :=
    Real.continuous_exp.comp hX
  have iX : Integrable (fun U => (β - β') * wilsonEnergy U) μ :=
    hX.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iEX : Integrable (fun U => Real.exp ((β - β') * wilsonEnergy U)) μ :=
    hEX.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the exponential moment is the partition-function ratio
  have hratio : ∫ U, Real.exp ((β - β') * wilsonEnergy U) ∂μ =
      wilsonPartition l β' haar / wilsonPartition l β haar := by
    rw [integral_wilsonLaw]
    have : ∀ U : Configuration g l,
        Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar *
          Real.exp ((β - β') * wilsonEnergy U) =
        Real.exp (-β' * wilsonEnergy U) / wilsonPartition l β haar := by
      intro U
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2; ring
    simp_rw [this]
    rw [integral_div]
    rfl
  -- Jensen for `exp`
  have jensen : Real.exp (∫ U, (β - β') * wilsonEnergy U ∂μ) ≤
      ∫ U, Real.exp ((β - β') * wilsonEnergy U) ∂μ :=
    (convexOn_exp.subset (Set.subset_univ _) convex_univ).map_integral_le
      Real.continuous_exp.continuousOn isClosed_univ (Eventually.of_forall fun _ => trivial)
      iX iEX
  rw [hratio, integral_const_mul] at jensen
  have hZ := wilsonPartition_pos l β haar
  have hZ' := wilsonPartition_pos l β' haar
  have := Real.log_le_log (Real.exp_pos _) jensen
  rw [Real.log_exp, Real.log_div hZ'.ne' hZ.ne'] at this
  exact this

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The matrix of a gauge-group element. -/
abbrev gmat (A : g.image) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  ((A : UnitaryRepresentation g.n)).val

private lemma gmat_mul (A B : g.image) : gmat (A * B) = gmat A * gmat B := rfl

private lemma gmat_one : gmat (1 : g.image) = 1 := rfl

private lemma gmat_inv_mul (A : g.image) : gmat A⁻¹ * gmat A = 1 := by
  rw [← gmat_mul, inv_mul_cancel, gmat_one]

/-- **L1.** Gauge-group matrices have Frobenius norm at most the matrix size. -/
theorem gmat_norm_le (A : g.image) : ‖gmat A‖ ≤ (g.n : ℝ) + 1 := by
  have hu : gmat A ∈ Matrix.unitaryGroup (Fin (g.n + 1)) ℂ := (A : UnitaryRepresentation g.n).2
  rw [Matrix.frobenius_norm_def]
  have hb : ∀ i j, ‖gmat A i j‖ ^ (2 : ℝ) ≤ 1 := fun i j => by
    have := entry_norm_bound_of_unitary hu i j
    exact Real.rpow_le_one (norm_nonneg _) this (by norm_num)
  calc (∑ i, ∑ j, ‖gmat A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (∑ _i : Fin (g.n + 1), ∑ _j : Fin (g.n + 1), (1 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j) (by norm_num)
    _ = (((g.n : ℝ) + 1) ^ 2) ^ (1 / 2 : ℝ) := by simp; ring
    _ = (g.n : ℝ) + 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

private lemma dev_mul (A B : g.image) :
    ‖gmat (A * B) - 1‖ ≤ ((g.n : ℝ) + 1) * ‖gmat A - 1‖ + ‖gmat B - 1‖ := by
  rw [gmat_mul, show gmat A * gmat B - 1 = (gmat A - 1) * gmat B + (gmat B - 1) by noncomm_ring]
  calc ‖(gmat A - 1) * gmat B + (gmat B - 1)‖
      ≤ ‖(gmat A - 1) * gmat B‖ + ‖gmat B - 1‖ := norm_add_le _ _
    _ ≤ ‖gmat A - 1‖ * ‖gmat B‖ + ‖gmat B - 1‖ := by gcongr; exact Matrix.frobenius_norm_mul _ _
    _ ≤ ‖gmat A - 1‖ * ((g.n : ℝ) + 1) + ‖gmat B - 1‖ := by
        gcongr; exact gmat_norm_le B
    _ = ((g.n : ℝ) + 1) * ‖gmat A - 1‖ + ‖gmat B - 1‖ := by ring

private lemma dev_inv (A : g.image) : ‖gmat A⁻¹ - 1‖ ≤ ((g.n : ℝ) + 1) * ‖gmat A - 1‖ := by
  have : gmat A⁻¹ - 1 = gmat A⁻¹ * (1 - gmat A) := by
    rw [mul_sub, mul_one, gmat_inv_mul]
  rw [this]
  calc ‖gmat A⁻¹ * (1 - gmat A)‖ ≤ ‖gmat A⁻¹‖ * ‖1 - gmat A‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ ((g.n : ℝ) + 1) * ‖gmat A - 1‖ := by
        rw [norm_sub_rev]; gcongr; exact gmat_norm_le _

/-- **L2.** A plaquette deviates from the identity by at most `m²` times the sum of its link
deviations. -/
theorem plaquette_dev_le {l : ℕ+} (U : Configuration g l) (x : Site l) (i j : Axis) :
    ‖gmat (plaquette U x i j) - 1‖ ≤ ((g.n : ℝ) + 1) ^ 2 *
      (‖gmat (U (x, i)) - 1‖ + ‖gmat (U (x + Pi.single i 1, j)) - 1‖ +
        ‖gmat (U (x + Pi.single j 1, i)) - 1‖ + ‖gmat (U (x, j)) - 1‖) := by
  set a := U (x, i); set b := U (x + Pi.single i 1, j)
  set c := U (x + Pi.single j 1, i); set d := U (x, j)
  unfold plaquette
  have s1 := dev_mul a (b * (c⁻¹ * d⁻¹))
  have s2 := dev_mul b (c⁻¹ * d⁻¹)
  have s3 := dev_mul c⁻¹ d⁻¹
  have s4 := dev_inv c
  have s5 := dev_inv d
  have ha := norm_nonneg (gmat a - 1); have hb := norm_nonneg (gmat b - 1)
  have hc := norm_nonneg (gmat c - 1); have hd := norm_nonneg (gmat d - 1)
  set m : ℝ := (g.n : ℝ) + 1 with hmdef
  have hm : 1 ≤ m := by simp [m]
  have m0 : 0 ≤ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left s4 m0, mul_le_mul_of_nonneg_right hm ha,
    mul_le_mul_of_nonneg_right hm hb, mul_le_mul_of_nonneg_right hm hd,
    mul_le_mul_of_nonneg_right hm (mul_nonneg m0 hc), mul_nonneg m0 hc]

/-- **L3.** A plaquette's Wilson energy is at most its deviation from the identity. -/
theorem plaquette_energy_le_dev (A : g.image) :
    1 - (gmat A).trace.re / ((g.n + 1 : ℕ) : ℝ) ≤ ‖gmat A - 1‖ := by
  set m : ℝ := ((g.n + 1 : ℕ) : ℝ)
  have hm : 0 < m := by simp [m]; positivity
  have htr : (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ).trace = m := by simp [m]
  have key : 1 - (gmat A).trace.re / m = (1 - gmat A).trace.re / m := by
    rw [Matrix.trace_sub, htr, Complex.sub_re, Complex.ofReal_re, sub_div, div_self hm.ne']
  rw [key, div_le_iff₀ hm]
  have hentry : ∀ i, ‖(1 - gmat A) i i‖ ≤ ‖1 - gmat A‖ := fun i => by
    set B := 1 - gmat A
    have h1 : ‖B i i‖ ≤ ‖(WithLp.toLp 2 fun j => B i j)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 fun j => B i j) i
    have h2 : ‖(WithLp.toLp 2 fun j => B i j)‖ ≤
        ‖(WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => B i j)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => B i j) i
    exact h1.trans h2
  calc (1 - gmat A).trace.re ≤ ‖(1 - gmat A).trace‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖(1 - gmat A) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (g.n + 1), ‖1 - gmat A‖ := Finset.sum_le_sum fun i _ => hentry i
    _ = ‖gmat A - 1‖ * m := by rw [norm_sub_rev]; simp [m]; ring

/-- The grid cell of a gauge-group element at spacing `δ`: floors of the real and imaginary
parts of its entries. -/
def gridCell (δ : ℝ) (A : g.image) : Fin (g.n + 1) × Fin (g.n + 1) × Bool → ℤ :=
  fun p => ⌊(if p.2.2 then (gmat A p.1 p.2.1).re else (gmat A p.1 p.2.1).im) / δ⌋

private lemma gridCell_close {δ : ℝ} (hδ : 0 < δ) {A B : g.image}
    (h : gridCell δ A = gridCell δ B) : ‖gmat A - gmat B‖ ≤ 2 * δ * ((g.n : ℝ) + 1) := by
  have coord : ∀ (x y : ℝ), ⌊x / δ⌋ = ⌊y / δ⌋ → |x - y| < δ := by
    intro x y hxy
    have h1 := Int.floor_le (x / δ); have h2 := Int.lt_floor_add_one (x / δ)
    have h3 := Int.floor_le (y / δ); have h4 := Int.lt_floor_add_one (y / δ)
    rw [hxy] at h1 h2
    have : |x / δ - y / δ| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
    exact this
  have entry : ∀ i j, ‖gmat A i j - gmat B i j‖ ≤ 2 * δ := by
    intro i j
    have hr := coord _ _ (congrFun h (i, j, true))
    have hi := coord _ _ (congrFun h (i, j, false))
    simp only [ite_true, Bool.false_eq_true, ite_false] at hr hi
    calc ‖gmat A i j - gmat B i j‖ ≤ |(gmat A i j - gmat B i j).re| +
          |(gmat A i j - gmat B i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 * δ := by rw [Complex.sub_re, Complex.sub_im]; linarith
  rw [Matrix.frobenius_norm_def]
  calc (∑ i, ∑ j, ‖(gmat A - gmat B) i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (∑ _i : Fin (g.n + 1), ∑ _j : Fin (g.n + 1), (2 * δ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Real.rpow_le_rpow (norm_nonneg _) (entry i j) (by norm_num)) (by norm_num)
    _ = 2 * δ * ((g.n : ℝ) + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.rpow_two]
        rw [show ((g.n + 1 : ℕ) : ℝ) * (((g.n + 1 : ℕ) : ℝ) * (2 * δ) ^ 2) =
          (2 * δ * ((g.n : ℝ) + 1)) ^ 2 by push_cast; ring]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

private lemma gridCell_range {δ : ℝ} (hδ : 0 < δ) (A : g.image) (p) :
    gridCell δ A p ∈ Finset.Icc (-(⌈1 / δ⌉₊ : ℤ)) ⌈1 / δ⌉₊ := by
  have hu : gmat A ∈ Matrix.unitaryGroup (Fin (g.n + 1)) ℂ := (A : UnitaryRepresentation g.n).2
  have hb := entry_norm_bound_of_unitary hu p.1 p.2.1
  set c : ℝ := if p.2.2 then (gmat A p.1 p.2.1).re else (gmat A p.1 p.2.1).im
  have hc : |c| ≤ 1 := by
    simp only [c]; split
    · exact (Complex.abs_re_le_norm _).trans hb
    · exact (Complex.abs_im_le_norm _).trans hb
  have hK : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hcd : |c / δ| ≤ 1 / δ := by
    rw [abs_div, abs_of_pos hδ]; exact div_le_div_of_nonneg_right hc hδ.le
  rw [Finset.mem_Icc]
  constructor
  · have : -(⌈1 / δ⌉₊ : ℝ) ≤ c / δ := by linarith [neg_abs_le (c / δ)]
    have := Int.le_floor.mpr (show ((-(⌈1 / δ⌉₊ : ℤ) : ℤ) : ℝ) ≤ c / δ by push_cast; exact this)
    exact this
  · have : c / δ ≤ (⌈1 / δ⌉₊ : ℝ) := by linarith [le_abs_self (c / δ)]
    exact Int.floor_le_iff.mpr (by push_cast; linarith)

/-- **L4. Haar mass near the identity.** For `0 < δ`, the Frobenius ball of radius `2 m² δ`
about the identity has Haar mass at least `(2 ⌈1/δ⌉ + 1) ^ (-2 m²)`. -/
theorem haar_near_one_ge (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ ((2 * ⌈1 / δ⌉₊ + 1 : ℕ) : ENNReal) ^ (2 * (g.n + 1) ^ 2) *
      haar {A | ‖gmat A - 1‖ ≤ 2 * ((g.n : ℝ) + 1) ^ 2 * δ} := by
  classical
  set K : ℕ := ⌈1 / δ⌉₊
  set S := Fintype.piFinset fun _ : Fin (g.n + 1) × Fin (g.n + 1) × Bool =>
    Finset.Icc (-(K : ℤ)) K
  set near := {A : g.image | ‖gmat A - 1‖ ≤ 2 * ((g.n : ℝ) + 1) ^ 2 * δ}
  have cover : (Set.univ : Set g.image) ⊆ ⋃ c ∈ S, gridCell δ ⁻¹' {c} := by
    intro A _
    exact Set.mem_biUnion (Fintype.mem_piFinset.mpr fun p => gridCell_range hδ A p) rfl
  have fiber : ∀ c, haar (gridCell δ ⁻¹' {c}) ≤ haar near := by
    intro c
    by_cases hne : (gridCell δ ⁻¹' {c} : Set g.image).Nonempty
    · obtain ⟨h, hh⟩ := hne
      have sub : gridCell δ ⁻¹' {c} ⊆ (fun A => h⁻¹ * A) ⁻¹' near := by
        intro A hA
        have hc : gridCell δ A = gridCell δ h := (hA : gridCell δ A = c).trans hh.symm
        have hcl := gridCell_close hδ hc
        show ‖gmat (h⁻¹ * A) - 1‖ ≤ _
        have : gmat (h⁻¹ * A) - 1 = gmat h⁻¹ * (gmat A - gmat h) := by
          rw [gmat_mul, mul_sub, gmat_inv_mul]
        rw [this]
        calc ‖gmat h⁻¹ * (gmat A - gmat h)‖ ≤ ‖gmat h⁻¹‖ * ‖gmat A - gmat h‖ :=
              Matrix.frobenius_norm_mul _ _
          _ ≤ ((g.n : ℝ) + 1) * (2 * δ * ((g.n : ℝ) + 1)) := by
              gcongr; exact gmat_norm_le _
          _ = 2 * ((g.n : ℝ) + 1) ^ 2 * δ := by ring
      calc haar (gridCell δ ⁻¹' {c}) ≤ haar ((fun A => h⁻¹ * A) ⁻¹' near) := measure_mono sub
        _ = haar near := measure_preimage_mul haar h⁻¹ near
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
  have hcard : (S.card : ENNReal) = ((2 * K + 1 : ℕ) : ENNReal) ^ (2 * (g.n + 1) ^ 2) := by
    simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    norm_cast
    congr 1
    · omega
    · simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  calc (1 : ENNReal) = haar Set.univ := measure_univ.symm
    _ ≤ haar (⋃ c ∈ S, gridCell δ ⁻¹' {c}) := measure_mono cover
    _ ≤ ∑ c ∈ S, haar (gridCell δ ⁻¹' {c}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ S, haar near := Finset.sum_le_sum fun c _ => fiber c
    _ = (S.card : ENNReal) * haar near := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by rw [hcard]

private lemma near_measurable (r : ℝ) : MeasurableSet {A : g.image | ‖gmat A - 1‖ ≤ r} := by
  have hc : Continuous fun A : g.image => ‖gmat A - 1‖ :=
    ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm
  exact (isClosed_le hc continuous_const).measurableSet

/-- **L5. Partition function from below.** If every link is within `r` of the identity, every
plaquette costs at most `4 m² r`. -/
theorem wilsonPartition_ge (l : ℕ+) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    (haar.real {A | ‖gmat A - 1‖ ≤ r}) ^ Fintype.card (Site l × Axis) *
      Real.exp (-(β * (Fintype.card (Site l × Directions) * (4 * ((g.n : ℝ) + 1) ^ 2 * r)))) ≤
      wilsonPartition l β haar := by
  classical
  set near := {A : g.image | ‖gmat A - 1‖ ≤ r}
  set prior : Measure (Configuration g l) := Measure.pi fun _ : Site l × Axis => haar
  set Aset : Set (Configuration g l) := Set.univ.pi fun _ => near
  set c := Real.exp (-(β * (Fintype.card (Site l × Directions) * (4 * ((g.n : ℝ) + 1) ^ 2 * r))))
  have hA : MeasurableSet Aset := MeasurableSet.univ_pi fun _ => near_measurable r
  have hprior : prior.real Aset = (haar.real near) ^ Fintype.card (Site l × Axis) := by
    simp only [Measure.real, prior, Aset, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      ENNReal.toReal_pow]
  -- energy on the near set
  have henergy : ∀ U ∈ Aset, wilsonEnergy U ≤
      Fintype.card (Site l × Directions) * (4 * ((g.n : ℝ) + 1) ^ 2 * r) := by
    intro U hU
    have hlink : ∀ e, ‖gmat (U e) - 1‖ ≤ r := fun e => hU e (Set.mem_univ _)
    unfold wilsonEnergy
    calc ∑ p : Site l × Directions,
          (1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ))
        ≤ ∑ _p : Site l × Directions, 4 * ((g.n : ℝ) + 1) ^ 2 * r := by
          refine Finset.sum_le_sum fun p _ => (plaquette_energy_le_dev _).trans ?_
          refine (plaquette_dev_le U p.1 p.2.val.1 p.2.val.2).trans ?_
          have := hlink (p.1, p.2.val.1); have := hlink (p.1 + Pi.single p.2.val.1 1, p.2.val.2)
          have := hlink (p.1 + Pi.single p.2.val.2 1, p.2.val.1); have := hlink (p.1, p.2.val.2)
          have hm : 0 ≤ ((g.n : ℝ) + 1) ^ 2 := by positivity
          nlinarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hD : Continuous fun U : Configuration g l => Real.exp (-β * wilsonEnergy U) :=
    Real.continuous_exp.comp (continuous_const.mul wilsonEnergy_continuous)
  have hint : Integrable (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)) prior :=
    hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlow : ∀ U ∈ Aset, c ≤ Real.exp (-β * wilsonEnergy U) := by
    intro U hU
    apply Real.exp_le_exp.mpr
    have := henergy U hU
    nlinarith
  calc (haar.real near) ^ Fintype.card (Site l × Axis) * c = prior.real Aset • c := by
        rw [hprior, smul_eq_mul]
    _ ≤ ∫ U in Aset, Real.exp (-β * wilsonEnergy U) ∂prior :=
        setIntegral_ge_of_const_le hA (measure_ne_top _ _) hlow hint.integrableOn
    _ ≤ ∫ U, Real.exp (-β * wilsonEnergy U) ∂prior :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    _ = wilsonPartition l β haar := rfl

/-- Wilson energy is nonnegative. -/
theorem wilsonEnergy_nonneg {l : ℕ+} (U : Configuration g l) : 0 ≤ wilsonEnergy U := by
  unfold wilsonEnergy
  refine Finset.sum_nonneg fun p _ => ?_
  have hb := plaqTrace_norm_le (g := g) p.2 p.1 U
  have hm : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  rw [sub_nonneg, div_le_one hm]
  calc ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re
      ≤ ‖((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace)‖ := Complex.re_le_norm _
    _ ≤ (g.n : ℝ) + 1 := hb
    _ = ((g.n + 1 : ℕ) : ℝ) := by push_cast; ring

theorem wilsonPartition_le_one (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] : wilsonPartition l β haar ≤ 1 := by
  unfold wilsonPartition
  calc ∫ U, Real.exp (-β * wilsonEnergy U) ∂(Measure.pi fun _ : Site l × Axis => haar)
      ≤ ∫ _U, (1 : ℝ) ∂(Measure.pi fun _ : Site l × Axis => haar) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (integrable_const _) (Eventually.of_forall fun U => Real.exp_le_one_iff.mpr
            (by nlinarith [wilsonEnergy_nonneg U]))
    _ = 1 := by simp

/-- **Lattice-scale decoupling.** For every gauge group and every `β ≥ 1`, the expected
Wilson energy is `O(log β / β)` per plaquette:
`E_β[S] ≤ (2 / β) · (2 m² L log (2 ⌈β⌉ + 1) + 8 m⁴ F)`
with `L` links and `F` plaquettes. -/
theorem wilson_energy_le (l : ℕ+) {β : ℝ} (hβ : 1 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] :
    ∫ U, wilsonEnergy U ∂wilsonLaw g l β haar ≤
      2 / β * (2 * ((g.n : ℝ) + 1) ^ 2 * Fintype.card (Site l × Axis) *
          Real.log (2 * ⌈β⌉₊ + 1) +
        8 * ((g.n : ℝ) + 1) ^ 4 * Fintype.card (Site l × Directions)) := by
  set m : ℝ := (g.n : ℝ) + 1
  set L : ℕ := Fintype.card (Site l × Axis)
  set F : ℕ := Fintype.card (Site l × Directions)
  have hβ0 : 0 < β := by linarith
  set δ : ℝ := 1 / β
  have hδ : 0 < δ := by positivity
  set r : ℝ := 2 * m ^ 2 * δ
  set Nc : ℕ := 2 * ⌈1 / δ⌉₊ + 1
  have h1δ : 1 / δ = β := by simp [δ]
  -- Haar mass of the ball
  have h4 := haar_near_one_ge haar hδ
  set h : ℝ := haar.real {A | ‖gmat A - 1‖ ≤ r}
  have hNpos : (0 : ℝ) < (Nc : ℝ) ^ (2 * (g.n + 1) ^ 2) := by positivity
  have hh : 1 ≤ (Nc : ℝ) ^ (2 * (g.n + 1) ^ 2) * h := by
    have := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        (measure_ne_top _ _)) h4
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
    simpa [Measure.real, h, r, m, Nc] using this
  have hhpos : 0 < h := by
    by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hNpos.le]
  have hlogh : -(2 * m ^ 2 * Real.log Nc) ≤ Real.log h := by
    have := Real.log_le_log (by norm_num) hh
    rw [Real.log_one, Real.log_mul hNpos.ne' hhpos.ne', Real.log_pow] at this
    have hcast : ((2 * (g.n + 1) ^ 2 : ℕ) : ℝ) = 2 * m ^ 2 := by push_cast [m]; ring
    rw [hcast] at this
    linarith
  -- partition function from below
  have h5 := wilsonPartition_ge l hβ0.le (by positivity : 0 ≤ r) haar
  have hrβ : β * (F * (4 * m ^ 2 * r)) = 8 * m ^ 4 * F := by
    simp only [r, δ]; field_simp; ring
  rw [hrβ] at h5
  have hZ := wilsonPartition_pos l β haar
  have hlogZ : L * Real.log h - 8 * m ^ 4 * F ≤ Real.log (wilsonPartition l β haar) := by
    have := Real.log_le_log (by positivity) h5
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at this
    linarith
  -- Jensen at `β / 2`
  have hj := wilson_energy_le_log_ratio l (show β / 2 < β by linarith) haar
  have hZh := wilsonPartition_le_one l (show 0 ≤ β / 2 by linarith) haar
  have hlogZh : Real.log (wilsonPartition l (β / 2) haar) ≤ 0 :=
    Real.log_nonpos (wilsonPartition_pos l _ haar).le hZh
  have hNc : (Nc : ℝ) = 2 * ⌈β⌉₊ + 1 := by simp [Nc, h1δ]
  rw [hNc] at hlogh
  have hE : β / 2 * ∫ U, wilsonEnergy U ∂wilsonLaw g l β haar ≤
      2 * m ^ 2 * L * Real.log (2 * ⌈β⌉₊ + 1) + 8 * m ^ 4 * F := by
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hlogh hL
    rw [show β - β / 2 = β / 2 by ring] at hj
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ0]
  nlinarith

end Frobenius

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.wilson_energy_le_log_ratio
#print axioms Foundations.Substitutions.WilsonTick.wilson_energy_le
