import Foundations.Substitutions.WilsonTick.RavelWilsonMomentLimit
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lattice Riemann sums for configuration tests

Configurations `Points k = (ℝ⁴)ᵏ` are flattened isometrically onto `ℝ^(k × 4)`; the
flattening preserves volume. This lets Mathlib's lattice Riemann-sum theorem
(`tendsto_tsum_div_pow_atTop_integral`) apply to the smeared lattice moments of the
challenge.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter
open scoped Topology

noncomputable section

/-- Flattening a configuration of `k` spacetime points into one Euclidean vector. -/
def flatten (k : ℕ) : Points k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k × Fin 4) where
  toFun x := WithLp.toLp 2 fun q => x q.1 q.2
  invFun y := WithLp.toLp 2 fun i => WithLp.toLp 2 fun a => y (i, a)
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := rfl
  right_inv y := rfl
  norm_map' x := by
    have hsq : ‖(WithLp.toLp 2 fun q : Fin k × Fin 4 => x q.1 q.2 :
        EuclideanSpace ℝ (Fin k × Fin 4))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Flat real coordinates of a configuration. -/
def flatCoord (k : ℕ) (x : Points k) : Fin k × Fin 4 → ℝ := WithLp.ofLp (flatten k x)

theorem flatCoord_measurePreserving (k : ℕ) :
    MeasurePreserving (flatCoord k) (volume : Measure (Points k)) volume :=
  MeasurePreserving.comp (PiLp.volume_preserving_ofLp (ι := Fin k × Fin 4))
    (flatten k).measurePreserving

/-- Back from flat coordinates. -/
def unflat (k : ℕ) (y : Fin k × Fin 4 → ℝ) : Points k := (flatten k).symm (WithLp.toLp 2 y)

theorem unflat_flatCoord (k : ℕ) (x : Points k) : unflat k (flatCoord k x) = x := by
  simp [unflat, flatCoord]

theorem continuous_unflat (k : ℕ) : Continuous (unflat k) :=
  (flatten k).symm.continuous.comp (PiLp.continuous_toLp 2 _)

/-- Integrals over configurations are integrals over flat coordinates. -/
theorem flatCoord_measurableEmbedding (k : ℕ) : MeasurableEmbedding (flatCoord k) := by
  let H := ((flatten k).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k × Fin 4 => ℝ))).toHomeomorph
  have hH : (H : Points k → (Fin k × Fin 4 → ℝ)) = flatCoord k := rfl
  rw [← hH]
  exact H.measurableEmbedding

theorem integral_points_eq_flat (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Points k → E) : ∫ x, F x = ∫ y, F (unflat k y) := by
  rw [← (flatCoord_measurePreserving k).integral_comp (flatCoord_measurableEmbedding k)]
  simp [unflat_flatCoord]

open Pointwise

/-- The half-open physical box `(-P/2, P/2]^(k × 4)` in flat coordinates. -/
def flatBox (k : ℕ) (P : ℝ) : Set (Fin k × Fin 4 → ℝ) := Set.univ.pi fun _ => Set.Ioc (-(P / 2)) (P / 2)

/-- The lattice `n⁻¹ ℤ^(k × 4)`. -/
abbrev flatLattice (k n : ℕ) : Set (Fin k × Fin 4 → ℝ) :=
  ((n : ℝ)⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × Fin 4))) :
    Submodule ℤ (Fin k × Fin 4 → ℝ))

/-- Flat coordinates of a lattice configuration placed at mesh `1/n`. -/
def latticePoint {k n : ℕ} {P : ℕ+} (x : Fin k → Site (P * ⟨n + 1, n.succ_pos⟩)) :
    Fin k × Fin 4 → ℝ :=
  fun q => ((n + 1 : ℕ) : ℝ)⁻¹ * (ZMod.valMinAbs (x q.1 q.2) : ℝ)

theorem latticePoint_mem {k n : ℕ} {P : ℕ+} (x : Fin k → Site (P * ⟨n + 1, n.succ_pos⟩)) :
    latticePoint x ∈ flatBox k P ∩ flatLattice k (n + 1) := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun q _ => ?_, ?_⟩
  · have hI : (x q.1 q.2).valMinAbs * 2 ∈ Set.Ioc (-(((P : ℕ) * (n + 1) : ℕ) : ℤ))
        (((P : ℕ) * (n + 1) : ℕ) : ℤ) := ZMod.valMinAbs_mem_Ioc (x q.1 q.2)
    obtain ⟨h1, h2⟩ := hI
    have h1' : -(((P : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) < (ZMod.valMinAbs (x q.1 q.2) : ℝ) * 2 := by
      exact_mod_cast h1
    have h2' : (ZMod.valMinAbs (x q.1 q.2) : ℝ) * 2 ≤ ((P : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast h2
    simp only [latticePoint, Set.mem_Ioc]
    constructor
    · rw [lt_inv_mul_iff₀ hn]; nlinarith
    · rw [inv_mul_le_iff₀ hn]; nlinarith
  · show latticePoint x ∈ ((((n + 1 : ℕ) : ℝ))⁻¹ • Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin k × Fin 4))) : Submodule ℤ (Fin k × Fin 4 → ℝ))
    rw [BoxIntegral.unitPartition.mem_smul_span_iff]
    intro q
    refine ⟨ZMod.valMinAbs (x q.1 q.2), ?_⟩
    simp only [latticePoint, eq_intCast]
    field_simp

theorem latticePoint_injective {k n : ℕ} {P : ℕ+} :
    Function.Injective (latticePoint (k := k) (n := n) (P := P)) := by
  intro x y h
  have hn : ((n + 1 : ℕ) : ℝ)⁻¹ ≠ 0 := by positivity
  funext i a
  have := congrFun h (i, a)
  simp only [latticePoint, mul_right_inj' hn, Int.cast_inj] at this
  exact ZMod.valMinAbs_inj.mp this

theorem latticePoint_surjective {k n : ℕ} {P : ℕ+} {y : Fin k × Fin 4 → ℝ}
    (hy : y ∈ flatBox k P ∩ flatLattice k (n + 1)) :
    ∃ x : Fin k → Site (P * ⟨n + 1, n.succ_pos⟩), latticePoint x = y := by
  obtain ⟨hbox, hlat⟩ := hy
  change y ∈ ((((n + 1 : ℕ) : ℝ))⁻¹ • Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin k × Fin 4))) : Submodule ℤ (Fin k × Fin 4 → ℝ)) at hlat
  rw [BoxIntegral.unitPartition.mem_smul_span_iff] at hlat
  choose z hz using hlat
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun i a => (z (i, a) : ZMod _), ?_⟩
  funext q
  have hzq : (z q : ℝ) = ((n + 1 : ℕ) : ℝ) * y q := by simpa using hz q
  have hb := hbox q (Set.mem_univ _)
  have hspec : ZMod.valMinAbs ((z q : ℤ) : ZMod ((P * ⟨n + 1, n.succ_pos⟩ : ℕ+) : ℕ)) = z q := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_⟩
    show z q * 2 ∈ Set.Ioc (-(((P : ℕ) * (n + 1) : ℕ) : ℤ)) (((P : ℕ) * (n + 1) : ℕ) : ℤ)
    obtain ⟨h1, h2⟩ := hb
    constructor
    · have : (-(((P : ℕ) * (n + 1) : ℕ) : ℝ)) < (z q : ℝ) * 2 := by
        rw [hzq]; push_cast; nlinarith
      exact_mod_cast this
    · have : (z q : ℝ) * 2 ≤ (((P : ℕ) * (n + 1) : ℕ) : ℝ) := by
        rw [hzq]; push_cast; nlinarith
      exact_mod_cast this
  show ((n + 1 : ℕ) : ℝ)⁻¹ *
    (ZMod.valMinAbs (Int.cast (z q) : ZMod ((P * ⟨n + 1, n.succ_pos⟩ : ℕ+) : ℕ)) : ℝ) = y q
  rw [hspec, hzq]
  field_simp

/-- **Lattice sums are Mathlib Riemann sums.** -/
theorem lattice_sum_eq_tsum {k n : ℕ} {P : ℕ+} {E : Type*} [NormedAddCommGroup E]
    (F : (Fin k × Fin 4 → ℝ) → E) :
    ∑ x : Fin k → Site (P * ⟨n + 1, n.succ_pos⟩), F (latticePoint x) =
      ∑' y : ↑(flatBox k P ∩ flatLattice k (n + 1)), F y := by
  let e : (Fin k → Site (P * ⟨n + 1, n.succ_pos⟩)) ≃ ↑(flatBox k P ∩ flatLattice k (n + 1)) :=
    Equiv.ofBijective (fun x => ⟨latticePoint x, latticePoint_mem x⟩)
      ⟨fun x y h => latticePoint_injective (congrArg Subtype.val h),
        fun y => (latticePoint_surjective y.2).imp fun x hx => Subtype.ext hx⟩
  rw [← e.tsum_eq, tsum_fintype]
  rfl

theorem flatBox_measurable (k : ℕ) (P : ℝ) : MeasurableSet (flatBox k P) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem flatBox_bounded (k : ℕ) (P : ℝ) : Bornology.IsBounded (flatBox k P) :=
  (isCompact_univ_pi fun _ => isCompact_Icc (a := -(P / 2)) (b := P / 2)).isBounded.subset
    (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)

theorem flatBox_frontier (k : ℕ) (P : ℝ) : volume (frontier (flatBox k P)) = 0 :=
  (convex_pi fun _ _ => convex_Ioc _ _).addHaar_frontier volume

/-- **Riemann sums of configuration tests converge.** If `G` is continuous and vanishes
outside the open box of side `P`, its lattice Riemann sums at mesh `1/(n+1)` converge to
`∫ G`. -/
theorem riemann_tendsto {k : ℕ} (P : ℕ+) (G : Points k → ℂ) (hG : Continuous G)
    (hsupp : ∀ x, G x ≠ 0 → ∀ i a, -((P : ℝ) / 2) < x i a ∧ x i a < (P : ℝ) / 2) :
    Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℝ)⁻¹ ^ (4 * k) : ℝ) : ℂ) *
        ∑ x : Fin k → Site (P * ⟨n + 1, n.succ_pos⟩), G (unflat k (latticePoint x)))
      atTop (𝓝 (∫ y, G y)) := by
  set s := flatBox k (P : ℝ)
  set H : (Fin k × Fin 4 → ℝ) → ℂ := fun y => G (unflat k y)
  have hH : Continuous H := hG.comp (continuous_unflat k)
  have hHs : ∀ y, y ∉ s → H y = 0 := by
    intro y hy
    by_contra hne
    apply hy
    intro q _
    have := hsupp (unflat k y) hne q.1 q.2
    exact ⟨this.1, this.2.le⟩
  have hcpt : HasCompactSupport H :=
    HasCompactSupport.intro (isCompact_univ_pi fun _ => isCompact_Icc (a := -((P : ℝ) / 2))
      (b := (P : ℝ) / 2)) fun y hy => hHs y fun hys => hy fun q _ =>
        Set.Ioc_subset_Icc_self (hys q (Set.mem_univ _))
  have hint : Integrable H := hH.integrable_of_hasCompactSupport hcpt
  -- real and imaginary parts separately
  have part : ∀ (φ : ℂ → ℝ), Continuous φ → φ 0 = 0 →
      Tendsto (fun n : ℕ => (∑' y : ↑(s ∩ flatLattice k (n + 1)), φ (H y)) /
        ((n + 1 : ℕ) : ℝ) ^ Fintype.card (Fin k × Fin 4)) atTop (𝓝 (∫ y, φ (H y))) := by
    intro φ hφ hφ0
    have base := tendsto_tsum_div_pow_atTop_integral (flatBox k (P : ℝ)) (fun y => φ (H y))
      (hφ.comp hH) (flatBox_bounded k P) (flatBox_measurable k P) (flatBox_frontier k P)
    have hset : ∫ y in s, φ (H y) = ∫ y, φ (H y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hHs y hy, hφ0]
    rw [hset] at base
    exact base.comp (tendsto_add_atTop_nat 1)
  have hre := part Complex.re Complex.continuous_re (by simp)
  have him := part Complex.im Complex.continuous_im (by simp)
  have hcard : Fintype.card (Fin k × Fin 4) = 4 * k := by simp [mul_comm]
  -- reassemble
  have hlim : (∫ y, G y) = ((∫ y, (H y).re : ℝ) : ℂ) + ((∫ y, (H y).im : ℝ) : ℂ) * Complex.I := by
    have h1 : ∫ y, (H y).re = (∫ y, H y).re := integral_re hint
    have h2 : ∫ y, (H y).im = (∫ y, H y).im := integral_im hint
    rw [integral_points_eq_flat k G, h1, h2]
    exact (Complex.re_add_im _).symm
  rw [hlim]
  refine ((Complex.continuous_ofReal.tendsto _).comp hre |>.add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)).congr fun n => ?_
  simp only [Function.comp_apply, hcard]
  rw [← lattice_sum_eq_tsum (fun y => (H y).re), ← lattice_sum_eq_tsum (fun y => (H y).im)]
  apply Complex.ext
  · simp only [H]; simp [Complex.re_sum, div_eq_inv_mul, inv_pow]
  · simp only [H]; simp [Complex.im_sum, div_eq_inv_mul, inv_pow]; ring

end

end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.riemann_tendsto
