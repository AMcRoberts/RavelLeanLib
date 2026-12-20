import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVRowMatch
import Foundations.Substitutions.WilsonTick.FieldContinuumBlockMatch

/-! # Insertion and ownership on the Wilson trace sector

The common space is the energy law at the finest radius of the interval.
The original normalizing constants are kept in the branch densities.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
open MeasureTheory Filter Topology YangMills Set Doeblin
open scoped ENNReal
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ} {i j n : ℕ}

def prob (ρ : Measure ℝ) (n : ℕ) := ρ.withDensity fun E =>
  ENNReal.ofReal (Real.exp (-radius n*E) / energyRead ρ (radius n))

def branch (ρ : Measure ℝ) (n j : ℕ) (E : ℝ) :=
  energyRead ρ (radius n) / energyRead ρ (radius j) *
    Real.exp ((radius n-radius j)*max E 0)

theorem probability (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0) (n : ℕ) :
    IsProbabilityMeasure (prob ρ n) := by
  have p := read_pos cut nz (radius_positive n)
  constructor
  rw [prob,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((energyRead_integrable cut (radius_positive n)).div_const _)
      (Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le p.le),integral_div]
  change ENNReal.ofReal (energyRead ρ (radius n) / energyRead ρ (radius n)) = 1
  rw [div_self p.ne',ENNReal.ofReal_one]

theorem branch_mass (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) (nz : ρ ≠ 0)
    (n j : ℕ) : (∫ E, branch ρ n j E ∂prob ρ n) = 1 := by
  have p := read_pos cut nz (radius_positive n)
  have q := read_pos cut nz (radius_positive j)
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  rw [prob,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ E, Real.exp (-radius j*E)/energyRead ρ (radius j) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [pos] with E ep
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le p.le),smul_eq_mul,
        branch,max_eq_left ep]
      have a : Real.exp (-radius n*E)*Real.exp ((radius n-radius j)*E) =
          Real.exp (-radius j*E) := by rw [← Real.exp_add]; ring_nf
      field_simp
      ring_nf at a ⊢
      exact a
    _ = 1 := by rw [integral_div]; exact div_self q.ne'

theorem branch_bounds (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0) (le : j ≤ n) (E : ℝ) :
    0 ≤ branch ρ n j E ∧ branch ρ n j E ≤ energyRead ρ (radius n)/energyRead ρ (radius j) := by
  have p := read_pos cut nz (radius_positive n)
  have q := read_pos cut nz (radius_positive j)
  unfold branch
  exact ⟨by positivity,mul_le_of_le_one_right (div_pos p q).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (radius_anti le)) (le_max_right _ _)))⟩

theorem shared_reference (ij : i ≤ j)
    (E : ℝ) : Real.exp ((radius n-radius i)*max E 0) ≤
      Real.exp ((radius n-radius j)*max E 0) := by
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (radius_anti ij) _) (le_max_right _ _))

def packingPrice (i n : ℕ) := zoomWeight (radius i) / zoomWeight (radius n)

theorem falling
    (no : ∀ j, i ≤ j → j < n → ¬ Match G j)
    (p : ∀ j, 0 < G (radius j)) (ij : i ≤ j) (jn : j ≤ n) :
    zoomWeight (radius n)*G (radius n) ≤ zoomWeight (radius j)*G (radius j) := by
  have step (k : ℕ) (jk : j ≤ k) (kn : k ≤ n) :
      zoomWeight (radius k)*G (radius k) ≤ zoomWeight (radius j)*G (radius j) := by
    induction k,jk using Nat.le_induction with
    | base => exact le_rfl
    | succ k le ih =>
      apply le_trans _ (ih (by omega))
      exact (not_le.mp (fun h => no k (ij.trans le) kn ⟨p k,h⟩)).le
  exact step n jn le_rfl

/-- Either a physical gain pays the clock inside the interval or the
maximal-family insertion theorem covers the entire interval on one law.
In the latter case every branch owns the indicated part of the first one. -/
theorem window_insertion (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (nz : ρ ≠ 0)
    (le : i ≤ n) (fit : radius i ≤ traceRadius) :
    (∃ j ∈ Ico i n, Match G j) ∨
    (∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ Icc i n ∧ (S.card:ℝ) ≤ 2*packingPrice i n ∧
      ∀ j ∈ Icc i n,
      (∃ k ∈ S, 1/(2*packingPrice i n) ≤
        ∫ E, min (branch ρ n j E) (branch ρ n k E) ∂prob ρ n) ∧
      ∀ E, (packingPrice i n)⁻¹ * branch ρ n i E ≤ branch ρ n j E) := by
  by_cases win : ∃ j ∈ Ico i n, Match G j
  · exact .inl win
  right
  obtain ⟨cut,hn,_,_,read,_⟩ := R
  have := probability cut nz n
  have p (j) : 0 < energyRead ρ (radius j) := read_pos cut nz (radius_positive j)
  have gp (j) : 0 < G (radius j) := by rw [read _ (radius_positive _)]; exact p j
  have nf := (radius_anti le).trans fit
  have wp := zoomWeight_pos (radius_positive n) (nf.trans_lt radius_lt)
  have one : 1 ≤ packingPrice i n := (one_le_div wp).mpr
    (zoomWeight_mono (radius_positive n) (radius_anti le) fit)
  have no : ∀ j, i ≤ j → j < n → ¬ Match G j :=
    fun j a b w => win ⟨j,⟨a,b⟩,w⟩
  have ratios (j) (h : j ∈ Icc i n) :
      energyRead ρ (radius n)/energyRead ρ (radius j) ≤ packingPrice i n := by
    rw [packingPrice,div_le_div_iff₀ (p j) wp,mul_comm _ (zoomWeight _)]
    have f := falling no gp h.1 h.2
    rw [read _ (radius_positive n),read _ (radius_positive j)] at f
    exact f.trans (mul_le_mul_of_nonneg_right
      (zoomWeight_mono (radius_positive j) (radius_anti h.1) fit) (p j).le)
  have ub (j) (h : j ∈ Icc i n) (E) :=
    (branch_bounds cut nz h.2 E).2.trans (ratios j h)
  have nn (j) (h : j ∈ Icc i n) (E) := (branch_bounds cut nz h.2 E).1
  have bm (j) (h : j ∈ Icc i n) : BM (branch ρ n j) :=
    ⟨by unfold branch; fun_prop,packingPrice i n,fun E => by rw [abs_of_nonneg (nn j h E)]; exact ub j h E⟩
  obtain ⟨S,sub,card,cover⟩ := bounded_density_forced_match (μ := prob ρ n)
    (Icc i n) (branch ρ n) one bm nn ub (fun j _ => branch_mass cut hn nz n j)
  refine ⟨S,sub,card,fun j hj => ⟨cover j hj,fun E => ?_⟩⟩
  have e := (limit_order L hs (radius_positive n) (radius_anti hj.2)).2
  rw [read _ (radius_positive j),read _ (radius_positive n)] at e
  have h1 := (one_le_div (p j)).mpr e
  have mp : 0 < packingPrice i n := zero_lt_one.trans_le one
  have h2 : (packingPrice i n)⁻¹ * (energyRead ρ (radius n)/energyRead ρ (radius i)) ≤ 1 :=
    (inv_mul_le_iff₀ mp).mpr (by rw [mul_one]; exact ratios i ⟨le_rfl,le⟩)
  rw [branch,branch,← mul_assoc]
  exact mul_le_mul (h2.trans h1) (shared_reference hj.1 E)
    (Real.exp_pos _).le (div_pos (p n) (p j)).le

end
end Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.window_insertion

