import Foundations.Substitutions.WilsonTick.RavelAxisPeak

/-! # An unbounded normalization cost produces an axial plaquette excess -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ} {l : ℕ+} {h : ℕ}

theorem face_excess {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (hl : l.val = 2*h) (hh : 2 ≤ h) (hb : 0 ≤ β)
    (d : Site l) (i : Axis) (hi : i ≠ timeAxis) (large : 4 ≤ axisTicks d i)
    (sig : 0 < |sliceTwo (wilsonLaw g l β haar) 0 d|) :
    let μ := wilsonLaw g l β haar
    ∃ f : Directions, ∃ j : ℕ, axisTicks d i ≤ j+2 ∧ j ≤ axisTicks d i+2 ∧
      PlacedFace h f j ∧ |sliceTwo μ 0 d| ≤ 72 * |facePair μ 0 (tsite l j) f f| := by
  intro μ
  let n := axisTicks d i
  have fit : n ≤ h := by unfold n axisTicks; omega
  let A := |sliceTwo μ 0 d|
  have pos : 0 < A := sig
  by_contra! u
  have bound (f : Directions) (j : ℕ) (a : n ≤ j+2) (b : j ≤ n+2) (q : PlacedFace h f j) :
      |facePair μ 0 (tsite l j) f f| ≤ A/72 := by
    have e : 72 * |facePair μ 0 (tsite l j) f f| < A := u f j a b q
    linarith
  have v : A ≤ 36 * (A/72) := by
    rcases le_total (d i).val (l.val-(d i).val) with e|e
    · have sep : d i - (0:Site l) i = (n : ZMod l.val) := by
        simp [n,axisTicks,min_eq_left e]
      conv_lhs => unfold A; rw [sliceTwo_comm]
      exact sliceTwo_spatial_axis_bound_placed haar hl hh hb i hi d 0 large fit sep
        (by positivity) bound
    · have sep : (0:Site l) i - d i = (n : ZMod l.val) := by
        unfold n axisTicks
        rw [min_eq_right e,Nat.cast_sub (d i).val_lt.le,ZMod.natCast_self,ZMod.natCast_zmod_val]
        rfl
      exact sliceTwo_spatial_axis_bound_placed haar hl hh hb i hi 0 d large fit sep
        (by positivity) bound
  linarith

theorem width_shift (N n j : ℕ) (lo : 4 ≤ n) (h : n ≤ j+2) :
    stripWidth N n ≤ 2 * stripWidth N j := by
  have a : (n:ℝ) ≤ 2*j := by exact_mod_cast (show n ≤ 2*j by omega)
  unfold stripWidth
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply min_le_min (by norm_num)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right a (by positivity)

def axialFace (g : GaugeGroup) (slope : ℝ) (N p j : ℕ) (f : Directions) :=
  let C := ravelWilsonFamily g slope
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  stripWidth N j ^ 8 * (traceNormalization g slope N ^ 2 *
    |facePair μ 0 (tsite _ j) f f|)

theorem broad_to_face (hs : 0 < slope)
    (d : Site (ravelLattice g slope N p)) (i : Axis) (hi : i ≠ timeAxis)
    (large : 4 ≤ axisTicks d i)
    (sig : 0 < stripWidth N (axisTicks d i)^8 *
      |traceDisplacement g slope (traceNormalization g slope) N p d|) :
    ∃ f j, axisTicks d i ≤ j+2 ∧ j ≤ axisTicks d i+2 ∧
      PlacedFace ((p+1)*(N+2)) f j ∧ stripWidth N (axisTicks d i)^8 *
        |traceDisplacement g slope (traceNormalization g slope) N p d| ≤
          18432 * axialFace g slope N p j f := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  let Z := traceNormalization g slope N
  have eq : |traceDisplacement g slope (traceNormalization g slope) N p d| =
      Z^2 * |sliceTwo μ 0 d| := by
    unfold traceDisplacement
    dsimp only
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  rw [eq] at sig ⊢
  have pos := pos_of_mul_pos_right (pos_of_mul_pos_right sig (by positivity)) (sq_nonneg _)
  obtain ⟨f,j,a,b,q,e⟩ := face_excess C.haar (ravel_lattice_even slope N p)
    (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs.le N p) d i hi large pos
  refine ⟨f,j,a,b,q,?_⟩
  apply (mul_le_mul (pow_le_pow_left₀ (width_bounds _ _).1 (width_shift N _ _ large a) 8)
    (mul_le_mul_of_nonneg_left e (sq_nonneg Z)) (by positivity) (by positivity)).trans_eq
  unfold axialFace
  dsimp only [Z,C,μ]
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.broad_to_face
