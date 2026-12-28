import research.CausalCylinderCollisionMatrix
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)
local notation "G" => native B Q
local notation "R" => SpaceTime.translations G
local notation "X" => TraceSpace S.spectrum
local notation "E" => CrossTime.sectorSpace B

open UV.Recut (radius radius_positive radius_small)
variable (hg : g.IsSimple)

theorem determinant_zero (d : ℕ) [Nontrivial (Fin d)] (x : X) :
    (collision B Q d x).det = 0 ↔ rest B Q 0 x = 0 := by
  constructor
  · intro zero
    by_contra nz
    have real : 0 < 1 + (d:ℝ) * (‖kept B Q 0 x‖^2 / ‖rest B Q 0 x‖^2) :=
      add_pos_of_pos_of_nonneg one_pos (by positivity)
    have pos := Complex.ofReal_ne_zero.mpr real.ne'
    rw [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_div] at pos
    rw [determinant B Q x nz] at zero
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (sq_pos_of_pos (norm_pos_iff.mpr nz)).ne')) pos zero
  intro z
  rw [matrix_formula,z,norm_zero,zero_pow (by decide : 2 ≠ 0),Complex.ofReal_zero,
    zero_smul,zero_add,Matrix.det_vecMulVec]

include hs in
theorem one_matrix (d : ℕ) [Nontrivial (Fin d)] (i : ℕ) :
    (collision B Q d (states B.E.cut i)).det = 0 ↔ agrees S 0 := by
  rw [determinant_zero,one_probe B Q hs 0]
  constructor
  · intro z
    exact propagate B Q _ (probe_live B i) ((Source.full_iff G _).mp z)
  intro full
  exact (Source.full_iff G _).mpr (by rw [full];trivial)

def axis (S : Row g slope m o hm F) (i : ℕ) :=
  zoomWeight (radius i) * S.timeRead (radius i)

def discriminant (S : Row g slope m o hm F) (i : ℕ) :=
  axis S i ^ 2 - price S i ^ 2

include Q in
theorem full_size (i : ℕ) : ‖states B.E.cut (2*i)‖^2 = S.timeRead (radius i) := by
  have e := gap B Q i
  have h := split_size B Q 0 (states B.E.cut (2*i))
  exact h.symm.trans e

include hs in
theorem measured_det (i : ℕ) :
    (zoomWeight (radius i) ^ 2 : ℝ) • (collision B Q 2 (states B.E.cut (2*i))).det =
      ((discriminant S i):ℂ) := by
  rw [Matrix.det_fin_two,collision]
  simp only [Matrix.of_apply,if_true,if_false,one_ne_zero,zero_ne_one]
  have e : ‖kept B Q 0 (states B.E.cut (2*i))‖^2 = limitPair S i := (modal B Q hs i).symm
  rw [full_size B Q,e,Complex.real_smul,discriminant,axis,price]
  push_cast
  ring

include B Q hs in
theorem ordered (i : ℕ) : 0 ≤ price S i ∧ price S i ≤ axis S i := by
  have nn : 0 ≤ zoomWeight (radius i) := mul_nonneg (pow_nonneg (radius_positive _).le _) (sq_nonneg _)
  rw [price,modal B Q hs i,axis,← gap B Q i]
  exact ⟨mul_nonneg nn (sq_nonneg _),mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) nn⟩

include B Q hs in
theorem limit_iff_det {a : ℝ} (lim : Tendsto (axis S) atTop (𝓝 a)) {b : ℝ} (bp : 0 ≤ b) :
    Tendsto (price S) atTop (𝓝 b) ↔
      Tendsto (discriminant S) atTop (𝓝 (a^2-b^2)) := by
  constructor
  · intro h
    exact (lim.pow 2).sub (h.pow 2)
  intro h
  have sq := (lim.pow 2).sub h
  rw [sub_sub_cancel] at sq
  have root := sq.sqrt
  rw [Real.sqrt_sq bp] at root
  exact root.congr fun i => by
    change Real.sqrt (axis S i ^ 2 - (axis S i ^ 2 - price S i ^ 2)) = _
    rw [sub_sub_cancel,Real.sqrt_sq (ordered B Q hs i).1]

include B Q hs in
theorem det_calibration {a k : ℝ} (lim : Tendsto (axis S) atTop (𝓝 a))
    (disc : Tendsto (discriminant S) atTop (𝓝 k)) (room : k < a^2) :
    Tendsto (price S) atTop (𝓝 (Real.sqrt (a^2-k))) ∧ 0 < Real.sqrt (a^2-k) := by
  have p := Real.sqrt_pos.mpr (sub_pos.mpr room)
  refine ⟨(limit_iff_det B Q hs lim p.le).mpr ?_,p⟩
  rwa [Real.sq_sqrt (sub_nonneg.mpr room.le),sub_sub_cancel]

#print axioms one_matrix
#print axioms measured_det
#print axioms det_calibration

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

