import Foundations.Substitutions.WilsonTick.RavelSpatialOrder

/-! # Signed spatial differences paid by a single axial difference -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 2 ≤ h)

def spatialDoublet (d : Site l) (hd : d timeAxis = 0) (v : ℝ) : SlicePacket l Bool where
  point := fun b => if b then d else 0
  spatial := by intro i; cases i <;> simp [hd]
  weight := fun b => if b then v else 1

include hl hh in
theorem spatial_symmetry (d : Site l) (hd : d timeAxis = 0) {k : ℕ}
    (hk : 1 ≤ k) (hf : k+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    sliceTwo μ 0 (d+tsite l (2*k+1)) = sliceTwo μ 0 (-d+tsite l (2*k+1)) := by
  intro μ
  let x := d + tsite l k
  let y := tsite l k
  have tx : siteTime x = k := by
    unfold x siteTime
    rw [Pi.add_apply,hd,zero_add]
    exact siteTime_tsite (by omega)
  have ty : siteTime y = k := siteTime_tsite (by omega)
  have eq : -d + tsite l (k+k+1) + reflSite x = y := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      simp only [x,y,Pi.add_apply,Pi.neg_apply,tsite,Pi.single_eq_same,reflSite_time,hd]
      push_cast
      ring
    · simp [x,y,reflSite_space _ hi,tsite,hi]
  rw [two_mul,← reflect_shift_entry (β := β) haar hl hh d hd hk hf hk hf]
  change reflForm μ (placedRead (h := h) μ x) (placedRead μ y) = _
  rw [wilson_reflForm_symm (β := β) hl hh haar (placedRead_continuous μ x)
    (placedRead_continuous μ y),reflect_placed (β := β) hl hh haar (x := y) (y := x)
    (by omega) (by omega) (by omega) (by omega),sliceTwo_comm]
  simpa only [zero_add,eq] using sliceTwo_shift (β := β) haar 0
    (-d + tsite l (k+k+1)) (reflSite x)

include hl hh in
theorem doublet_eval (d : Site l) (hd : d timeAxis = 0) {v : ℝ} (hv : v^2 = 1)
    {k : ℕ} (hk : 1 ≤ k) (hf : k+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    (spatialDoublet d hd v).corr μ (2*k+1) =
      2 * (sliceF μ (2*k+1) + v * sliceTwo μ 0 (d + tsite l (2*k+1))) := by
  intro μ
  simp only [SlicePacket.corr,Fintype.sum_bool,spatialDoublet,if_true,Bool.false_eq_true,
    if_false,sub_self,zero_sub,sub_zero,zero_add,← sq,hv]
  rw [← spatial_symmetry (β := β) haar hl hh d hd hk hf]
  change _ = 2 * (sliceTwo μ 0 (tsite l (2*k+1)) + _)
  ring

include hl hh in
theorem spatial_modulus (hb : 0 ≤ β) (d : Site l) (hd : d timeAxis = 0)
    {k m : ℕ} (hk : 1 ≤ k) (le : k ≤ m) (fit : 2*m+1 ≤ h) :
    let μ := wilsonLaw g l β haar
    |sliceTwo μ 0 (d+tsite l (2*k+1)) - sliceTwo μ 0 (d+tsite l (2*m+1))| ≤
      sliceF μ (2*k+1) - sliceF μ (2*m+1) := by
  intro μ
  have b (v : ℝ) := (spatialDoublet d hd v).corr_antitone haar hl hh hb hk le fit
  have a := b 1
  have c := b (-1)
  dsimp only at a c
  rw [doublet_eval haar hl hh d hd (by norm_num : (1:ℝ)^2 = 1) (by omega) (by omega),
    doublet_eval haar hl hh d hd (by norm_num : (1:ℝ)^2 = 1) hk (by omega)] at a
  rw [doublet_eval haar hl hh d hd (by norm_num : (-1:ℝ)^2 = 1) (by omega) (by omega),
    doublet_eval haar hl hh d hd (by norm_num : (-1:ℝ)^2 = 1) hk (by omega)] at c
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.spatial_modulus
