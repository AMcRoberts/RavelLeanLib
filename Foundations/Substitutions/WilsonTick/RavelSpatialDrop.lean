import Foundations.Substitutions.WilsonTick.RavelWilsonTimeBoundary
import Foundations.Substitutions.WilsonTick.RavelTraceSpatial

/-! # One axial drop controls every spatial placement at the same time -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (hl : l.val = 2*h) (hh : 2 ≤ h)

omit [haar.IsHaarMeasure] in
include hl hh in
theorem reflect_shift_entry (d : Site l) (hd : d timeAxis = 0) {k j : ℕ}
    (hk : 1 ≤ k) (hk' : k+2 ≤ h) (hj : 1 ≤ j) (hj' : j+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    reflForm μ (placedRead (h := h) μ (d + tsite l k)) (sliceObs μ j) =
      sliceTwo μ 0 (d + tsite l (k+j+1)) := by
  let μ := wilsonLaw g l β haar
  let x := d + tsite l k
  let y := tsite l j
  have tx : siteTime x = k := by
    unfold x siteTime
    rw [Pi.add_apply,hd,zero_add]
    exact siteTime_tsite (by omega)
  have ty : siteTime y = j := siteTime_tsite (by omega)
  have eq : d + tsite l (k+j+1) + reflSite y = x := by
    unfold x y
    rw [reflSite_tsite,add_assoc]
    congr 1
    funext i
    by_cases a : i = timeAxis
    · subst i
      simp only [tsite,Pi.add_apply,Pi.single_eq_same]
      push_cast
      ring
    · simp [tsite,a]
  change reflForm μ (placedRead (h := h) μ x) (placedRead μ y) = _
  rw [reflect_placed (β := β) hl hh haar (x := x) (y := y) (by omega) (by omega)
    (by omega) (by omega),sliceTwo_comm]
  simpa only [zero_add,eq] using sliceTwo_shift (β := β) haar 0 (d+tsite l (k+j+1)) (reflSite y)

include hl hh in
theorem spatial_difference_sq (hb : 0 ≤ β) (d : Site l) (hd : d timeAxis = 0)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hm : m+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    let A := sliceF μ
    (sliceTwo μ 0 (d + tsite l (2*k+1)) - sliceTwo μ 0 (d + tsite l (k+m+1)))^2 ≤
      A (2*k+1) * (A (2*k+1) - 2*A (k+m+1) + A (2*m+1)) := by
  intro μ A
  let x := d + tsite l k
  have tx : siteTime x = k := by
    unfold x siteTime
    rw [Pi.add_apply,hd,zero_add]
    exact siteTime_tsite (by omega)
  let X := placedRead (h := h) μ x
  let Y := sliceObs (h := h) μ k
  let Z := sliceObs (h := h) μ m
  have cx : Continuous X := placedRead_continuous _ _
  have cy : Continuous Y := sliceObs_continuous _ _
  have cz : Continuous Z := sliceObs_continuous _ _
  have cu : Continuous (Y-Z) := cy.sub cz
  have diag : reflForm μ X X = A (2*k+1) := by
    unfold X
    rw [reflect_placed (β := β) hl hh haar (x := x) (y := x) (by omega) (by omega)
      (by omega) (by omega),diagonal_placed,tx]
  have mixed : reflForm μ X (Y-Z) =
      sliceTwo μ 0 (d + tsite l (2*k+1)) - sliceTwo μ 0 (d + tsite l (k+m+1)) := by
    have e : reflForm μ X (Y-Z) = reflForm μ X Y - reflForm μ X Z := by
      unfold reflForm
      simp only [Pi.sub_apply,mul_sub]
      rw [integral_sub (reflForm_integrable μ cx cy) (reflForm_integrable μ cx cz)]
    rw [e,show 2*k=k+k by omega]
    exact congrArg₂ (· - ·) (reflect_shift_entry (β := β) haar hl hh d hd hk (by omega) hk (by omega))
      (reflect_shift_entry (β := β) haar hl hh d hd hk (by omega) (by omega) hm)
  have diff : reflForm μ (Y-Z) (Y-Z) = A (2*k+1) - 2*A (k+m+1) + A (2*m+1) := by
    have a : reflForm μ Y Y = A (k+k+1) :=
      reflForm_slices hl hh haar hk (by omega) hk (by omega)
    have b : reflForm μ Y Z = A (k+m+1) :=
      reflForm_slices hl hh haar hk (by omega) (by omega) hm
    have c : reflForm μ Z Z = A (m+m+1) :=
      reflForm_slices hl hh haar (by omega) hm (by omega) hm
    rw [show Y-Z = fun u => Y u + (-1:ℝ)*Z u by funext u; simp [sub_eq_add_neg],
      reflForm_expand μ cy cz, wilson_reflForm_symm (β := β) hl hh haar cz cy,
      a,b,c,two_mul k,two_mul m]
    ring
  have cs := reflForm_cs hl hh hb haar cx cu
  rw [wilson_reflForm_symm (β := β) hl hh haar cu cx,mixed,diff,diag] at cs
  linarith

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.spatial_difference_sq
