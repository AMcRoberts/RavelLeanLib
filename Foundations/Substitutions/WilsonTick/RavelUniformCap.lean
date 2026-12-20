import Foundations.Substitutions.WilsonTick.RavelRowMotion

/-! # A weighted plane probe at the second interior slice -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β K : ℝ}

theorem gate_plane (U V : Configuration g l)
    (eq : ∀ e : Site l × Axis, e.2 ≠ timeAxis → siteTime e.1 = 0 → U e = V e) :
    faceGate β K U = faceGate β K V := by
  have p : plaqEnergy 0 baseFace U = plaqEnergy 0 baseFace V := by
    apply plaqEnergy_congr
    change plaquette U 0 0 1 = plaquette V 0 0 1
    rw [plaquette,plaquette]
    rw [eq (0,0) (by simp [timeAxis]) (by simp [siteTime]),
      eq (0+Pi.single (0:Axis) 1,1) (by simp [timeAxis]) (by simp [siteTime,timeAxis]),
      eq (0+Pi.single (1:Axis) 1,0) (by simp [timeAxis]) (by simp [siteTime,timeAxis]),
      eq (0,1) (by simp [timeAxis]) (by simp [siteTime])]
  rw [faceGate,faceGate,p]

theorem gate_fixed {x : Site l} (hx : siteTime x = 1) (i : Axis) (u : g.image)
    (U : Configuration g l) : faceGate β K (editLink (x,i) u U) = faceGate β K U := by
  apply gate_plane
  intro e _ h
  apply Function.update_of_ne
  rintro rfl
  simp [hx] at h

theorem gate_refl (U : Configuration g l) : faceGate β K (reflConf U) = faceGate β K U := by
  apply gate_plane
  rintro ⟨x,i⟩ hi hx
  have z : x timeAxis = 0 := (ZMod.val_eq_zero _).mp hx
  have eq : reflS x = x := by simp [reflS,z]
  change i ≠ timeAxis at hi
  simp [reflConf,reflLinkS,orientAxis,hi,eq]

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 3 ≤ h) (hb : 0 ≤ β)

include hl hh hb in
theorem gate_reflection {x : Site l} (hx : siteTime x = 2) (K : ℝ) :
    let μ := wilsonLaw g l β haar
    let M := ∫ U, faceGate β K U ∂μ
    2 * (β * (∫ U, symE x U * faceGate β K U ∂μ) - β * sliceMean μ * M) ≤
      β^2 * sliceF μ 4 + M := by
  intro μ M
  let B := faceGate (g := g) (l := l) β K
  let F := fun U : Configuration g l => symE x U - sliceMean μ
  let A := fun U => β * F U - B U
  have cf : Continuous F := (symE_continuous x).sub continuous_const
  have cb : Continuous B := faceGate_continuous β K
  have ca : Continuous A := (cf.const_mul _).sub cb
  have site (U : Configuration g l) := sym_site hl (by omega) (x := x) (by omega) (by omega) U
  have loc : PZLocal h (fun U => (A U : ℂ)) := by
    intro U V same
    have e : B U = B V :=
      gate_plane _ _ (fun z hi ht => same z (Or.inr ⟨hi,Or.inl ht⟩))
    change ((β * F U - B U : ℝ) : ℂ) = ((β * F V - B V : ℝ) : ℂ)
    unfold F
    rw [(site U).1 V same,e]
  have pos := wilson_site_rp_conf hl (by omega) hb haar
    (Complex.continuous_ofReal.comp ca) loc
  simp only [Function.comp_apply,Complex.conj_ofReal,← Complex.ofReal_mul,
    integral_complex_ofReal,Complex.ofReal_re] at pos
  have br (U) : B (reflConf U) = B U := gate_refl U
  have same : (∫ U, F (reflConf U) * B U ∂μ) = ∫ U, F U * B U ∂μ := by
    have e := wilsonLaw_integral_reflConf (β := β) hl (by omega) haar
      (fun U => ((F U * B U : ℝ) : ℂ))
    simp only [br,integral_complex_ofReal,Complex.ofReal_inj] at e
    exact e
  have diag : (∫ U, F U * F (reflConf U) ∂μ) = sliceF μ 4 := by
    have z : x timeAxis = (2 : ZMod l.val) := by
      have t := ZMod.natCast_zmod_val (x timeAxis)
      change ((siteTime x:ℕ) : ZMod l.val) = x timeAxis at t
      simpa [hx] using t.symm
    have e : Pi.single timeAxis (-((4:ℕ):ZMod l.val)) + x = reflS x := by
      funext i
      by_cases hi : i = timeAxis
      · subst i; simp [z,reflS]; ring
      · simp [hi,reflS]
    have q := sliceTwo_shift (β := β) haar 0 (Pi.single timeAxis (-((4:ℕ):ZMod l.val))) x
    rw [zero_add,e] at q
    simp only [F,(site _).2]
    exact q.trans (sliceCorr_neg (β := β) haar _)
  have pt (U) : A U * A (reflConf U) ≤ β^2 * (F U * F (reflConf U)) -
      β * (F U * B U) - β * (F (reflConf U) * B U) + B U := by
    have r : B U ∈ Set.Icc (0:ℝ) 1 := gate_range _ _ _
    unfold A
    rw [br]
    nlinarith [mul_nonneg r.1 (sub_nonneg.mpr r.2)]
  let X := fun U => β^2 * (F U * F (reflConf U))
  let Y := fun U => β * (F U * B U)
  let Z := fun U => β * (F (reflConf U) * B U)
  have ix : Integrable X μ := wilsonRealInt ((cf.mul (cf.comp reflConf_continuous)).const_mul _)
  have iy : Integrable Y μ := wilsonRealInt ((cf.mul cb).const_mul _)
  have iz : Integrable Z μ := wilsonRealInt (((cf.comp reflConf_continuous).mul cb).const_mul _)
  have xy : Integrable (fun U => X U - Y U) μ := ix.sub iy
  have xyz : Integrable (fun U => X U - Y U - Z U) μ := xy.sub iz
  have ib : Integrable B μ := wilsonRealInt cb
  have p := pos.trans (integral_mono (wilsonRealInt (ca.mul (ca.comp reflConf_continuous)))
    (xyz.add ib) pt)
  simp only [Pi.add_apply] at p
  rw [integral_add xyz ib,integral_sub xy iz,integral_sub ix iy] at p
  unfold X Y Z at p
  rw [integral_const_mul,integral_const_mul,integral_const_mul,diag,same] at p
  have fy : (∫ U, F U * B U ∂μ) = (∫ U, symE x U * B U ∂μ) - sliceMean μ * M := by
    have i : Integrable (fun U => symE x U * B U) μ := wilsonRealInt ((symE_continuous _).mul cb)
    simp only [F,sub_mul]
    rw [integral_sub i (ib.const_mul _),integral_const_mul]
  rw [fy] at p
  change 2 * (β * (∫ U, symE x U * B U ∂μ) - β * sliceMean μ * M) ≤ β^2 * sliceF μ 4 + M
  change 0 ≤ _ - _ - _ + M at p
  linarith

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.gate_reflection
