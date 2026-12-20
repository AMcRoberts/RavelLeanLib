import Foundations.Substitutions.WilsonTick.RavelCloverConvergence

/-! # Transmission of the original boundary gate to the centered stencil -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

theorem slice_le_clover (x : Site l) (U : Configuration g l) :
    symE x U ≤ 16 * cloverEnergy x U := by
  have h (b : AxisBits) : 0 ≤ cornerAction x b U :=
    Finset.sum_nonneg fun _ _ => plaqEnergy_nonneg _ _ _
  rw [clover_as_slices,mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0),← signedSlice_front]
  exact Finset.single_le_sum (fun b _ => div_nonneg (add_nonneg (h b) (h _)) (by norm_num : (0:ℝ) ≤ 2))
    (Finset.mem_univ _)

theorem clover_site (hl : l.val = 2*h) (hh : 3 ≤ h) {x : Site l} (hx : siteTime x = 2)
    (U : Configuration g l) :
    (∀ V, (∀ e, PZ h e → U e = V e) → cloverEnergy x U = cloverEnergy x V) ∧
    cloverEnergy x (reflConf U) = cloverEnergy (reflS x) U := by
  constructor
  · intro V same
    unfold cloverEnergy cornerAction
    refine congrArg (· / 16) (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_)
    have lo : 1 ≤ siteTime (cornerBase x d b) ∧ siteTime (cornerBase x d b) ≤ 2 := by
      by_cases hb : (timeAxis = d.val.1 ∨ timeAxis = d.val.2) ∧ b timeAxis = true
      · have e : siteTime (cornerBase x d b) = siteTime (x-eT l) := by
          simp only [siteTime,cornerBase,if_pos hb,eT,Pi.sub_apply,Pi.single_eq_same]
        rw [e,siteTime_sub_eT hl (by omega) (by omega)]
        omega
      · have e : siteTime (cornerBase x d b) = siteTime x := by
          simp only [siteTime,cornerBase,if_neg hb,sub_zero]
        omega
    have pos : plaqPosS h (cornerBase x d b,d) := by
      unfold plaqPosS
      dsimp only
      by_cases hd : d.val.2 = timeAxis
      · exact .inr ⟨hd,by omega⟩
      · exact .inl ⟨hd,lo.1,by omega⟩
    obtain ⟨a,b',c,d'⟩ := plaqPosS_links hl pos
    apply plaqEnergy_congr
    rw [plaquette,same _ a,same _ b',same _ c,same _ d']
    rfl
  · unfold cloverEnergy
    simp_rw [cornerAction_refl hl (by omega : 2 ≤ h)]
    exact congrArg (· / 16) (Equiv.sum_comp (turnBit_invol timeAxis).toPerm
      (fun b => cornerAction (reflS x) b U))

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (hl : l.val = 2*h) (hh : 3 ≤ h) (hb : 0 ≤ β)

include hl hh hb in
theorem clover_gate_reflection {x : Site l} (hx : siteTime x = 2) (K : ℝ) :
    let μ := wilsonLaw g l β haar
    let M := ∫ U, faceGate β K U ∂μ
    2 * (β * (∫ U, cloverEnergy x U * faceGate β K U ∂μ) - β * sliceMean μ * M) ≤
      β^2 * cloverPair μ 0 (tsite l 4) + M := by
  intro μ M
  let B := faceGate (g := g) (l := l) β K
  let F := fun U : Configuration g l => cloverEnergy x U - sliceMean μ
  let A := fun U => β * F U - B U
  have cf : Continuous F := (clover_cont x).sub continuous_const
  have cb : Continuous B := faceGate_continuous β K
  have ca : Continuous A := (cf.const_mul _).sub cb
  have site (U : Configuration g l) := clover_site hl hh hx U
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
  have diag : (∫ U, F U * F (reflConf U) ∂μ) = cloverPair μ 0 (tsite l 4) := by
    have z : x timeAxis = (2 : ZMod l.val) := by
      have t := ZMod.natCast_zmod_val (x timeAxis)
      change ((siteTime x:ℕ) : ZMod l.val) = x timeAxis at t
      simpa [hx] using t.symm
    have e : Pi.single timeAxis (-((4:ℕ):ZMod l.val)) + x = reflS x := by
      funext i
      by_cases hi : i = timeAxis
      · subst i; simp [z,reflS]; ring
      · simp [hi,reflS]
    have q := clover_pair_shift (β := β) haar 0 (Pi.single timeAxis (-((4:ℕ):ZMod l.val))) x
    rw [zero_add,e] at q
    simp only [F,(site _).2]
    apply q.trans
    have z0 : Pi.single timeAxis (-((4:ℕ):ZMod l.val)) = -tsite l 4 := by
      funext i
      by_cases a : i = timeAxis <;> simp [tsite,a]
    rw [z0,clover_comm]
    simpa using (clover_pair_shift (β := β) haar (-tsite l 4) 0 (tsite l 4)).symm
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
  have fy : (∫ U, F U * B U ∂μ) = (∫ U, cloverEnergy x U * B U ∂μ) - sliceMean μ * M := by
    have i : Integrable (fun U => cloverEnergy x U * B U) μ := wilsonRealInt ((clover_cont _).mul cb)
    simp only [F,sub_mul]
    rw [integral_sub i (ib.const_mul _),integral_const_mul]
  rw [fy] at p
  change 2 * (β * (∫ U, cloverEnergy x U * B U ∂μ) - β * sliceMean μ * M) ≤ β^2 * cloverPair μ 0 (tsite l 4) + M
  change 0 ≤ _ - _ - _ + M at p
  linarith


end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clover_gate_reflection
