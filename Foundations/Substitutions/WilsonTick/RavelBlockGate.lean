import Foundations.Substitutions.WilsonTick.RavelBlockDensity

/-! # Survival of a finite coarse excitation from the placement multiplicity -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

variable {g : GaugeGroup} {l L : ℕ+} {m M : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- Normalize by the full multiplicity before comparing to an observable.
No independence between link values is required. -/
theorem array_response {I : Type} [Fintype I] (x : I → Site l)
    (inj : Function.Injective (fun i => x i 0)) (hl : 2 ≤ l.val) (hb : 0 ≤ β)
    (u : g.image) {F : Configuration g l → ℝ} (cf : Continuous F) :
    let μ := wilsonLaw g l β haar
    (∑ i, ((∫ U, F (editLink (axisLink (x i)) u⁻¹ U) ∂μ) - ∫ U, F U ∂μ))^2 ≤
      (Fintype.card I : ℝ) * (Real.exp (24*β*(gaugeCore g).price u) - 1) *
        ∫ U, F U ^ 2 ∂μ := by
  intro μ
  let S := fun i => linkScore β (axisLink (x i)) u
  have c (i) : Continuous (S i) := linkScore_continuous _ _ _
  have h := real_pair_cs μ (continuous_finsetSum Finset.univ fun i _ => c i) cf
  have hi (i) : Integrable (fun U => S i U * F U) μ := wilsonRealInt ((c i).mul cf)
  simp only [Finset.sum_mul] at h
  rw [integral_finsetSum _ fun i _ => hi i] at h
  have eq (i) := linkScore_response haar β (axisLink (x i)) u cf
  unfold S μ at h
  simp_rw [eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (collective_score haar x inj hl hb u)
    (integral_nonneg fun _ => sq_nonneg _))

theorem array_gate {I : Type} [Fintype I] [Nonempty I] (x : I → Site l)
    (inj : Function.Injective (fun i => x i 0)) (hl : 2 ≤ l.val) (hb : 0 ≤ β)
    (u : g.image) (budget : Real.exp (24*β*(gaugeCore g).price u) - 1 ≤ (Fintype.card I:ℝ)/4)
    {F : Configuration g l → ℝ} (cf : Continuous F) (bd : ∀ U, F U ∈ Set.Icc (0:ℝ) 1)
    (excite : ∀ i U, 1 ≤ F U + F (editLink (axisLink (x i)) u⁻¹ U)) :
    1/4 ≤ ∫ U, F U ∂wilsonLaw g l β haar := by
  let μ := wilsonLaw g l β haar
  let b := ∫ U, F U ∂μ
  let d := fun i => (∫ U, F (editLink (axisLink (x i)) u⁻¹ U) ∂μ) - b
  let n : ℝ := Fintype.card I
  have np : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have h (i) : 1-2*b ≤ d i := by
    have a : Integrable (fun U => F (editLink (axisLink (x i)) u⁻¹ U)) μ :=
      wilsonRealInt (cf.comp (editLink_continuous _ _))
    have q := integral_mono (integrable_const (1:ℝ)) ((wilsonRealInt cf).add a) (excite i)
    simp only [Pi.add_apply] at q
    rw [integral_add (wilsonRealInt cf) a,integral_const,probReal_univ,one_smul] at q
    unfold d b
    linarith
  have lo : n*(1-2*b) ≤ ∑ i, d i := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)
  have f2 : (∫ U, F U^2 ∂μ) ≤ 1 := by
    have q := integral_mono (μ := μ) (wilsonRealInt (cf.pow 2)) (integrable_const (1:ℝ))
      (fun U => show F U^2 ≤ 1 from pow_le_one₀ (bd U).1 (bd U).2)
    simpa using q
  have up : (∑ i, d i)^2 ≤ n * (n/4) :=
    (array_response haar x inj hl hb u cf).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left budget np.le) f2
        (integral_nonneg fun _ => sq_nonneg _) (by positivity : 0 ≤ n*(n/4))).trans_eq (mul_one _))
  change 1/4 ≤ b
  by_contra! bad
  have lt : n/2 < ∑ i, d i := by nlinarith
  nlinarith

def blockFace (L : ℕ+) (m M : ℕ) (U : Configuration g (dyadicLen L M)) :=
  plaqEnergy 0 baseFace (dyadicDown L m M U)

theorem block_face_excite (len : ∀ j, 1 < (dyadicLen L j).val)
    (P : EditPlacements g L m M) (i : P.I) (u : g.image) (U : Configuration g (dyadicLen L M)) :
    (gaugeCore g).price u ≤ 2 * (blockFace L m M (editLink (axisLink (P.x i)) u U) +
      blockFace L m M U) := by
  obtain ⟨v,hv,e⟩ := P.edit i u U
  unfold blockFace
  rw [e,← hv]
  let G := gaugeCore g
  let V := dyadicDown L m M U
  let W := plaquette V 0 0 1
  have a : plaquette (editLink (0,0) v V) 0 0 1 = v*W := first_edit (len m) 0 baseFace v V
  change G.price v ≤ 2 * (G.price (plaquette (editLink (0,0) v V) 0 0 1) + G.price W)
  rw [a]
  have move (x y : G.El) : G.price x ≤ 2 * (G.price (x*y)+G.price y) := by
    have t := G.chord_triangle (x*y) y⁻¹
    rw [mul_inv_cancel_right,G.chord_inv] at t
    nlinarith [pow_le_pow_left₀ (G.chord_nonneg x) t 2,G.chord_price x,
      G.chord_price (x*y),G.chord_price y,sq_nonneg (G.chord (x*y)-G.chord y)]
  exact move v W

theorem coarse_price_lower (len : ∀ j, 1 < (dyadicLen L j).val) (fit : m ≤ M)
    (hb : 0 ≤ β) (u : g.image) (hu : 0 < (gaugeCore g).price u)
    (budget : Real.exp (24*β*(gaugeCore g).price u)-1 ≤ (2:ℝ)^(M-m)/4) :
    (gaugeCore g).price u / 8 ≤
      ∫ U, blockFace L m M U ∂wilsonLaw g (dyadicLen L M) β haar := by
  obtain ⟨P⟩ := all_placements g L m len M fit
  have card : (Fintype.card P.I : ℝ) = 2^(M-m) := by exact_mod_cast P.count
  have : Nonempty P.I := Fintype.card_pos_iff.mp (by rw [P.count]; positivity)
  let c := (gaugeCore g).price u
  let B := blockFace (g := g) L m M
  let F := fun U => min 1 (2*B U/c)
  have cb : Continuous B := (plaqEnergy_continuous _ _).comp (dyadicDown_continuous L m M)
  have cf : Continuous F := continuous_const.min ((cb.const_mul _).div_const _)
  have nn (U) : 0 ≤ 2*B U/c := div_nonneg (mul_nonneg (by norm_num)
    (plaqEnergy_nonneg _ _ _)) hu.le
  have exc (i U) : 1 ≤ F U + F (editLink (axisLink (P.x i)) u⁻¹ U) := by
    let V := editLink (axisLink (P.x i)) u⁻¹ U
    have e0 := block_face_excite len P i u⁻¹ U
    have eq : (gaugeCore g).price u⁻¹ = c := (gaugeCore g).price_inv _
    have e : c ≤ 2*(B V+B U) := eq.ge.trans e0
    have s : 1 ≤ 2*B U/c + 2*B V/c := by
      rw [← add_div,le_div_iff₀ hu,one_mul]
      change c ≤ 2*(B V+B U) at e
      linarith
    change 1 ≤ min 1 (2*B U/c) + min 1 (2*B V/c)
    have a := nn U
    have b := nn V
    simp only [min_def]
    split_ifs <;> linarith
  let μ := wilsonLaw g (dyadicLen L M) β haar
  rw [← card] at budget
  have h := array_gate haar P.x P.inj (len M) hb u budget cf
    (fun U => ⟨le_min zero_le_one (nn U),min_le_left _ _⟩) exc
  have a : (1:ℝ)/4 ≤ ∫ U, 2*B U/c ∂μ :=
    h.trans (integral_mono (wilsonRealInt cf) (wilsonRealInt ((cb.const_mul _).div_const _))
      (fun U => min_le_right _ _))
  rw [integral_div,integral_const_mul,le_div_iff₀ hu] at a
  change c/8 ≤ ∫ U, B U ∂μ
  change 1/4*c ≤ 2 * ∫ U, B U ∂μ at a
  linarith

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.coarse_price_lower
