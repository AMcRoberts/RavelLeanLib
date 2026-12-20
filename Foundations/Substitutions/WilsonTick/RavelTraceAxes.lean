import Foundations.Substitutions.WilsonTick.RavelTraceSpatial

/-! # Oriented plaquette correlations on all four axes -/

namespace Foundations.Substitutions.WilsonTick
open YangMills MeasureTheory
noncomputable section

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}

def centeredFace (μ : Measure (Configuration g l)) (x : Site l) (d : Directions)
    (U : Configuration g l) : ℝ :=
  plaqEnergy x d U - ∫ V, plaqEnergy 0 d V ∂μ

def facePair (μ : Measure (Configuration g l)) (x y : Site l) (d e : Directions) : ℝ :=
  ∫ U, centeredFace μ x d U * centeredFace μ y e U ∂μ

/-- The reflected base moves back one link precisely for the normal faces. -/
def faceStep (d : Directions) : ℕ := if d.val.2 = timeAxis then 1 else 0

def faceMirror (x : Site l) (d : Directions) : Site l :=
  reflSite x - tsite l (faceStep d)

private def faceRead (μ : Measure (Configuration g l)) (x : Site l) (d : Directions)
    (X : PosLink (l := l) h → g.image) :=
  centeredFace μ x d (recon X 1 1)

private theorem faceRead_continuous (μ : Measure (Configuration g l)) (x : Site l) (d : Directions) :
    Continuous (faceRead (h := h) μ x d) :=
  ((plaqEnergy_continuous x d).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))).sub continuous_const

private theorem faceRead_eq_pair (hl : l.val = 2*h) (hh : 2 ≤ h)
    (μ : Measure (Configuration g l)) {x y : Site l} {d e : Directions}
    (hx : plaqPos h (x,d)) (hy : plaqPos h (y,e)) :
    reflForm μ (faceRead (h := h) μ x d) (faceRead μ y e) =
      facePair μ x (faceMirror y e) d e := by
  have er : reflPlaq (y,e) = (faceMirror y e,e) := by
    by_cases he : e.val.2 = timeAxis <;> simp [faceMirror,faceStep,reflPlaq,he,tsite]
  have a (U : Configuration g l) := plaqE_posPart hl (by omega) hx U
  have b (U : Configuration g l) := plaqE_mirPart hl (by omega) hy U
  simp only [er] at a b
  simp only [reflForm, faceRead, centeredFace, facePair, a,b]

variable {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]

theorem facePair_shift (x y z : Site l) (d e : Directions) :
    facePair (wilsonLaw g l β haar) (x+z) (y+z) d e =
      facePair (wilsonLaw g l β haar) x y d e := by
  let μ := wilsonLaw g l β haar
  have eq := wilsonLaw_integral_shift z β haar
    (fun U => centeredFace μ x d U * centeredFace μ y e U)
  simp only [centeredFace,plaqEnergy_shiftConf] at eq
  exact eq

theorem facePair_permute (σ : Equiv.Perm Axis) (x y : Site l) (d e : Directions) :
    facePair (wilsonLaw g l β haar) x y d e =
      facePair (wilsonLaw g l β haar) (permuteSite σ x) (permuteSite σ y)
        (permuteDirections σ d) (permuteDirections σ e) := by
  let μ := wilsonLaw g l β haar
  have hz : permuteSite σ (0 : Site l) = 0 := rfl
  have mean (d : Directions) :
      (∫ U, plaqEnergy 0 d U ∂μ) = ∫ U, plaqEnergy 0 (permuteDirections σ d) U ∂μ := by
    have e := wilsonLaw_integral_permute σ β haar (plaqEnergy (0 : Site l) d)
    simp only [plaqEnergy_permute,hz] at e
    exact e.symm
  have eq := wilsonLaw_integral_permute σ β haar
    (fun U => centeredFace μ x d U * centeredFace μ y e U)
  refine eq.symm.trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  simp only [centeredFace,plaqEnergy_permute]
  rw [mean d,mean e]

/-- A self-pair on a reflected copy has a purely axial separation. -/
private theorem face_diagonal (x : Site l) (d : Directions) :
    facePair (wilsonLaw g l β haar) x (faceMirror x d) d d =
      facePair (wilsonLaw g l β haar) 0 (tsite l (2*siteTime x+1+faceStep d)) d d := by
  have eq : tsite l (2*siteTime x+1+faceStep d) + faceMirror x d = x := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      simp only [tsite,faceMirror,Pi.add_apply,Pi.sub_apply,Pi.single_eq_same,reflSite_time,siteTime]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · simp [faceMirror,tsite,hi,reflSite]
  have E := facePair_shift (β := β) haar 0 (tsite l (2*siteTime x+1+faceStep d))
    (faceMirror x d) d d
  rw [eq,zero_add] at E
  unfold facePair at *
  simpa only [mul_comm] using E

variable [haar.IsHaarMeasure]

/-- Two independently oriented faces. No spatial separation enters the
right hand side. The two lengths use their own normal link offsets. -/
theorem facePair_sq_le_axial (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)
    (x y : Site l) (d e : Directions) {t s : ℕ}
    (ht : 1 ≤ t) (ht' : t+2 ≤ h) (hs : 1 ≤ s) (hs' : s+2 ≤ h)
    (hd : x timeAxis - y timeAxis = ((t+s+1+faceStep e : ℕ) : ZMod l.val)) :
    let μ := wilsonLaw g l β haar
    facePair μ x y d e ^ 2 ≤
      facePair μ 0 (tsite l (2*t+1+faceStep d)) d d *
      facePair μ 0 (tsite l (2*s+1+faceStep e)) e e := by
  let μ := wilsonLaw g l β haar
  let b := tsite l s
  let z := faceMirror b e - y
  let a := x + z
  have hb : siteTime b = s := siteTime_tsite (by omega)
  have ha : siteTime a = t := by
    have ea : a timeAxis = (t : ZMod l.val) := by
      simp only [a,z,faceMirror,b,tsite,Pi.add_apply,Pi.sub_apply,reflSite_time,Pi.single_eq_same]
      push_cast at hd
      linear_combination hd
    rw [siteTime, ea, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hx := (symE_plaqPos hl (x := a) (by omega) (by omega)).1 d
  have hy := (symE_plaqPos hl (x := b) (by omega) (by omega)).1 e
  have fx := faceRead_continuous (h := h) μ a d
  have fy := faceRead_continuous (h := h) μ b e
  have cs := reflForm_cs hl hh hβ haar fx fy
  rw [wilson_reflForm_symm (β := β) hl hh haar fy fx,
      faceRead_eq_pair hl hh _ hx hy, faceRead_eq_pair hl hh _ hx hx,
      faceRead_eq_pair hl hh _ hy hy, face_diagonal, face_diagonal,ha,hb] at cs
  have eq := facePair_shift (β := β) haar x y z d e
  rw [show y + z = faceMirror b e by unfold z; abel] at eq
  rw [eq] at cs
  dsimp only [μ] at *
  nlinarith


def PlacedFace (h : ℕ) (d : Directions) (j : ℕ) :=
  ∃ t : ℕ, 1 ≤ t ∧ t+2 ≤ h ∧ 2*t+1 ≤ h+1 ∧ j = 2*t+1+faceStep d

omit [haar.IsHaarMeasure] in
theorem reflected_face_diagonal (hl : l.val = 2*h) (hh : 2 ≤ h)
    (d : Directions) {t : ℕ} (lo : 1 ≤ t) (fit : t+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    let F := fun X : PosLink (l := l) h → g.image =>
      centeredFace μ (tsite l t) d (recon X 1 1)
    reflForm μ F F = facePair μ 0 (tsite l (2*t+1+faceStep d)) d d := by
  have a : siteTime (tsite l t) = t := siteTime_tsite (by omega)
  have p := (symE_plaqPos hl (x := tsite l t) (by omega) (by omega)).1 d
  exact (faceRead_eq_pair hl hh _ p p).trans ((face_diagonal (β := β) haar _ _).trans
    (by rw [a]))

include haar in
/-- Every direction of separation uses only axial correlations within two
ticks of its exact separation. -/
theorem facePair_axis_bound_placed (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)
    (i : Axis) (x y : Site l) (d e : Directions) {n : ℕ} (hn : 4 ≤ n) (nh : n ≤ h)
    (sep : x i - y i = (n : ZMod l.val)) {B : ℝ} (hB : 0 ≤ B)
    (axis : ∀ (f : Directions) (j : ℕ), n ≤ j+2 → j ≤ n+2 → PlacedFace h f j →
      |facePair (wilsonLaw g l β haar) 0 (tsite l j) f f| ≤ B) :
    |facePair (wilsonLaw g l β haar) x y d e| ≤ B := by
  let σ := Equiv.swap timeAxis i
  let D := permuteDirections σ d
  let E := permuteDirections σ e
  let t := (n - 1 - faceStep E) / 2
  let s := n - 1 - faceStep E - t
  have hd : faceStep D ≤ 1 := by unfold faceStep; split <;> omega
  have he : faceStep E ≤ 1 := by unfold faceStep; split <;> omega
  have hs : t+s+1+faceStep E = n := by unfold s t; omega
  have diff : t ≤ s ∧ s ≤ t+1 := by unfold s t; omega
  have eq : (permuteSite σ x) timeAxis - (permuteSite σ y) timeAxis =
      ((t+s+1+faceStep E : ℕ) : ZMod l.val) := by
    change x (σ.symm timeAxis) - y (σ.symm timeAxis) = _
    simpa [σ,hs] using sep
  have cs := facePair_sq_le_axial haar hl hh hβ (permuteSite σ x) (permuteSite σ y) D E
    (t := t) (s := s) (by omega) (by omega) (by omega) (by omega) eq
  rw [facePair_permute haar σ]
  apply (sq_le_sq₀ (abs_nonneg _) hB).mp
  rw [sq_abs,pow_two B]
  exact cs.trans ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul (axis D _ (by omega) (by omega) ⟨t,by omega,by omega,by omega,rfl⟩) (axis E _ (by omega) (by omega) ⟨s,by omega,by omega,by omega,rfl⟩)
      (abs_nonneg _) hB))



include haar in
/-- Every direction of separation uses only axial correlations within two
ticks of its exact separation. -/
theorem facePair_axis_bound (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)
    (i : Axis) (x y : Site l) (d e : Directions) {n : ℕ} (hn : 4 ≤ n) (nh : n ≤ h)
    (sep : x i - y i = (n : ZMod l.val)) {B : ℝ} (hB : 0 ≤ B)
    (axis : ∀ (f : Directions) (j : ℕ), n ≤ j+2 → j ≤ n+2 →
      |facePair (wilsonLaw g l β haar) 0 (tsite l j) f f| ≤ B) :
    |facePair (wilsonLaw g l β haar) x y d e| ≤ B := by
  exact facePair_axis_bound_placed haar hl hh hβ i x y d e hn nh sep hB (fun f j a b _ => axis f j a b)

private abbrev FaceSlot := Bool × Directions

/-- Both halves of a spatial plaquette coincide. For a temporal plaquette
the second half sits one time link earlier. -/
private def slotSite (x : Site l) (a : FaceSlot) : Site l :=
  if a.1 = true ∧ a.2.val.2 = timeAxis then x - eT l else x

private theorem slot_sum (x : Site l) (U : Configuration g l) :
    (∑ a : FaceSlot, plaqEnergy (slotSite x a) a.2 U) = 2 * symE x U := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  unfold symE spatialE temporalE
  rw [mul_add, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d.val.2 = timeAxis <;> simp [slotSite,hd] <;> ring

omit [haar.IsHaarMeasure] in
private theorem centered_slot_sum (x : Site l) (U : Configuration g l) :
    let μ := wilsonLaw g l β haar
    (∑ a : FaceSlot, centeredFace μ (slotSite x a) a.2 U) =
      2 * (symE x U - sliceMean μ) := by
  let μ := wilsonLaw g l β haar
  have e (a : FaceSlot) : (∫ V, plaqEnergy 0 a.2 V ∂μ) =
      ∫ V, plaqEnergy (slotSite x a) a.2 V ∂μ := by
    have hs := wilsonLaw_integral_shift (slotSite x a) β haar (plaqEnergy (0 : Site l) a.2)
    simp only [plaqEnergy_shiftConf, zero_add] at hs
    exact hs.symm
  have mean : ∑ a : FaceSlot, (∫ V, plaqEnergy 0 a.2 V ∂μ) = 2 * sliceMean μ := by
    simp_rw [e]
    rw [← integral_finsetSum _ (fun a _ => (plaqEnergy_continuous _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp_rw [slot_sum]
    rw [integral_const_mul]
    exact congrArg (2 * ·) (sliceMean_eq haar x)
  dsimp only [centeredFace]
  rw [Finset.sum_sub_distrib,slot_sum,mean,mul_sub]

omit [haar.IsHaarMeasure] in
theorem sliceTwo_face_sum (x y : Site l) :
    let μ := wilsonLaw g l β haar
    (∑ a : FaceSlot, ∑ b : FaceSlot,
      facePair μ (slotSite x a) (slotSite y b) a.2 b.2) = 4 * sliceTwo μ x y := by
  let μ := wilsonLaw g l β haar
  let F (z : Site l) (a : FaceSlot) (U : Configuration g l) :=
    centeredFace μ (slotSite z a) a.2 U
  have c (z : Site l) (a : FaceSlot) : Continuous (F z a) :=
    (plaqEnergy_continuous _ _).sub continuous_const
  have I (a b : FaceSlot) : Integrable (fun U => F x a U * F y b U) μ :=
    ((c x a).mul (c y b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∑ a, ∑ b, ∫ U, F x a U * F y b U ∂μ) = 4 * sliceTwo μ x y
  simp_rw [← integral_finsetSum _ (fun b _ => I _ b)]
  rw [← integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => I a b),
    sliceTwo, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have e (z) : ∑ a, F z a U = 2 * (symE z U - sliceMean μ) :=
    centered_slot_sum haar z U
  rw [e,e]
  ring

/-- The whole centered trace is controlled at a spatial separation, including
equal-time pairs, by axial plaquette autocorrelations. -/
theorem sliceTwo_spatial_axis_bound_placed (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)
    (i : Axis) (hi : i ≠ timeAxis) (x y : Site l) {n : ℕ} (hn : 4 ≤ n) (nh : n ≤ h)
    (sep : x i - y i = (n : ZMod l.val)) {B : ℝ} (hB : 0 ≤ B)
    (axis : ∀ (f : Directions) (j : ℕ), n ≤ j+2 → j ≤ n+2 → PlacedFace h f j →
      |facePair (wilsonLaw g l β haar) 0 (tsite l j) f f| ≤ B) :
    |sliceTwo (wilsonLaw g l β haar) x y| ≤ 36 * B := by
  let μ := wilsonLaw g l β haar
  have same (z : Site l) (a : FaceSlot) : slotSite z a i = z i := by
    unfold slotSite
    split <;> simp [eT,hi]
  have bnd (a b : FaceSlot) :
      |facePair μ (slotSite x a) (slotSite y b) a.2 b.2| ≤ B :=
    facePair_axis_bound_placed haar hl hh hβ i _ _ _ _ hn nh (by rw [same,same]; exact sep) hB axis
  have hsum : |4 * sliceTwo μ x y| ≤ 144 * B := by
    rw [← sliceTwo_face_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : FaceSlot, ∑ _ : FaceSlot, B :=
        Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun b _ => bnd a b)
      _ = _ := by simp [show Fintype.card FaceSlot = 12 by decide]; ring
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hsum
  change |sliceTwo μ x y| ≤ _
  linarith

/-- The whole centered trace is controlled at a spatial separation, including
equal-time pairs, by axial plaquette autocorrelations. -/
theorem sliceTwo_spatial_axis_bound (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)
    (i : Axis) (hi : i ≠ timeAxis) (x y : Site l) {n : ℕ} (hn : 4 ≤ n) (nh : n ≤ h)
    (sep : x i - y i = (n : ZMod l.val)) {B : ℝ} (hB : 0 ≤ B)
    (axis : ∀ (f : Directions) (j : ℕ), n ≤ j+2 → j ≤ n+2 →
      |facePair (wilsonLaw g l β haar) 0 (tsite l j) f f| ≤ B) :
    |sliceTwo (wilsonLaw g l β haar) x y| ≤ 36 * B := by
  exact sliceTwo_spatial_axis_bound_placed haar hl hh hβ i hi x y hn nh sep hB (fun f j a b _ => axis f j a b)


end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.facePair_sq_le_axial

#print axioms Foundations.Substitutions.WilsonTick.sliceTwo_spatial_axis_bound
