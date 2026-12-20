import Foundations.Substitutions.WilsonTick.RavelCornerAction

/-! # Every spatial reflection of the local trace has the same axial law -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

def signedSlice (b : AxisBits) (x : Site l) (U : Configuration g l) :=
  (cornerAction x b U + cornerAction x (turnBit timeAxis b) U)/2

theorem turnBit_invol (i : Axis) : Function.Involutive (turnBit i) := by
  intro b
  funext j
  by_cases e : j=i <;> simp [turnBit,e]

theorem turnBit_comm (i j : Axis) (b : AxisBits) :
    turnBit i (turnBit j b) = turnBit j (turnBit i b) := by
  by_cases e : i=j
  · subst i; rfl
  funext k
  by_cases a : k=i <;> by_cases c : k=j <;> simp_all [turnBit,Ne.symm e]

theorem signedSlice_front (x : Site l) (U : Configuration g l) :
    signedSlice (fun _ => false) x U = symE x U := by
  have a (d : Directions) : cornerBase x d (fun _ => false) = x := by
    funext i; simp [cornerBase]
  have e (d : Directions) : cornerBase x d (turnBit timeAxis (fun _ => false)) =
      if d.val.2 = timeAxis then x-eT l else x := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      have ne := Ne.symm (directions_fst_ne d)
      by_cases hd : d.val.2 = timeAxis
      · simp [cornerBase,turnBit,eT,hd]
      · simp [cornerBase,turnBit,hd,ne,Ne.symm hd]
    · split <;> simp [cornerBase,turnBit,eT,hi]
  unfold signedSlice cornerAction symE spatialE temporalE
  simp_rw [a,e]
  rw [← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_add_distrib,Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by split_ifs <;> ring

theorem signedSlice_turn (hl : l.val = 2*h) (hh : 2 ≤ h) (i : Axis)
    (b : AxisBits) (x : Site l) (U : Configuration g l) :
    signedSlice b x (turnConf i U) = signedSlice (turnBit i b) (turnSite i x) U := by
  unfold signedSlice
  rw [cornerAction_turn hl hh,cornerAction_turn hl hh,turnBit_comm i timeAxis]

theorem turn_integral (hl : l.val = 2*h) (hh : 2 ≤ h) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (i : Axis) (F : Configuration g l → ℝ) :
    ∫ U, F (turnConf i U) ∂wilsonLaw g l β haar = ∫ U, F U ∂wilsonLaw g l β haar := by
  let σ := Equiv.swap timeAxis i
  let μ := wilsonLaw g l β haar
  let H := fun U => F (permuteConf σ U)
  have a := wilsonLaw_integral_permute σ β haar (fun U => H (reflConf U))
  have b := wilsonLaw_integral_reflConf (β := β) hl (by omega) haar (fun U => (H U:ℂ))
  rw [integral_complex_ofReal,integral_complex_ofReal,Complex.ofReal_inj] at b
  exact a.trans (b.trans (wilsonLaw_integral_permute σ β haar F))

theorem all_bits (P : AxisBits → Prop) (a : P (fun _ => false))
    (step : ∀ i b, P b → P (turnBit i b)) : ∀ b, P b := by
  have clear (b : AxisBits) (i : Axis) (h : P (Function.update b i false)) : P b := by
    cases e : b i with
    | false => simpa [← e] using h
    | true =>
      have u : turnBit i (Function.update b i false) = b := by
        funext j
        by_cases q : j=i <;> simp [turnBit,q,e]
      exact u ▸ step i _ h
  intro b
  apply clear b 0
  apply clear _ 1
  apply clear _ 2
  apply clear _ 3
  convert a using 1
  funext i
  fin_cases i <;> simp [Function.update]

theorem axial_orbit (hl : l.val = 2*h) (hh : 2 ≤ h) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (x y : Site l)
    (ax : ∀ i, i ≠ timeAxis → x i = 0) (ay : ∀ i, i ≠ timeAxis → y i = 0)
    (F : ℝ → ℝ → ℝ) (b : AxisBits) :
    let μ := wilsonLaw g l β haar
    (∫ U, F (signedSlice b x U) (signedSlice b y U) ∂μ) =
      ∫ U, F (symE x U) (symE y U) ∂μ := by
  intro μ
  induction b using all_bits with
  | a => simp_rw [signedSlice_front]
  | step i b ih =>
    by_cases h : i = timeAxis
    · subst i
      have e (z : Site l) (U : Configuration g l) :
          signedSlice (turnBit timeAxis b) z U = signedSlice b z U := by
        unfold signedSlice
        rw [turnBit_invol timeAxis b,add_comm]
      simp_rw [e]
      exact ih
    · have tx : turnSite i x = x := by unfold turnSite; rw [show -x i = x i by rw [ax i h,neg_zero],Function.update_eq_self]
      have ty : turnSite i y = y := by unfold turnSite; rw [show -y i = y i by rw [ay i h,neg_zero],Function.update_eq_self]
      have e := turn_integral (β := β) hl hh haar i
        (fun U => F (signedSlice b x U) (signedSlice b y U))
      simp only [signedSlice_turn hl hh,tx,ty] at e
      exact e.trans ih

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.axial_orbit
