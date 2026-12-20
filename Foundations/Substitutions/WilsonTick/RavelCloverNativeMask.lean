import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodEscape

/-! # Reflection across a cut with arbitrary occupied plaquettes -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Masks
variable {l : ℕ+} {h : ℕ} {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]

abbrev Mask (l : ℕ+) := Site l → Bool

def halfMask (h : ℕ) (M : Mask l) : Mask l :=
  fun x => if siteTime x < h then M x else false

def mirror (M : Mask l) : Mask l := fun x => M (reflSite x)

def copy (h : ℕ) (M : Mask l) : Mask l :=
  fun x => if siteTime x < h then M x else M (reflSite x)

def term (β D : ℝ) (d : Directions) (M : Mask l) (x : Site l) (U : Configuration g l) :=
  if M x then β/2 * plaqEnergy x d U - D else 0

def weight (β D : ℝ) (d : Directions) (M : Mask l) (U : Configuration g l) :=
  Real.exp (∑ x, term β D d M x U)

def score (β D : ℝ) (d : Directions) (M : Mask l) :=
  ∫ U, weight β D d M U ∂wilsonLaw g l β haar

theorem weight_cont (β D : ℝ) (d : Directions) (M : Mask l) :
    Continuous (weight (g := g) β D d M) := by
  apply Real.continuous_exp.comp
  apply continuous_finsetSum
  intro x _
  unfold term
  by_cases e : M x = true
  · simp only [if_pos e]
    exact ((plaqEnergy_continuous _ _).const_mul _).sub continuous_const
  · simp only [if_neg e]
    exact continuous_const

omit [IsProbabilityMeasure haar] in
theorem score_nn (β D : ℝ) (d : Directions) (M : Mask l) : 0 ≤ score haar β D d M :=
  integral_nonneg fun _ => Real.exp_nonneg _

theorem local_half (β D : ℝ) (d : Directions) (M : Mask l) (U V : Configuration g l)
    (e : ∀ x, siteTime x < h → plaqEnergy x d U = plaqEnergy x d V) :
    weight β D d (halfMask h M) U = weight β D d (halfMask h M) V := by
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases a : siteTime x < h
  · simp [term,halfMask,a,e x a]
  · simp [term,halfMask,a]

theorem divided (hl : l.val = 2*h) (β D : ℝ) (d : Directions)
    (R : Configuration g l → Configuration g l)
    (e : ∀ x, siteTime x < h → ∀ U, plaqEnergy x d (R U) = plaqEnergy (reflSite x) d U)
    (M : Mask l) (U : Configuration g l) :
    weight β D d M U =
      weight β D d (halfMask h M) U * weight β D d (halfMask h (mirror M)) (R U) := by
  unfold weight
  rw [← Real.exp_add]
  apply congrArg Real.exp
  have eq := Equiv.sum_comp (Function.Involutive.toPerm reflSite (reflSite_reflSite (l := l)))
    (fun x => term β D d (halfMask h (mirror M)) x (R U))
  rw [← eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = _ + term β D d (halfMask h (mirror M)) (reflSite x) (R U)
  have lt := siteTime_lt x
  have rev := siteTime_refl x
  by_cases a : siteTime x < h
  · simp [term,halfMask,a,show ¬ siteTime (reflSite x) < h by omega]
  · have b : siteTime (reflSite x) < h := by omega
    simp [term,halfMask,mirror,a,b,e _ b,reflSite_reflSite]

theorem reflected (hl : l.val = 2*h) (β D : ℝ) (d : Directions)
    (R : Configuration g l → Configuration g l)
    (e : ∀ x, siteTime x < h → ∀ U, plaqEnergy x d (R U) = plaqEnergy (reflSite x) d U)
    (M : Mask l) (U : Configuration g l) :
    weight β D d (copy h M) U =
      weight β D d (halfMask h M) U * weight β D d (halfMask h M) (R U) := by
  have left : halfMask h (copy h M) = halfMask h M := by
    funext x
    by_cases a : siteTime x < h <;> simp [halfMask,copy,a]
  have right : halfMask h (mirror (copy h M)) = halfMask h M := by
    funext x
    by_cases a : siteTime x < h
    · simp [halfMask,mirror,copy,a,reflSite_reflSite,show ¬ siteTime (reflSite x) < h by rw [siteTime_refl]; omega]
    · simp [halfMask,a]
  rw [divided hl β D d R e (copy h M),left,right]

variable [haar.IsHaarMeasure]

theorem cut_bound (hl : l.val = 2*h) (hh : 2 ≤ h) (hb : 0 ≤ β)
    (D : ℝ) (d : Directions) (M : Mask l) :
    score haar β D d M ^ 2 ≤ score haar β D d (copy h M) * score haar β D d (copy h (mirror M)) := by
  obtain ⟨R,e,cs⟩ := wilson_energy_cut hl hh haar hb d
  let F := weight (g := g) β D d (halfMask h M)
  let G := weight (g := g) β D d (halfMask h (mirror M))
  have q := cs F G (weight_cont _ _ _ _) (weight_cont _ _ _ _)
    (local_half β D d M) (local_half β D d (mirror M))
  unfold score
  simp_rw [reflected hl β D d R e]
  simp_rw [divided hl β D d R e M]
  exact q

end Masks

end
end Foundations.Substitutions.WilsonTick.CloverNative
