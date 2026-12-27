import Foundations.Substitutions.YangMills.PisotSpacetime
/-! Lorentz and spacetime transport of the native mass shells.

The packet law uses spatial Lebesgue measure, so pullback on each shell
includes the square root of its absolute Jacobian. This preserves the
Hilbert norm, including the vacuum summand, for arbitrary spatial momenta.
The group acts on tests by the inverse affine transformation. -/
namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Model Model.PisotMassGap Filter Function
open scoped Topology InnerProductSpace ENNReal Classical
noncomputable section
abbrev Frame := Momentum →L[ℝ] Momentum
def Preserves (A : Frame) : Prop :=
  ∀ p, square (A p) = square p ∧ (A p ∈ cone ↔ p ∈ cone)

theorem reflect_coords (p : Momentum) :
    ∃ q : Momentum, energy q = energy p ∧ space q = - space p := by
  let q : Momentum := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (-space p).ofLp (energy p))
  exact ⟨q,Fin.snoc_last (α := fun _ : Fin 4 => ℝ) (energy p) (-space p).ofLp,
    by ext i; exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i⟩

def rev (p : Momentum) := (reflect_coords p).choose
theorem rev_energy (p : Momentum) : energy (rev p) = energy p := (reflect_coords p).choose_spec.1
theorem rev_space (p : Momentum) : space (rev p) = -space p := (reflect_coords p).choose_spec.2

theorem coords_eq {p q : Momentum} (e : energy p = energy q) (s : space p = space q) : p = q := by
  ext i
  induction i using Fin.lastCases with
  | last => exact e
  | cast i => exact congrArg (fun x : Spatial => x i) s

theorem rev_rev (p : Momentum) : rev (rev p) = p := by
  apply coords_eq
  · rw [rev_energy,rev_energy]
  · rw [rev_space,rev_space,neg_neg]

theorem rev_square (p : Momentum) : square (rev p) = square p := by
  rw [square,square,rev_space,norm_neg,rev_energy]

theorem rev_cone (p : Momentum) : rev p ∈ cone ↔ p ∈ cone := by
  change ‖space (rev p)‖ ≤ energy (rev p) ↔ _
  rw [rev_space,norm_neg,rev_energy]
  rfl

theorem pairing (p q : Momentum) :
    inner ℝ (rev p) q = -(inner ℝ (space p) (space q)) + energy p * energy q := by
  have e (x : Momentum) : inner ℝ x q =
      inner ℝ (space x) (space q) + energy x * energy q := by
    rw [PiLp.inner_apply,Fin.sum_univ_castSucc,PiLp.inner_apply]
    congr 1
    exact Real.inner_apply _ _
  rw [e,rev_space,inner_neg_left,rev_energy]

theorem polarize (p q : Momentum) :
    2 * inner ℝ (rev p) q = square (p+q) - square p - square q := by
  have es : space (p+q) = space p + space q := by ext; rfl
  have et : energy (p+q) = energy p + energy q := rfl
  rw [pairing,square,square,square,es,et,norm_add_sq_real]
  ring

theorem dual_preserves {A B : Frame} (h : Preserves A) (ab : ∀ p, A (B p) = p) :
    Preserves A.adjoint := by
  have inv (p : Momentum) : A.adjoint p = rev (B (rev p)) := by
    apply ext_inner_right ℝ
    intro q
    rw [ContinuousLinearMap.adjoint_inner_left]
    apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
    have e := polarize (A (B (rev p))) (A q)
    rw [← map_add,(h _).1,(h _).1,(h _).1,ab,rev_rev,← polarize] at e
    exact e
  intro p
  rw [inv,rev_square,rev_cone,← (h (B (rev p))).1,← (h (B (rev p))).2,ab,rev_square,rev_cone]
  exact ⟨rfl,Iff.rfl⟩

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
  (C : CompletePacket L V ℝ) [Nonempty C.NC]
def chart (m : MassPhase C) (A : Frame) (x : Spatial) := space (A (shell C (m,x)))

theorem chart_lift (m : MassPhase C) (A : Frame) (h : Preserves A) (x : Spatial) :
    shell C (m,chart C m A x) = A (shell C (m,x)) := by
  let p := A (shell C (m,x))
  have sqp : energy p ^ 2 - ‖space p‖^2 = m.val^2 := (h _).1.trans (shell_square C (m,x))
  have nn : ‖space p‖ ≤ energy p := (h _).2.mpr (shell_positive C _)
  apply coords_eq
  · rw [shell_energy]
    change Real.sqrt (m.val^2 + ‖space p‖^2) = energy p
    rw [← sqp,sub_add_cancel,Real.sqrt_sq ((norm_nonneg _).trans nn)]
  · exact shell_space C _

theorem space_smooth : ContDiff ℝ 1 space := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff

theorem shell_smooth (pos : 0 < massGap C) (m : MassPhase C) :
    ContDiff ℝ 1 (fun x : Spatial => shell C (m,x)) := by
  apply (contDiff_piLp 2).mpr
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [shell,WithLp.ofLp_toLp,Fin.snoc_last]
    apply (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
    intro x
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (pos.trans_le (phase_lower C m)))
      (sq_nonneg _)).ne'
  | cast i =>
    simp only [shell,WithLp.ofLp_toLp,Fin.snoc_castSucc]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem chart_smooth (pos : 0 < massGap C) (m : MassPhase C) (A : Frame) :
    ContDiff ℝ 1 (chart C m A) :=
  space_smooth.comp (A.contDiff.comp (shell_smooth C pos m))

theorem chart_mul (m : MassPhase C) (A B : Frame) (hb : Preserves B) :
    chart C m (A*B) = chart C m A ∘ chart C m B := by
  funext x
  change space (A (B (shell C (m,x)))) = space (A (shell C (m,chart C m B x)))
  rw [chart_lift C m B hb]

theorem chart_id (m : MassPhase C) : chart C m 1 = id :=
  funext fun x => shell_space C (m,x)

theorem chart_bijective (m : MassPhase C) (A B : Frame) (ha : Preserves A) (hb : Preserves B)
    (ab : A * B = 1) (ba : B * A = 1) : Bijective (chart C m A) := by
  have left : LeftInverse (chart C m B) (chart C m A) := fun x =>
    congrFun ((chart_mul C m B A ha).symm.trans ((congrArg (chart C m) ba).trans (chart_id C m))) x
  have right : RightInverse (chart C m B) (chart C m A) := fun x =>
    congrFun ((chart_mul C m A B hb).symm.trans ((congrArg (chart C m) ab).trans (chart_id C m))) x
  exact ⟨left.injective,right.surjective⟩

def jac (A : Frame) (p : Momentum) : ℝ :=
  if p = 0 then 1 else
    |(fderiv ℝ (chart C (phaseIndex C (Real.sqrt (square p))) A) (space p)).det|

theorem jac_nn (A : Frame) (p : Momentum) : 0 ≤ jac C A p := by
  unfold jac
  split
  · exact zero_le_one
  exact abs_nonneg _

theorem jac_shell (pos : 0 < massGap C) (A : Frame) (x : MassPhase C × Spatial) :
    jac C A (shell C x) = |(fderiv ℝ (chart C x.1 A) x.2).det| := by
  rw [jac,if_neg (shell_ne C pos x),shell_square,
    Real.sqrt_sq (pos.le.trans (phase_lower C x.1)),phaseIndex_val,shell_space]

def onShell (A : Frame) (x : MassPhase C × Spatial) :=
  |(fderiv ℝ (chart C x.1 A) x.2).det|

def findChart (p : Momentum) : MassPhase C × Spatial :=
  (phaseIndex C (Real.sqrt (square p)),space p)

theorem onShell_meas (pos : 0 < massGap C) (A : Frame) : Measurable (onShell C A) := by
  have count : Finite (MassPhase C) := Set.finite_coe_iff.mpr (Set.finite_range _)
  apply measurable_from_prod_countable_right
  intro m
  have d : Continuous (fderiv ℝ (chart C m A)) :=
    (chart_smooth C pos m A).continuous_fderiv one_ne_zero
  exact (ContinuousLinearMap.continuous_det.comp d).abs.measurable

theorem findChart_meas : Measurable (findChart C) := by
  have sq : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  exact ((phaseIndex_measurable C).comp sq.sqrt.measurable).prodMk space_cont.measurable

theorem jac_meas (pos : 0 < massGap C) (A : Frame) : Measurable (jac C A) := by
  change Measurable (fun p : Momentum => if p = 0 then (1:ℝ) else (onShell C A ∘ findChart C) p)
  exact Measurable.ite (show MeasurableSet {p : Momentum | p = 0} from measurableSet_singleton _)
    measurable_const ((onShell_meas C pos A).comp (findChart_meas C))

theorem jac_mul_shell (pos : 0 < massGap C) (A B : Frame) (hb : Preserves B)
    (x : MassPhase C × Spatial) :
    jac C (A*B) (shell C x) = jac C A (B (shell C x)) * jac C B (shell C x) := by
  obtain ⟨m,y⟩ := x
  rw [← chart_lift C m B hb]
  rw [jac_shell C pos,jac_shell C pos,jac_shell C pos]
  change |(fderiv ℝ (chart C m (A*B)) y).det| =
    |(fderiv ℝ (chart C m A) (chart C m B y)).det| * |(fderiv ℝ (chart C m B) y).det|
  rw [chart_mul C m A B hb,fderiv_comp y
    ((chart_smooth C pos m A).differentiable one_ne_zero _)
    ((chart_smooth C pos m B).differentiable one_ne_zero _),← abs_mul]
  exact congrArg abs (LinearMap.det_comp (fderiv ℝ (chart C m A) (chart C m B y)).toLinearMap
    (fderiv ℝ (chart C m B) y).toLinearMap)

section Weights

variable (pos : 0 < massGap C)
include pos

theorem shell_change (A B : Frame) (ha : Preserves A) (hb : Preserves B)
    (ab : A * B = 1) (ba : B * A = 1) (m : MassPhase C) (f : Momentum → ℝ≥0∞) :
    (∫⁻ x : Spatial, ENNReal.ofReal (jac C A (shell C (m,x))) * f (A (shell C (m,x)))) =
      ∫⁻ x : Spatial, f (shell C (m,x)) := by
  have bij := chart_bijective C m A B ha hb ab ba
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (f := chart C m A)
    (f' := fderiv ℝ (chart C m A)) volume MeasurableSet.univ
    (fun x _ => ((chart_smooth C pos m A).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    bij.1.injOn (fun y => f (shell C (m,y)))
  rw [image_univ,bij.2.range_eq,Measure.restrict_univ] at h
  rw [h]
  exact lintegral_congr fun x => by rw [jac_shell C pos,chart_lift C m A ha]

theorem change (A B : Frame) (ha : Preserves A) (hb : Preserves B)
    (ab : A * B = 1) (ba : B * A = 1)
    (f : Momentum → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal (jac C A p) * f (A p) ∂law C) = ∫⁻ p, f p ∂law C := by
  have mg : Measurable (fun p => ENNReal.ofReal (jac C A p) * f (A p)) :=
    (jac_meas C pos A).ennreal_ofReal.mul (hf.comp A.continuous.measurable)
  have sh := (shell_cont C).measurable
  rw [law,lintegral_add_measure,lintegral_add_measure,lintegral_dirac,lintegral_dirac,
    show jac C A 0 = 1 from if_pos rfl,map_zero,ENNReal.ofReal_one,one_mul,
    lintegral_map mg sh,lintegral_map hf sh,lintegral_prod (fun a => ENNReal.ofReal (jac C A (shell C a)) * f (A (shell C a))) (mg.comp sh).aemeasurable,
    lintegral_prod (fun a => f (shell C a)) (hf.comp sh).aemeasurable]
  exact congrArg (f 0 + ·) (lintegral_congr fun m => shell_change C pos A B ha hb ab ba m f)

theorem jac_mul (A B : Frame) (hb : Preserves B) :
    ∀ᵐ p ∂law C, jac C (A*B) p = jac C A (B p) * jac C B p := by
  have measurable : MeasurableSet {p | jac C (A*B) p = jac C A (B p) * jac C B p} :=
    measurableSet_eq_fun (jac_meas C pos _)
      (((jac_meas C pos A).comp B.continuous.measurable).mul (jac_meas C pos B))
  apply ae_add_measure_iff.mpr
  refine ⟨(ae_dirac_iff measurable).mpr ?_,
    (ae_map_iff (shell_cont C).measurable.aemeasurable measurable).mpr
      (Eventually.of_forall (jac_mul_shell C pos A B hb))⟩
  simp only [map_zero,jac,if_true,mul_one]

theorem jac_one :
    ∀ᵐ p ∂law C, jac C 1 p = 1 := by
  have measurable : MeasurableSet {p | jac C 1 p = 1} :=
    measurableSet_eq_fun (jac_meas C pos _) measurable_const
  apply ae_add_measure_iff.mpr
  refine ⟨(ae_dirac_iff measurable).mpr (if_pos rfl),
    (ae_map_iff (shell_cont C).measurable.aemeasurable measurable).mpr ?_⟩
  refine Eventually.of_forall fun x => ?_
  rw [jac_shell C pos,chart_id,fderiv_id]
  change |LinearMap.det (LinearMap.id : Spatial →ₗ[ℝ] Spatial)| = 1
  rw [LinearMap.det_id,abs_one]

theorem nonsingular (A B : Frame) (ha : Preserves A) (hb : Preserves B)
    (ab : A * B = 1) (ba : B * A = 1) :
    Measure.QuasiMeasurePreserving A (law C) (law C) := by
  refine ⟨A.continuous.measurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hz
  let f := s.indicator (fun _ => (1 : ℝ≥0∞))
  have fm : Measurable f := measurable_const.indicator hs
  have e := change C pos A B ha hb ab ba f fm
  have small : (∫⁻ p, f p ∂law C) = 0 := by
    unfold f
    rw [lintegral_indicator hs,lintegral_const,Measure.restrict_apply_univ,hz,mul_zero]
  have zero := (lintegral_eq_zero_iff
    ((jac_meas C pos A).ennreal_ofReal.mul (fm.comp A.continuous.measurable))).mp (e.trans small)
  rw [Measure.map_apply A.continuous.measurable hs]
  have off : ∀ᵐ p ∂law C, p ∉ A ⁻¹' s := by
    filter_upwards [zero,jac_mul C pos B A ha,jac_one C pos] with p z h one hp
    change ENNReal.ofReal (jac C A p) * f (A p) = 0 at z
    rw [show f (A p) = 1 from indicator_of_mem (show A p ∈ s from hp) _,mul_one,ENNReal.ofReal_eq_zero] at z
    rw [ba,one,le_antisymm z (jac_nn C A p),mul_zero] at h
    exact one_ne_zero h
  rw [ae_iff] at off
  simpa only [not_not,Set.ofPred_mem_eq] using off

end Weights

structure Change where
  mat : Frame
  revMat : Frame
  preserves : Preserves mat
  revPreserves : Preserves revMat
  right : mat * revMat = 1
  left : revMat * mat = 1

theorem Change.quasi (g : Change) (hp : 0 < massGap C) :
    Measure.QuasiMeasurePreserving g.mat (law C) (law C) :=
  nonsingular C hp _ _ g.preserves g.revPreserves g.right g.left

def pullValue (g : Change) (x : Lp ℂ 2 (law C)) (p : Momentum) :=
  (Real.sqrt (jac C g.mat p) : ℂ) * x (g.mat p)

theorem pull_eq (hp : 0 < massGap C) (g : Change) (x : Lp ℂ 2 (law C)) :
    (∫⁻ p, ENNReal.ofReal (‖pullValue C g x p‖^2) ∂law C) =
       ∫⁻ p, ENNReal.ofReal (‖x p‖^2) ∂law C := by
  have h : Measurable (fun p => ENNReal.ofReal (‖x p‖^2)) :=
    ((Lp.stronglyMeasurable x).measurable.norm.pow_const 2).ennreal_ofReal
  refine (lintegral_congr ?_).trans (change C hp _ _ g.preserves g.revPreserves g.right g.left _ h)
  intro p
  rw [pullValue,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (jac_nn _ _ _),ENNReal.ofReal_mul (jac_nn _ _ _)]

theorem pull_mem (hp : 0 < massGap C) (g : Change) (x : Lp ℂ 2 (law C)) :
    MemLp (pullValue C g x) 2 (law C) := by
  have meas : Measurable (pullValue C g x) :=
    ((Complex.continuous_ofReal.measurable.comp (jac_meas C hp g.mat).sqrt).mul
      ((Lp.stronglyMeasurable x).measurable.comp g.mat.continuous.measurable))
  apply (memLp_two_iff_integrable_sq_norm meas.aestronglyMeasurable).mpr
  refine ⟨meas.aestronglyMeasurable.norm.pow 2,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),pull_eq C hp]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp
    (square_integrable (law C) x).hasFiniteIntegral

def pull (hp : 0 < massGap C) (g : Change) (x : Lp ℂ 2 (law C)) :=
  (pull_mem C hp g x).toLp _

theorem pull_ae (hp : 0 < massGap C) (g : Change) (x : Lp ℂ 2 (law C)) :
    ∀ᵐ p ∂law C, pull C hp g x p = (Real.sqrt (jac C g.mat p) : ℂ) * x (g.mat p) :=
  (pull_mem C hp g x).coeFn_toLp

theorem pull_norm (hp : 0 < massGap C) (g : Change) (x : Lp ℂ 2 (law C)) :
    ‖pull C hp g x‖ = ‖x‖ := by
  have eq (z : Lp ℂ 2 (law C)) :
      ‖z‖^2 = (∫⁻ p, ENNReal.ofReal (‖z p‖^2) ∂law C).toReal := by
    rw [norm_square,integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) (square_integrable (law C) z).aestronglyMeasurable]
  have h : ‖pull C hp g x‖^2 = ‖x‖^2 := by
    rw [eq,eq,← pull_eq C hp g x]
    apply congrArg ENNReal.toReal
    apply lintegral_congr_ae
    filter_upwards [pull_ae C hp g x] with p e
    rw [e,pullValue]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
    ((congrArg Real.sqrt h).trans (Real.sqrt_sq (norm_nonneg _)))

def rotate (hp : 0 < massGap C) (g : Change) :
    Lp ℂ 2 (law C) →L[ℂ] Lp ℂ 2 (law C) := by
  let U : Lp ℂ 2 (law C) →ₗ[ℂ] Lp ℂ 2 (law C) :=
    { toFun := pull C hp g
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [pull_ae C hp g (x+y),pull_ae C hp g x,pull_ae C hp g y,
          (Change.quasi C g hp).ae (Lp.coeFn_add x y),
          Lp.coeFn_add (pull C hp g x) (pull C hp g y)] with p a b c d e
        rw [a,d,e,Pi.add_apply,Pi.add_apply,b,c,mul_add]
      map_smul' := by
        intro z x
        change pull C hp g (z • x) = z • pull C hp g x
        apply Lp.ext
        filter_upwards [pull_ae C hp g (z • x),pull_ae C hp g x,
          (Change.quasi C g hp).ae (Lp.coeFn_smul z x),
          Lp.coeFn_smul z (pull C hp g x)] with p a b c d
        rw [a,c,d,Pi.smul_apply,Pi.smul_apply,b,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  exact U.mkContinuous 1 fun x => (pull_norm C hp g x).trans_le (one_mul _).symm.le

theorem pull_one (hp : 0 < massGap C) (g : Change) (h : g.mat = 1) (x : Lp ℂ 2 (law C)) :
    pull C hp g x = x := by
  apply Lp.ext
  filter_upwards [pull_ae C hp g x,jac_one C hp] with p e j
  rw [e,h,j,Real.sqrt_one,Complex.ofReal_one,one_mul]
  rfl

theorem pull_mul (hp : 0 < massGap C) (g h k : Change) (eq : k.mat = h.mat * g.mat)
    (x : Lp ℂ 2 (law C)) : pull C hp g (pull C hp h x) = pull C hp k x := by
  apply Lp.ext
  filter_upwards [pull_ae C hp g (pull C hp h x),(Change.quasi C g hp).ae (pull_ae C hp h x),
    pull_ae C hp k x,jac_mul C hp h.mat g.mat g.preserves] with p a b c d
  rw [a,b,c,eq,d,Real.sqrt_mul (jac_nn _ _ _),Complex.ofReal_mul,
    mul_assoc,mul_left_comm]
  rfl

theorem pull_vacuum (hp : 0 < massGap C) (g : Change) :
    pull C hp g (vacuum C hp) = vacuum C hp := by
  apply Lp.ext
  filter_upwards [pull_ae C hp g (vacuum C hp),(Change.quasi C g hp).ae (vacuum_ae C hp),
    vacuum_ae C hp] with p a b c
  rw [a,b,c]
  by_cases hz : p = 0
  · rw [hz,map_zero,show jac C g.mat 0 = 1 from if_pos rfl,Real.sqrt_one,Complex.ofReal_one,one_mul]
  have non : g.mat p ≠ 0 := by
    intro z
    have e := DFunLike.congr_fun g.left p
    change g.revMat (g.mat p) = p at e
    exact hz (e.symm.trans ((congrArg g.revMat z).trans (map_zero _)))
  rw [indicator_of_notMem (show g.mat p ∉ ({0}:Set Momentum) from non),
    indicator_of_notMem (show p ∉ ({0}:Set Momentum) from hz),mul_zero]


instance law_compact : IsFiniteMeasureOnCompacts (law C) := by
  constructor
  intro K hk
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp (hk.image space_cont).isBounded
  have incl : shell C ⁻¹' K ⊆ (univ : Set (MassPhase C)) ×ˢ Metric.ball (0:Spatial) r := by
    intro x hx
    refine ⟨mem_univ _,?_⟩
    rw [← shell_space C x]
    exact hr ⟨shell C x,hx,rfl⟩
  rw [law,Measure.add_apply,Measure.map_apply (shell_cont C).measurable hk.measurableSet]
  apply ENNReal.add_lt_top.mpr
  refine ⟨measure_lt_top _ _,lt_of_le_of_lt (measure_mono incl) ?_⟩
  rw [Measure.prod_prod,measure_univ,one_mul]
  exact measure_ball_lt_top

def dropTime : Momentum →L[ℝ] Spatial where
  toFun := space
  map_add' := fun _ _ => by ext; rfl
  map_smul' := fun _ _ => by ext; rfl
  cont := space_cont

theorem frame_cont (hp : 0 < massGap C) (p : Momentum) :
    Continuous (fun A => jac C A p) := by
  by_cases eq : p = 0
  · subst p
    simp only [jac,if_true]
    exact continuous_const
  let m := phaseIndex C (Real.sqrt (square p))
  let f := fun x : Spatial => shell C (m,x)
  let D := fderiv ℝ f (space p)
  have formula (A : Frame) : jac C A p =
      |(dropTime.comp (A.comp D)).det| := by
    have hf : HasFDerivAt f D (space p) :=
      ((shell_smooth C hp m).differentiable one_ne_zero _).hasFDerivAt
    have chain := dropTime.hasFDerivAt.comp (space p) (A.hasFDerivAt.comp (space p) hf)
    rw [jac,if_neg eq]
    exact congrArg (fun T : Spatial →L[ℝ] Spatial => |T.det|) chain.fderiv
  have h : Continuous (fun A : Frame => dropTime.comp (A.comp D)) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact (ContinuousLinearMap.continuous_det.comp h).abs.congr (fun A => (formula A).symm)

theorem strong_of_values {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    (μ : Measure Momentum) (u : Y → Lp ℂ 2 μ) (v : Y → Momentum → ℂ)
    (read : ∀ y, ⇑(u y) =ᵐ[μ] v y)
    (continuous : ∀ p, Continuous fun y => v y p)
    (iso : ∀ y z, ‖u y‖ = ‖u z‖) : Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let a (y : Y) (p : Momentum) := ‖v y p + v z p‖ ^2
  have ae (y : Y) : (fun p => ‖(u y + u z) p‖^2) =ᵐ[μ] a y := by
    filter_upwards [Lp.coeFn_add (u y) (u z),read y,read z] with p h f g
    rw [h,Pi.add_apply,f,g]
  have fin (y) : Integrable (a y) μ :=
    (square_integrable μ (u y + u z)).congr (ae y)
  have total (y) : ∫ p, a y p ∂μ = ‖u y + u z‖^2 := by
    rw [norm_square]
    exact integral_congr_ae (ae y).symm
  let b (y : Y) (p : Momentum) := min (a y p) (a z p)
  have lim : Tendsto (fun y => ∫ p, b y p ∂μ) (𝓝 z) (𝓝 (∫ p, a z p ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (a z) _ _ (fin z)
    · refine Eventually.of_forall fun p => ?_
      have c : Continuous (fun y => b y p) :=
        (((continuous p).add continuous_const).norm.pow 2).min continuous_const
      simpa only [show b z p = a z p from min_self _] using c.tendsto z
    · exact Eventually.of_forall fun y =>
        ((fin y).inf (fin z)).aestronglyMeasurable
    · refine Eventually.of_forall fun y => Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ b y p from le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _
  have balance (y) : ‖u y + u z‖^2 + ‖u y - u z‖^2 = ‖u z + u z‖^2 := by
    rw [parallelogram_law_with_norm ℂ,iso y z]
    have same := parallelogram_law_with_norm ℂ (u z) (u z)
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at same
    exact same.symm
  have hi (y) : ‖u y - u z‖^2 ≤ (∫ p, a z p ∂μ) - (∫ p, b y p ∂μ) := by
    have le : (∫ p, b y p ∂μ) ≤ ∫ p, a y p ∂μ :=
      integral_mono ((fin y).inf (fin z)) (fin y) (fun _ => min_le_left _ _)
    rw [total] at le
    rw [total,le_sub_iff_add_le,add_comm]
    exact (add_le_add_left le _).trans_eq (balance y)
  have l := lim.const_sub (∫ p, a z p ∂μ)
  rw [sub_self] at l
  have zero := (squeeze_zero (fun y => sq_nonneg _) hi l).sqrt
  rw [Real.sqrt_zero] at zero
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact zero.congr fun y => Real.sqrt_sq (norm_nonneg _)

set_option maxHeartbeats 500000 in
theorem strong_change (hp : 0 < massGap C) {Y : Type} [TopologicalSpace Y]
    [FirstCountableTopology Y] (G : Y → Change) (cont : Continuous (fun y => (G y).mat))
    (x : Lp ℂ 2 (law C)) : Continuous fun y => pull C hp (G y) x := by
  have joint : Continuous (fun w : Lp ℂ 2 (law C) × Y => pull C hp (G w.2) w.1) := by
    apply continuous_prod_of_dense_continuous_lipschitzWith _ 1
      (Lp.boundedContinuousFunction_dense ℂ (law C) (p := 2) (by simp))
    · intro z hz
      obtain ⟨f,hf⟩ := hz
      have eq : ⇑z =ᵐ[law C] f := by
        change (AEEqFun.mk f f.continuous.aestronglyMeasurable) = z.val at hf
        change ⇑z.val =ᵐ[law C] f
        rw [← hf]
        exact AEEqFun.coeFn_mk _ _
      let v := fun (y : Y) (p : Momentum) =>
        (Real.sqrt (jac C (G y).mat p) : ℂ) * f ((G y).mat p)
      refine strong_of_values (law C) _ v ?_ ?_ ?_
      · intro y
        filter_upwards [pull_ae C hp (G y) z,(Change.quasi C (G y) hp).ae eq] with p a b
        exact a.trans (congrArg (_ * ·) b)
      · intro p
        exact (Complex.continuous_ofReal.comp ((frame_cont C hp p).comp cont).sqrt).mul
          (f.continuous.comp (cont.clm_apply continuous_const))
      · intro y t
        exact (pull_norm C hp (G y) z).trans (pull_norm C hp (G t) z).symm
    · intro y
      let U : Lp ℂ 2 (law C) →ₗᵢ[ℂ] Lp ℂ 2 (law C) :=
        ⟨(rotate C hp (G y)).toLinearMap,pull_norm C hp (G y)⟩
      exact U.isometry.lipschitz
  have choice : Continuous (fun y : Y => (x,y)) := continuous_const.prodMk continuous_id
  exact Continuous.comp (f := fun y : Y => (x,y)) (g := fun w : Lp ℂ 2 (law C) × Y => pull C hp (G w.2) w.1) joint choice

end
end Foundations.Substitutions.YangMills.Spectral

namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Model Model.PisotMassGap Filter Function
open scoped Topology InnerProductSpace ENNReal Classical
noncomputable section

abbrev Lorentz := {A : Frameˣ // LinearMap.det A.val.toLinearMap = 1 ∧
  (∀ x, square (A.val x) = square x) ∧ (∀ x, A.val x ∈ cone ↔ x ∈ cone)}

theorem preserved (A : Lorentz) : Preserves A.val.val :=
  fun p => ⟨A.property.2.1 p,A.property.2.2 p⟩

theorem inv_preserved (A : Lorentz) : Preserves (A.val⁻¹).val := by
  intro p
  have h := preserved A ((A.val⁻¹).val p)
  have e : A.val.val ((A.val⁻¹).val p) = p := DFunLike.congr_fun (Units.mul_inv A.val) p
  rw [e] at h
  exact ⟨h.1.symm,h.2.symm⟩

theorem adj_prod (A B : Frame) : (A*B).adjoint = B.adjoint * A.adjoint :=
  ContinuousLinearMap.adjoint_comp _ _

def dualChange (A : Lorentz) : Change where
  mat := A.val.val.adjoint
  revMat := (A.val⁻¹).val.adjoint
  preserves := dual_preserves (B := (A.val⁻¹).val) (preserved A)
    (fun p => DFunLike.congr_fun (Units.mul_inv A.val) p)
  revPreserves := dual_preserves (B := A.val.val) (inv_preserved A)
    (fun p => DFunLike.congr_fun (Units.inv_mul A.val) p)
  right := by
    rw [← adj_prod,show (A.val⁻¹).val * A.val.val = 1 from Units.inv_mul A.val,
      ContinuousLinearMap.adjoint_one]
  left := by
    rw [← adj_prod,show A.val.val * (A.val⁻¹).val = 1 from Units.mul_inv A.val,
      ContinuousLinearMap.adjoint_one]

def identityFrame : Lorentz :=
  ⟨1,LinearMap.det_id,fun _ => rfl,fun _ => Iff.rfl⟩

def product (A B : Lorentz) : Lorentz :=
  ⟨A.val * B.val,by
    change LinearMap.det (A.val.val.toLinearMap.comp B.val.val.toLinearMap) = 1
    rw [LinearMap.det_comp,A.property.1,B.property.1,one_mul],
    fun p => (A.property.2.1 _).trans (B.property.2.1 p),
    fun p => (A.property.2.2 _).trans (B.property.2.2 p)⟩

structure Motion where
  frame : Lorentz
  shift : Momentum

instance : One Motion := ⟨⟨identityFrame,0⟩⟩
instance : Mul Motion :=
  ⟨fun a b => ⟨product a.frame b.frame,a.frame.val.val b.shift + a.shift⟩⟩
instance : TopologicalSpace Motion :=
  TopologicalSpace.induced (fun a : Motion => (a.frame,a.shift)) inferInstance

def coordinates : Motion ≃ₜ Lorentz × Momentum where
  toFun a := (a.frame,a.shift)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : FirstCountableTopology Motion := by
  let : FirstCountableTopology Frameˣ := Units.isInducing_embedProduct.firstCountableTopology
  let : FirstCountableTopology Lorentz := Topology.IsInducing.subtypeVal.firstCountableTopology
  let : FirstCountableTopology (Lorentz × Momentum) := inferInstance
  exact coordinates.isInducing.firstCountableTopology

def slide (x : Momentum) : Motion := ⟨identityFrame,x⟩

theorem slide_add (x y : Momentum) : slide (x+y) = slide x * slide y := by
  rw [show slide x * slide y = slide (y+x) from rfl,add_comm]

def testMove (a : Motion) (f : SchwartzMap Momentum ℂ) : SchwartzMap Momentum ℂ :=
  SchwartzMap.compSubConstCLM ℂ a.shift
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.ofUnit a.frame.val⁻¹) f)

theorem test_formula (a : Motion) (f : SchwartzMap Momentum ℂ) (x : Momentum) :
    testMove a f x = f ((a.frame.val⁻¹).val (x-a.shift)) := by
  rw [testMove,SchwartzMap.compSubConstCLM_apply,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rfl

theorem mat_cont : Continuous (fun a : Motion => (dualChange a.frame).mat) := by
  have e : Continuous (fun a : Motion => a.frame.val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp coordinates.continuous.fst)
  exact ContinuousLinearMap.adjoint.continuous.comp e

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC] (hp : 0 < massGap C)

def action (a : Motion) :=
  (translation (law C) a.shift).comp (rotate C hp (dualChange a.frame))

theorem acted (a : Motion) (x : Lp ℂ 2 (law C)) :
    action C hp a x = move (law C) a.shift (pull C hp (dualChange a.frame) x) := rfl

theorem action_unit (a : Motion) (x : Lp ℂ 2 (law C)) :
    ‖action C hp a x‖ = ‖x‖ := by
  rw [acted,move_norm,pull_norm]

theorem slide_action (t : Momentum) : action C hp (slide t) = translation (law C) t := by
  ext1 x
  rw [acted,pull_one C hp _ (show (dualChange (slide t).frame).mat = 1 from
    ContinuousLinearMap.adjoint_one)]
  rfl

theorem action_one : action C hp 1 = ContinuousLinearMap.id ℂ _ :=
  (slide_action C hp 0).trans (translation_zero _)

theorem action_vacuum (a : Motion) : action C hp a (vacuum C hp) = vacuum C hp := by
  rw [acted,pull_vacuum]
  exact vacuum_fixed C hp _

theorem pull_slide (a : Lorentz) (s : Momentum) (x : Lp ℂ 2 (law C)) :
    pull C hp (dualChange a) (move (law C) s x) =
      move (law C) (a.val.val s) (pull C hp (dualChange a) x) := by
  apply Lp.ext
  filter_upwards [pull_ae C hp (dualChange a) (move (law C) s x),
    (Change.quasi C (dualChange a) hp).ae (move_ae (law C) s x),
    move_ae (law C) (a.val.val s) (pull C hp (dualChange a) x),
    pull_ae C hp (dualChange a) x] with p b c d e
  have phase : wave s ((dualChange a).mat p) = wave (a.val.val s) p := by
    change wave s (a.val.val.adjoint p) = _
    rw [wave,wave,ContinuousLinearMap.adjoint_inner_left]
  rw [b,c,d,e,phase,mul_left_comm]

theorem action_mul (a b : Motion) :
    action C hp (a*b) = (action C hp a).comp (action C hp b) := by
  ext1 x
  have mat : (dualChange (a*b).frame).mat =
      (dualChange b.frame).mat * (dualChange a.frame).mat :=
    adj_prod a.frame.val.val b.frame.val.val
  rw [ContinuousLinearMap.comp_apply,acted,acted,acted,pull_slide,
    pull_mul C hp _ _ _ mat]
  have e := DFunLike.congr_fun (translation_add (law C) a.shift (a.frame.val.val b.shift))
    (pull C hp (dualChange (a*b).frame) x)
  rw [add_comm a.shift] at e
  exact e.symm

set_option maxHeartbeats 500000 in
theorem action_cont (x : Lp ℂ 2 (law C)) : Continuous fun a => action C hp a x := by
  have together : Continuous (fun p : Lp ℂ 2 (law C) × Momentum =>
      translation (law C) p.2 p.1) := by
    apply continuous_prod_of_dense_continuous_lipschitzWith _ 1 dense_univ
    · exact fun f _ => strong _ f
    · intro t
      let U : Lp ℂ 2 (law C) →ₗᵢ[ℂ] Lp ℂ 2 (law C) :=
        ⟨(translation (law C) t).toLinearMap,move_norm _ t⟩
      exact U.isometry.lipschitz
  have h := strong_change C hp (fun a : Motion => dualChange a.frame) mat_cont x
  have pair : Continuous (fun a : Motion => (pull C hp (dualChange a.frame) x,a.shift)) :=
    h.prodMk coordinates.continuous.snd
  have comp : Continuous (fun a : Motion =>
      translation (law C) a.shift (pull C hp (dualChange a.frame) x)) :=
    Continuous.comp (f := fun a : Motion => (pull C hp (dualChange a.frame) x,a.shift))
      (g := fun p : Lp ℂ 2 (law C) × Momentum => translation (law C) p.2 p.1) together pair
  apply comp.congr
  intro a
  exact (acted C hp a x).symm

/-- Joint spectral projections transform by the dual Lorentz action. -/
theorem covariant_projection (a : Motion) {s : Set Momentum} (hs : MeasurableSet s)
    (x : Lp ℂ 2 (law C)) :
    action C hp a (projection (law C) s x) =
      projection (law C) ((dualChange a.frame).mat ⁻¹' s) (action C hp a x) := by
  let g := dualChange a.frame
  have h : MeasurableSet (g.mat ⁻¹' s) := g.mat.continuous.measurable hs
  rw [acted,acted]
  apply Lp.ext
  filter_upwards [move_ae (law C) a.shift (pull C hp g (projection (law C) s x)),
    read (law C) h (move (law C) a.shift (pull C hp g x)),
    pull_ae C hp g (projection (law C) s x),move_ae (law C) a.shift (pull C hp g x),
    pull_ae C hp g x,(Change.quasi C g hp).ae (read (law C) hs x)] with p u v w r t z
  refine u.trans (Eq.trans ?_ v.symm)
  rw [w,z]
  by_cases hit : g.mat p ∈ s
  · rw [indicator_of_mem hit,indicator_of_mem (show p ∈ g.mat ⁻¹' s from hit),r,t]
  · rw [indicator_of_notMem hit,indicator_of_notMem (show p ∉ g.mat ⁻¹' s from hit),
      mul_zero,mul_zero]

end
end Foundations.Substitutions.YangMills.Spectral

#print axioms Foundations.Substitutions.YangMills.Spectral.dual_preserves
#print axioms Foundations.Substitutions.YangMills.Spectral.change
#print axioms Foundations.Substitutions.YangMills.Spectral.pull_norm
#print axioms Foundations.Substitutions.YangMills.Spectral.strong_change
#print axioms Foundations.Substitutions.YangMills.Spectral.action_mul
#print axioms Foundations.Substitutions.YangMills.Spectral.action_cont
#print axioms Foundations.Substitutions.YangMills.Spectral.action_vacuum
#print axioms Foundations.Substitutions.YangMills.Spectral.covariant_projection

namespace Foundations.Substitutions.YangMills.Spectral
open Model Model.PisotMassGap
noncomputable section

def inverseFrame (A : Lorentz) : Lorentz :=
  ⟨A.val⁻¹,by
    have h : A.val.val.toLinearMap.comp (A.val⁻¹).val.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => DFunLike.congr_fun (Units.mul_inv A.val) x
    have e := congrArg LinearMap.det h
    rw [LinearMap.det_comp,A.property.1,one_mul,LinearMap.det_id] at e
    exact e,fun p => (inv_preserved A p).1,fun p => (inv_preserved A p).2⟩

instance : Inv Motion := ⟨fun a => ⟨inverseFrame a.frame,-(a.frame.val⁻¹).val a.shift⟩⟩

theorem motion_ext {a b : Motion} (f : a.frame.val = b.frame.val) (s : a.shift = b.shift) :
    a = b := coordinates.injective (Prod.ext (Subtype.ext f) s)

instance : Group Motion where
  one_mul a := motion_ext (one_mul a.frame.val) (add_zero a.shift)
  mul_one a := motion_ext (mul_one a.frame.val) (by
    change a.frame.val.val 0 + a.shift = a.shift
    rw [map_zero,zero_add])
  mul_assoc a b c := motion_ext (mul_assoc a.frame.val b.frame.val c.frame.val) (by
    change a.frame.val.val (b.frame.val.val c.shift) + (a.frame.val.val b.shift + a.shift) =
      a.frame.val.val (b.frame.val.val c.shift + b.shift) + a.shift
    rw [map_add,add_assoc])
  inv_mul_cancel a := motion_ext (inv_mul_cancel a.frame.val)
    (add_neg_cancel ((a.frame.val⁻¹).val a.shift))

theorem test_one (f : SchwartzMap Momentum ℂ) : testMove 1 f = f := by
  ext x
  rw [test_formula]
  change f (((1 : Frameˣ)⁻¹).val (x - 0)) = f x
  rw [inv_one,sub_zero]
  rfl

theorem test_mul (a b : Motion) (f : SchwartzMap Momentum ℂ) :
    testMove (a*b) f = testMove a (testMove b f) := by
  ext x
  rw [test_formula,test_formula,test_formula]
  change f (((a.frame.val*b.frame.val)⁻¹).val
    (x - (a.frame.val.val b.shift + a.shift))) = _
  rw [mul_inv_rev,add_comm (a.frame.val.val b.shift),← sub_sub]
  change f ((b.frame.val⁻¹).val ((a.frame.val⁻¹).val
    (x - a.shift - a.frame.val.val b.shift))) = _
  rw [map_sub (a.frame.val⁻¹).val,
    show (a.frame.val⁻¹).val (a.frame.val.val b.shift) = b.shift from
      DFunLike.congr_fun (Units.inv_mul a.frame.val) b.shift]

def tests (a : Motion) : SchwartzMap Momentum ℂ →L[ℂ] SchwartzMap Momentum ℂ :=
  (SchwartzMap.compSubConstCLM ℂ a.shift).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.ofUnit a.frame.val⁻¹))

end
end Foundations.Substitutions.YangMills.Spectral
