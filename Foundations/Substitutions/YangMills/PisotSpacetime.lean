import Foundations.Substitutions.YangMills.PisotPhase
/-! Spectral realization of the native Pisot measure in four dimensions.

Use the packet's normalized mass law and Lebesgue measure on three
spatial momentum coordinates. Push this product to the positive mass
shells, with a single vacuum atom at zero. The lower cutoff is attained
by the shell of the least native mass. -/
namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Filter Set Function
open scoped Topology InnerProductSpace ENNReal Classical
noncomputable section
variable {X : Type} [MeasurableSpace X]
def restrictOp (μ : Measure X) (s : Set X) (hs : MeasurableSet s) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let restrict (f : Lp ℂ 2 μ) :=
    ((Lp.memLp f).indicator hs).toLp (s.indicator f)
  have read (f : Lp ℂ 2 μ) : ⇑(restrict f) =ᵐ[μ] s.indicator f :=
    MemLp.coeFn_toLp _
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := restrict
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [read (f+g),read f,read g,Lp.coeFn_add f g,
          Lp.coeFn_add (restrict f) (restrict g)] with m a b c e h
        rw [a,h,Pi.add_apply,b,c]
        by_cases hm : m ∈ s
        · rw [indicator_of_mem hm,indicator_of_mem hm,indicator_of_mem hm,e,Pi.add_apply]
        · rw [indicator_of_notMem hm,indicator_of_notMem hm,indicator_of_notMem hm,add_zero]
      map_smul' := by
        intro z f
        apply Lp.ext
        filter_upwards [read (z • f),read f,Lp.coeFn_smul z f,
          Lp.coeFn_smul z (restrict f)] with m a b c h
        change restrict (z • f) m = (z • restrict f : Lp ℂ 2 μ) m
        rw [a,h,Pi.smul_apply,b]
        by_cases hm : m ∈ s
        · rw [indicator_of_mem hm,indicator_of_mem hm,c,Pi.smul_apply]
        · rw [indicator_of_notMem hm,indicator_of_notMem hm,smul_zero] }
  refine L.mkContinuous 1 (fun f => ?_)
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [read f] with m h
  change ‖restrict f m‖ ≤ _
  rw [h]
  exact norm_indicator_le_norm_self _ _

theorem restrictOp_ae (μ : Measure X) (s : Set X) (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    ⇑(restrictOp μ s hs f) =ᵐ[μ] s.indicator f := by
  change ⇑(((Lp.memLp f).indicator hs).toLp _) =ᵐ[μ] _
  exact MemLp.coeFn_toLp _


variable (μ : Measure X)

def projection (s : Set X) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  if h : MeasurableSet s then restrictOp μ s h else 0

theorem read {s : Set X} (hs : MeasurableSet s) (x : Lp ℂ 2 μ) :
    ⇑(projection μ s x) =ᵐ[μ] s.indicator x := by
  rw [projection,dif_pos hs]
  exact restrictOp_ae μ s hs x

theorem empty : projection μ ∅ = 0 := by
  ext1 x
  apply Lp.ext
  filter_upwards [read μ MeasurableSet.empty x,Lp.coeFn_zero ℂ 2 μ] with a h z
  rw [h,indicator_empty]
  exact z.symm

theorem full : projection μ univ = ContinuousLinearMap.id ℂ _ := by
  ext1 x
  apply Lp.ext
  simpa only [indicator_univ,ContinuousLinearMap.id_apply] using read μ MeasurableSet.univ x

theorem inter {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (projection μ s).comp (projection μ t) = projection μ (s ∩ t) := by
  ext1 x
  apply Lp.ext
  filter_upwards [read μ hs (projection μ t x),read μ ht x,read μ (hs.inter ht) x] with a h k e
  rw [ContinuousLinearMap.comp_apply,h,e]
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha,k]
    simp only [indicator,mem_inter_iff,ha,true_and]
  · simp only [indicator,mem_inter_iff,ha,false_and,if_false]

theorem adjoint {s : Set X} (hs : MeasurableSet s) :
    (projection μ s).adjoint = projection μ s := by
  ext1 x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [read μ hs x,read μ hs y] with a h k
  rw [h,k]
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha,indicator_of_mem ha]
  · rw [indicator_of_notMem ha,indicator_of_notMem ha,inner_zero_left,inner_zero_right]

def diagonal (x : Lp ℂ 2 μ) : Measure X :=
  μ.withDensity (fun a => ENNReal.ofReal (‖x a‖^2))

theorem square_integrable (x : Lp ℂ 2 μ) : Integrable (fun a => ‖x a‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)

theorem finite (x : Lp ℂ 2 μ) : IsFiniteMeasure (diagonal μ x) :=
  isFiniteMeasure_withDensity_ofReal (square_integrable μ x).hasFiniteIntegral

theorem diagonal_identity {s : Set X} (hs : MeasurableSet s) (x : Lp ℂ 2 μ) :
    ((diagonal μ x).real s : ℂ) = ⟪x,projection μ s x⟫_ℂ := by
  rw [Measure.real,diagonal,withDensity_apply _ hs,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (square_integrable μ x).integrableOn.aestronglyMeasurable,
    ← integral_indicator hs,← integral_complex_ofReal,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [read μ hs x] with a h
  rw [h]
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha,indicator_of_mem ha,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  · rw [indicator_of_notMem ha,indicator_of_notMem ha,Complex.ofReal_zero,inner_zero_right]

theorem norm_square (x : Lp ℂ 2 μ) : ‖x‖^2 = ∫ a, ‖x a‖^2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  have eq := L2.inner_def (𝕜 := ℂ) x x
  rw [inner_self_eq_norm_sq_to_K] at eq
  refine eq.trans ?_
  apply integral_congr_ae
  filter_upwards with a
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem additive (s : ℕ → Set X) (hs : ∀ j, MeasurableSet (s j))
    (disj : Pairwise (Disjoint on s)) (x : Lp ℂ 2 μ) :
    HasSum (fun j => projection μ (s j) x) (projection μ (⋃ j, s j) x) := by
  let u := ⋃ j, s j
  let tail (b : Finset ℕ) := u \ ⋃ j ∈ b, s j
  have hm : MeasurableSet u := MeasurableSet.iUnion hs
  have mt (b) : MeasurableSet (tail b) :=
    hm.diff (MeasurableSet.biUnion (Finset.countable_toSet b) (fun j _ => hs j))
  have diff (b : Finset ℕ) :
      (∑ j ∈ b, projection μ (s j) x) - projection μ u x =
        -(projection μ (tail b) x) := by
    apply Lp.ext
    have all : ∀ᵐ a ∂μ, ∀ j, projection μ (s j) x a = (s j).indicator x a :=
      ae_all_iff.mpr fun j => read μ (hs j) x
    filter_upwards [all,Lp.coeFn_sub (∑ j ∈ b, projection μ (s j) x) (projection μ u x),
      Lp.coeFn_finsetSum b (fun j => projection μ (s j) x),read μ hm x,
      Lp.coeFn_neg (projection μ (tail b) x),read μ (mt b) x] with a ha sub sum h neg ht
    rw [sub,Pi.sub_apply,sum,Finset.sum_apply,h,neg,Pi.neg_apply,ht]
    by_cases hit : a ∈ ⋃ j ∈ b, s j
    · obtain ⟨j,hj,aj⟩ := Set.mem_iUnion₂.mp hit
      have mem : a ∈ u := Set.mem_iUnion.mpr ⟨j,aj⟩
      have outside : a ∉ tail b := fun p => p.2 hit
      rw [Finset.sum_eq_single_of_mem j hj,ha j,indicator_of_mem aj,indicator_of_mem mem,
        indicator_of_notMem outside,sub_self,neg_zero]
      intro k _ ne
      exact (ha k).trans (indicator_of_notMem (show a ∉ s k from
        fun ak => Set.disjoint_left.mp (disj ne) ak aj) _)
    · rw [Finset.sum_eq_zero,zero_sub]
      · by_cases mem : a ∈ u
        · rw [indicator_of_mem mem,indicator_of_mem (show a ∈ tail b from ⟨mem,hit⟩)]
        · rw [indicator_of_notMem mem,indicator_of_notMem (show a ∉ tail b from fun e => mem e.1)]
      · exact fun j hj => (ha j).trans (indicator_of_notMem (show a ∉ s j from
          fun aj => hit (Set.mem_iUnion₂.mpr ⟨j,hj,aj⟩)) _)
  let val (b : Finset ℕ) (a : X) := ‖(tail b).indicator x a‖^2
  have lim : Tendsto (fun b => ∫ a, val b a ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun a => ‖x a‖^2) _ _
      (square_integrable μ x)
    · refine Eventually.of_forall fun a => tendsto_const_nhds.congr' ?_
      by_cases h : a ∈ u
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
        filter_upwards [eventually_ge_atTop ({j} : Finset ℕ)] with b sub
        have hb : j ∈ b := sub (Finset.mem_singleton_self j)
        have off : a ∉ tail b := fun e => e.2 (Set.mem_iUnion₂.mpr ⟨j,hb,hj⟩)
        simp only [val,indicator_of_notMem off,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      · exact Eventually.of_forall fun b => by
          have off : a ∉ tail b := fun e => h e.1
          simp only [val,indicator_of_notMem off,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    · exact Eventually.of_forall fun b => ((Lp.memLp x).indicator (mt b)).aestronglyMeasurable.norm.pow 2
    · refine Eventually.of_forall fun b => Eventually.of_forall fun a => ?_
      unfold val
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) _
  rw [integral_zero] at lim
  have z := lim.sqrt
  rw [Real.sqrt_zero] at z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine z.congr fun b => ?_
  rw [diff b,norm_neg,← Real.sqrt_sq (norm_nonneg (projection μ (tail b) x)),norm_square]
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [read μ (mt b) x] with a ha
  exact congrArg (fun y : ℂ => ‖y‖^2) ha.symm

end
end Foundations.Substitutions.YangMills.Spectral

namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Model Model.PisotMassGap
open scoped InnerProductSpace ENNReal Classical
noncomputable section

abbrev Spatial := EuclideanSpace ℝ (Fin 3)
abbrev Momentum := EuclideanSpace ℝ (Fin 4)
def energy (p : Momentum) := p (Fin.last 3)
def space (p : Momentum) : Spatial := WithLp.toLp 2 fun i => p i.castSucc
def cone : Set Momentum := {p | ‖space p‖ ≤ energy p}
def square (p : Momentum) := energy p ^ 2 - ‖space p‖ ^ 2
def below (d : ℝ) : Set Momentum := {p | p ∈ cone ∧ p ≠ 0 ∧ square p < d^2}

theorem space_cont : Continuous space :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i.castSucc)

theorem energy_cont : Continuous energy :=
  PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) (Fin.last 3)

theorem cone_closed : IsClosed cone := isClosed_le space_cont.norm energy_cont

theorem below_measurable (d : ℝ) : MeasurableSet (below d) :=
  cone_closed.measurableSet.inter ((measurableSet_singleton (0:Momentum)).compl.inter
    (measurableSet_lt ((energy_cont.pow 2).sub (space_cont.norm.pow 2)).measurable measurable_const))

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC]

/-- Physical momenta have three free spatial coordinates. -/
def shell (x : MassPhase C × Spatial) : Momentum :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x.2.ofLp
    (Real.sqrt (x.1.val^2 + ‖x.2‖^2)))

theorem shell_space (x : MassPhase C × Spatial) : space (shell C x) = x.2 := by
  ext i
  exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i

theorem shell_energy (x : MassPhase C × Spatial) :
    energy (shell C x) = Real.sqrt (x.1.val^2 + ‖x.2‖^2) :=
  Fin.snoc_last (α := fun _ : Fin 4 => ℝ) (Real.sqrt (x.1.val^2 + ‖x.2‖^2)) x.2.ofLp

theorem shell_cont : Continuous (shell C) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact (((continuous_subtype_val.comp continuous_fst).pow 2).add
      (continuous_snd.norm.pow 2)).sqrt
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd

theorem shell_square (x : MassPhase C × Spatial) : square (shell C x) = x.1.val^2 := by
  rw [square,shell_energy,shell_space,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    add_sub_cancel_right]

theorem shell_positive (x : MassPhase C × Spatial) : shell C x ∈ cone := by
  change ‖space (shell C x)‖ ≤ energy (shell C x)
  rw [shell_space,shell_energy]
  exact (Real.sqrt_sq (norm_nonneg x.2)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

theorem phase_lower (x : MassPhase C) : massGap C ≤ x.val := by
  obtain ⟨i,e⟩ := x.property
  exact ((mass_minimum C).1 i).trans_eq e

/-- The zero momentum summand is the vacuum. -/
def law : Measure Momentum :=
  Measure.dirac 0 + ((phaseMeasure C).prod (volume : Measure Spatial)).map (shell C)

theorem shell_ne (pos : 0 < massGap C) (x : MassPhase C × Spatial) : shell C x ≠ 0 := by
  have p : 0 < energy (shell C x) := by
    rw [shell_energy]
    exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (pos.trans_le
      (phase_lower C x.1))) (sq_nonneg _))
  exact fun z => (lt_irrefl (0:ℝ)) (by rw [z] at p; exact p)

theorem forbidden (d : ℝ) (hd : 0 ≤ d) (le : d ≤ massGap C) : law C (below d) = 0 := by
  have none : shell C ⁻¹' below d = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x h
    have small : square (shell C x) < d^2 := h.2.2
    rw [shell_square] at small
    exact (pow_le_pow_left₀ hd (le.trans (phase_lower C x.1)) 2).not_gt small
  have outside : (0:Momentum) ∉ below d := fun h => h.2.1 rfl
  rw [law,Measure.add_apply,Measure.dirac_apply' _ (below_measurable d),
    indicator_of_notMem outside,Measure.map_apply (shell_cont C).measurable
      (below_measurable d),none,measure_empty,zero_add]

theorem zero_projection (d : ℝ) (hd : 0 ≤ d) (le : d ≤ massGap C) :
    projection (law C) (below d) = 0 := by
  have off : ∀ᵐ p ∂law C, p ∉ below d := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using forbidden C d hd le
  ext1 x
  apply Lp.ext
  filter_upwards [off,read (law C) (below_measurable d) x,Lp.coeFn_zero ℂ 2 (law C)]
    with p hp h z
  exact h.trans ((indicator_of_notMem hp _).trans z.symm)

/-- The lowest shell has positive weight on a finite spatial ball. -/
theorem bottom_window (pos : 0 < massGap C) {d : ℝ} (lt : massGap C < d) :
    ∃ U : Set Momentum, MeasurableSet U ∧ U ⊆ below d ∧ 0 < law C U ∧ law C U < ⊤ := by
  let ball := Metric.ball (0:Spatial) 1
  let U := below d ∩ space ⁻¹' ball
  have hm : MeasurableSet U :=
    (below_measurable d).inter (space_cont.measurable Metric.isOpen_ball.measurableSet)
  have off : (0:Momentum) ∉ U := fun h => h.1.2.1 rfl
  have eq : law C U = ((phaseMeasure C).prod volume) (shell C ⁻¹' U) := by
    rw [law,Measure.add_apply,Measure.dirac_apply' _ hm,indicator_of_notMem off,zero_add,
      Measure.map_apply (shell_cont C).measurable hm]
  refine ⟨U,hm,inter_subset_left,?_,?_⟩
  · have incl : ({selectedMass C} : Set (MassPhase C)) ×ˢ ball ⊆ shell C ⁻¹' U := by
      rintro ⟨m,p⟩ ⟨hm,hp⟩
      change m = selectedMass C at hm
      subst m
      refine ⟨⟨shell_positive C _,shell_ne C pos _,?_⟩,?_⟩
      · rw [shell_square]
        exact pow_lt_pow_left₀ lt pos.le (by decide : (2:ℕ) ≠ 0)
      · change space (shell C (selectedMass C,p)) ∈ ball
        rw [shell_space]
        exact hp
    rw [eq]
    apply lt_of_lt_of_le _ (measure_mono incl)
    rw [Measure.prod_prod]
    have pb : 0 < (volume : Measure Spatial) ball :=
      Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self one_pos⟩
    exact pos_iff_ne_zero.mpr (mul_ne_zero (phase_atom C _).ne' pb.ne')
  · have incl : shell C ⁻¹' U ⊆ (univ : Set (MassPhase C)) ×ˢ ball := by
      intro x h
      have b : space (shell C x) ∈ ball := h.2
      exact ⟨mem_univ _,(shell_space C x) ▸ b⟩
    rw [eq]
    apply lt_of_le_of_lt (measure_mono incl)
    rw [Measure.prod_prod,measure_univ,one_mul]
    exact measure_ball_lt_top

theorem exact_gap (pos : 0 < massGap C) {d : ℝ} (hd : 0 ≤ d) :
    projection (law C) (below d) = 0 ↔ d ≤ massGap C := by
  refine ⟨fun h => le_of_not_gt fun lt => ?_,zero_projection C d hd⟩
  obtain ⟨U,hm,sub,nonzero,fin⟩ := bottom_window C pos lt
  have f := memLp_indicator_const (μ := law C) 2 hm (1:ℂ) (Or.inr fin.ne)
  let x := f.toLp _
  have hx : ⇑x =ᵐ[law C] U.indicator (fun _ => (1:ℂ)) := f.coeFn_toLp
  have e := read (law C) (below_measurable d) x
  rw [h,zero_apply] at e
  have off : ∀ᵐ a ∂law C, a ∉ U := by
    filter_upwards [hx,e,Lp.coeFn_zero ℂ 2 (law C)] with a ha ea z member
    rw [indicator_of_mem member] at ha
    rw [indicator_of_mem (sub member)] at ea
    exact one_ne_zero (ha.symm.trans (ea.symm.trans z))
  rw [ae_iff] at off
  exact nonzero.ne' (by simpa only [not_not,Set.ofPred_mem_eq] using off)

theorem positive_energy : projection (law C) coneᶜ = 0 := by
  have zero : (0:Momentum) ∈ cone := by
    change ‖space 0‖ ≤ energy 0
    have z : space 0 = 0 := by ext i; rfl
    rw [z,norm_zero]
    exact le_rfl
  have miss : shell C ⁻¹' coneᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun x h => h (shell_positive C x)
  have h : law C coneᶜ = 0 := by
    rw [law,Measure.add_apply,Measure.dirac_apply' _ cone_closed.measurableSet.compl,
      indicator_of_notMem (show (0:Momentum) ∉ coneᶜ from fun a => a zero),
      Measure.map_apply (shell_cont C).measurable cone_closed.measurableSet.compl,
      miss,measure_empty,zero_add]
  have good : ∀ᵐ x ∂law C, x ∈ cone := ae_iff.mpr h
  ext1 x
  apply Lp.ext
  filter_upwards [good,read (law C) cone_closed.measurableSet.compl x,
    Lp.coeFn_zero ℂ 2 (law C)] with a ha e z
  exact e.trans ((indicator_of_notMem (show a ∉ coneᶜ from fun b => b ha) _).trans z.symm)

end
end Foundations.Substitutions.YangMills.Spectral

namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Model Model.PisotMassGap Filter
open scoped Topology InnerProductSpace ENNReal Classical
noncomputable section
variable (μ : Measure Momentum)

def wave (t p : Momentum) := Complex.exp ((inner ℝ p t : ℂ) * Complex.I)

theorem wave_unit (t p : Momentum) : ‖wave t p‖ = 1 := by
  rw [wave,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,
    zero_mul,sub_zero,Real.exp_zero]

theorem wave_cont (p : Momentum) : Continuous fun t => wave t p :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (innerSL ℝ p).continuous).mul
    continuous_const)

theorem modulate (t : Momentum) (x : Lp ℂ 2 μ) :
    MemLp (fun p => wave t p * x p) 2 μ := by
  have cont : Continuous (wave t) := by
    have eq : wave t = fun p => wave p t := funext fun p => by rw [wave,wave,real_inner_comm]
    rw [eq]
    exact wave_cont t
  apply (Lp.memLp x).of_le (cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
  exact Eventually.of_forall fun p => by rw [Pi.mul_apply,norm_mul,wave_unit,one_mul]

def move (t : Momentum) (x : Lp ℂ 2 μ) := (modulate μ t x).toLp _

theorem move_ae (t : Momentum) (x : Lp ℂ 2 μ) :
    ∀ᵐ p ∂μ, move μ t x p = wave t p * x p := (modulate μ t x).coeFn_toLp

theorem move_norm (t : Momentum) (x : Lp ℂ 2 μ) : ‖move μ t x‖ = ‖x‖ := by
  have eq : ∀ᵐ p ∂μ, ‖move μ t x p‖ = ‖x p‖ := by
    filter_upwards [move_ae μ t x] with p h
    rw [h,norm_mul,wave_unit,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (eq.mono fun _ e => e.le))
    (Lp.norm_le_norm_of_ae_le (eq.mono fun _ e => e.ge))

def translation (t : Momentum) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := move μ t
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [move_ae μ t (x+y),move_ae μ t x,move_ae μ t y,Lp.coeFn_add x y,
          Lp.coeFn_add (move μ t x) (move μ t y)] with p a b c d e
        rw [a,d,e,Pi.add_apply,Pi.add_apply,b,c,mul_add]
      map_smul' := by
        intro z x
        change move μ t (z • x) = z • move μ t x
        apply Lp.ext
        filter_upwards [move_ae μ t (z • x),move_ae μ t x,Lp.coeFn_smul z x,
          Lp.coeFn_smul z (move μ t x)] with p a b c d
        rw [a,c,d,Pi.smul_apply,Pi.smul_apply,b,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  exact L.mkContinuous 1 fun x => (move_norm μ t x).trans_le (one_mul _).symm.le

theorem translation_zero : translation μ 0 = ContinuousLinearMap.id ℂ _ := by
  ext1 x
  change move μ 0 x = x
  apply Lp.ext
  filter_upwards [move_ae μ 0 x] with p e
  rw [e,wave,inner_zero_right,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]

theorem translation_add (s t : Momentum) :
    (translation μ s).comp (translation μ t) = translation μ (s+t) := by
  ext1 x
  change move μ s (move μ t x) = move μ (s+t) x
  apply Lp.ext
  filter_upwards [move_ae μ s (move μ t x),move_ae μ t x,move_ae μ (s+t) x] with p a b c
  rw [a,b,c,wave,wave,wave,inner_add_right,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]

theorem representation (x : Lp ℂ 2 μ) (t : Momentum) :
    charFun (diagonal μ x) t = ⟪x,translation μ t x⟫_ℂ := by
  change (∫ p, wave t p ∂diagonal μ x) = ⟪x,move μ t x⟫_ℂ
  have meas := (square_integrable μ x).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [diagonal,integral_withDensity_eq_integral_toReal_smul₀ meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [move_ae μ t x] with p h
  rw [h,ENNReal.toReal_ofReal (sq_nonneg _),← smul_eq_mul (wave t p),
     inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.real_smul,Complex.ofReal_pow,mul_comm]
  rfl

theorem strong (x : Lp ℂ 2 μ) : Continuous fun t => translation μ t x := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let f (t p : Momentum) := ‖wave t p * x p - wave s p * x p‖^2
  have eq (t) : ‖translation μ t x - translation μ s x‖^2 = ∫ p, f t p ∂μ := by
    change ‖move μ t x - move μ s x‖^2 = _
    rw [norm_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (move μ t x) (move μ s x),move_ae μ t x,move_ae μ s x]
      with p a b c
    rw [a,Pi.sub_apply,b,c]
  have lim : Tendsto (fun t => ∫ p, f t p ∂μ) (𝓝 s) (𝓝 (∫ _ : Momentum, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => 2^2*‖x p‖^2) _ _
      ((square_integrable μ x).const_mul _)
    · refine Eventually.of_forall fun p => ?_
      have c : Continuous (fun t => f t p) :=
        (((wave_cont p).mul continuous_const).sub continuous_const).norm.pow 2
      simpa only [show f s p = 0 by simp [f]] using c.tendsto s
    · exact Eventually.of_forall fun t =>
        ((modulate μ t x).aestronglyMeasurable.sub (modulate μ s x).aestronglyMeasurable).norm.pow 2
    · refine Eventually.of_forall fun t => Eventually.of_forall fun p => ?_
      have h := norm_sub_le (wave t p * x p) (wave s p * x p)
      rw [norm_mul,norm_mul,wave_unit,wave_unit,one_mul,← two_mul] at h
      unfold f
      rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h _
  rw [integral_zero] at lim
  have z := lim.sqrt
  rw [Real.sqrt_zero] at z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact z.congr fun t => by rw [← eq,Real.sqrt_sq (norm_nonneg _)]

theorem detects_momentum (p : Momentum) (h : ∀ t, wave t p = 1) : p = 0 := by
  by_contra ne
  have pos := pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)
  have e := h ((Real.pi / ‖p‖^2) • p)
  rw [wave,real_inner_smul_right,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ pos,
    Complex.exp_pi_mul_I] at e
  exact two_ne_zero (α := ℂ) (one_add_one_eq_two.symm.trans (neg_eq_iff_add_eq_zero.mp e))

theorem fixed_origin (x : Lp ℂ 2 μ)
    (fixed : ∀ t, translation μ t x = x) : ∀ᵐ p ∂μ, p ≠ 0 → x p = 0 := by
  obtain ⟨seq,dense⟩ := TopologicalSpace.exists_dense_seq Momentum
  have all : ∀ᵐ p ∂μ, ∀ n : ℕ, x p = wave (seq n) p * x p := by
    apply ae_all_iff.mpr
    intro n
    have e := move_ae μ (seq n) x
    rw [show move μ (seq n) x = x from fixed _] at e
    exact e
  filter_upwards [all] with p h ne
  by_contra nz
  have c : (fun t => wave t p) = fun _ => 1 := dense.equalizer (wave_cont p)
    continuous_const (funext fun n => mul_right_cancel₀ nz ((h n).symm.trans (one_mul _).symm))
  exact ne (detects_momentum p (congrFun c))

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC] (pos : 0 < massGap C)

include pos in
theorem vacuum_mass : law C {0} = 1 := by
  have off : shell C ⁻¹' ({0} : Set Momentum) = ∅ :=
    eq_empty_of_forall_notMem fun x h => shell_ne C pos x h
  rw [law,Measure.add_apply,Measure.map_apply (shell_cont C).measurable (measurableSet_singleton _),
    off,measure_empty,add_zero,Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_of_mem (mem_singleton _)]
  rfl

def vacuum (hp : 0 < massGap C) : Lp ℂ 2 (law C) :=
  indicatorConstLp 2 (measurableSet_singleton 0)
    (show law C {0} ≠ ⊤ by rw [vacuum_mass C hp]; exact ENNReal.one_ne_top) 1

theorem vacuum_ae (hp : 0 < massGap C) :
    ⇑(vacuum C hp) =ᵐ[law C] ({0}:Set Momentum).indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn ..

theorem vacuum_unit (hp : 0 < massGap C) : ‖vacuum C hp‖ = 1 := by
  rw [vacuum,norm_indicatorConstLp two_ne_zero (by simp : (2:ℝ≥0∞) ≠ ⊤),Measure.real,vacuum_mass C hp]
  simp

theorem vacuum_fixed (hp : 0 < massGap C) (t : Momentum) :
    translation (law C) t (vacuum C hp) = vacuum C hp := by
  change move _ _ _ = _
  apply Lp.ext
  filter_upwards [move_ae (law C) t (vacuum C hp),vacuum_ae C hp] with p h z
  rw [h,z]
  by_cases eq : p = 0
  · rw [eq,wave,inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
  · rw [indicator_of_notMem (show p ∉ ({0}:Set Momentum) from eq),mul_zero]

theorem vacuum_unique (hp : 0 < massGap C) (x : Lp ℂ 2 (law C))
    (fixed : ∀ t, translation (law C) t x = x) :
    ∃ c : ℂ, c • vacuum C hp = x := by
  refine ⟨x 0,?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (x 0) (vacuum C hp),vacuum_ae C hp,fixed_origin _ x fixed]
    with p h z off
  rw [h,Pi.smul_apply,z,smul_eq_mul]
  by_cases eq : p = 0
  · rw [eq,indicator_of_mem (mem_singleton _),mul_one]
  · rw [indicator_of_notMem (show p ∉ ({0}:Set Momentum) from eq),mul_zero]
    exact (off eq).symm

end
end Foundations.Substitutions.YangMills.Spectral

#print axioms Foundations.Substitutions.YangMills.Spectral.additive
#print axioms Foundations.Substitutions.YangMills.Spectral.adjoint
#print axioms Foundations.Substitutions.YangMills.Spectral.diagonal_identity
#print axioms Foundations.Substitutions.YangMills.Spectral.exact_gap
#print axioms Foundations.Substitutions.YangMills.Spectral.positive_energy
#print axioms Foundations.Substitutions.YangMills.Spectral.representation
#print axioms Foundations.Substitutions.YangMills.Spectral.strong
#print axioms Foundations.Substitutions.YangMills.Spectral.vacuum_unit
#print axioms Foundations.Substitutions.YangMills.Spectral.vacuum_unique
#print axioms Foundations.Substitutions.YangMills.Spectral.vacuum_fixed
