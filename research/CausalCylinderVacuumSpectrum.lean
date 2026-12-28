import research.CausalCylinderVacuumAction

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


open Connected
open scoped ENNReal
local notation "T" => translations (native B Q)

private def plusGround (c : ℂ) (μ : Measure ℝ) :=
  ENNReal.ofReal (‖c‖^2) • Measure.dirac (0:ℝ) + μ

private instance diracFinite (c : ℂ) :
    IsFiniteMeasure (ENNReal.ofReal (‖c‖^2) • Measure.dirac (0:ℝ)) where
  measure_univ_lt_top := by
    rw [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _),smul_eq_mul,Pi.one_apply,mul_one]
    exact ENNReal.ofReal_lt_top

private instance plusFinite (c : ℂ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (plusGround c μ) := by
  unfold plusGround
  infer_instance

private theorem plusChar (c : ℂ) (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun (plusGround c μ) t = ⟪c,c⟫_ℂ + charFun μ t := by
  have integrable (ν : Measure ℝ) [IsFiniteMeasure ν] :
      Integrable (fun x : ℝ => Complex.exp (t*x*Complex.I)) ν :=
    (integrable_const (1:ℝ)).mono (by fun_prop) (by simp [Complex.norm_exp])
  rw [plusGround,charFun_apply_real,charFun_apply_real,
    integral_add_measure (integrable _) (integrable _),integral_smul_measure,
    integral_dirac,ENNReal.toReal_ofReal (sq_nonneg _),inner_self_eq_norm_sq_to_K]
  simp [Complex.real_smul]

private theorem plusOff (c : ℂ) (μ : Measure ℝ) {s : Set ℝ} (h : MeasurableSet s)
    (hn : 0 ∉ s) : plusGround c μ s = μ s := by
  rw [plusGround,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ h,
    Set.indicator_of_notMem hn,smul_zero,zero_add]

section General
variable {Z : HilbertSpace} (R : TranslationAction Z) (μ : Z.carrier → Measure ℝ)
    [∀ x, IsFiniteMeasure (μ x)]

def connectedLaw (x : (space R).carrier) := plusGround x.fst (μ x.snd.val)

instance connectedFinite (x : (space R).carrier) : IsFiniteMeasure (connectedLaw R μ x) :=
  plusFinite _ _

theorem connectedAxis (rep : ∀ t x, charFun (μ x) t = ⟪x,R.operator (Energy.axisTime t) x⟫_ℂ)
    (x : (space R).carrier) (t : ℝ) :
    charFun (connectedLaw R μ x) t = ⟪x,(dynamics R).operator (Energy.axisTime t) x⟫_ℂ := by
  rw [connectedLaw,plusChar,rep]
  rfl

theorem connectedVacuum (rep : ∀ t x, charFun (μ x) t = ⟪x,R.operator (Energy.axisTime t) x⟫_ℂ) :
    connectedLaw R μ (unitWord R) = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  funext t
  rw [connectedAxis R μ rep,invariant,inner_self_eq_norm_sq_to_K,unit_norm,charFun_dirac]
  simp

def constantPart (x : Z.carrier) := (constants R).starProjection x

theorem part_fixed (x : Z.carrier) (p : Spacetime) :
    R.operator p (constantPart R x) = constantPart R x :=
  (show constantPart R x ∈ constants R from (constants R).starProjection_apply_mem x) p

def insert (x : Z.carrier) (c : ℂ) : (space R).carrier := WithLp.toLp 2 (c,fluctuation R x)

omit [∀ x, IsFiniteMeasure (μ x)] in
theorem inserted (x : Z.carrier) (c : ℂ) {s : Set ℝ} (h : MeasurableSet s) (hn : 0 ∉ s) :
    connectedLaw R μ (insert R x c) s = μ (fluctuation R x).val s := plusOff _ _ h hn
end General

variable (hs : 0 < slope)

def spectrumLaw := connectedLaw T (fun x => Energy.law B hs x.val)

instance spectrumFinite (x : (space T).carrier) : IsFiniteMeasure (spectrumLaw B Q hs x) :=
  connectedFinite T (fun x => Energy.law B hs x.val) x

theorem spectrumAxis (x : (space T).carrier) (t : ℝ) :
    charFun (spectrumLaw B Q hs x) t =
      ⟪x,(dynamics T).operator (Energy.axisTime t) x⟫_ℂ :=
  connectedAxis T (fun x => Energy.law B hs x.val) (time_law B Q hs) x t

theorem spectrumPositive (x : (space T).carrier) :
    spectrumLaw B Q hs x (Set.Iio 0) = 0 :=
  (plusOff x.fst (Energy.law B hs x.snd.val.val) measurableSet_Iio
    (lt_irrefl (0:ℝ))).trans (Energy.energy_nonnegative B hs _)

theorem ground_atom : spectrumLaw B Q hs (unitWord T) = Measure.dirac 0 :=
  connectedVacuum T (fun x => Energy.law B hs x.val) (time_law B Q hs)

include hs in
theorem off_ground {s : Set ℝ} (h : MeasurableSet s) (hn : 0 ∉ s)
    (x : sector (native B Q)) :
    band B s (fluctuation T x).val.val = band B s x.val := by
  let y := constantPart T x
  have fix := part_fixed T x
  have eq := (stationary B Q hs y).mp (fun t => fix _)
  have idy : band B {0} y.val = y.val :=
    (read_energy B Q hs (measurableSet_singleton _) y).symm.trans (congrArg Subtype.val eq)
  have emp : s ∩ {0} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro a ha
    exact hn ((Set.mem_singleton_iff.mp ha.2) ▸ ha.1)
  have vanish : band B s y.val = 0 := by
    rw [← idy,← ContinuousLinearMap.comp_apply,band_inter B hs h (measurableSet_singleton _),
      emp,(band_zero B hs MeasurableSet.empty).mpr measure_empty]
    rfl
  change band B s (x.val - y.val) = _
  rw [map_sub,vanish,sub_zero]

theorem preserved_bands {s : Set ℝ} (h : MeasurableSet s) (hn : 0 ∉ s)
    (x : sector (native B Q)) (c : ℂ) :
    spectrumLaw B Q hs (insert T x c) s = Energy.law B hs x.val s := by
  rw [spectrumLaw, inserted _ _ _ _ h hn,Energy.law_apply B hs _ h,Energy.law_apply B hs x.val h,
      off_ground B Q hs h hn]

#print axioms spectrumPositive
#print axioms spectrumAxis
#print axioms ground_atom
#print axioms preserved_bands

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime

