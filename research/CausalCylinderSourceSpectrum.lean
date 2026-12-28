import research.CausalCylinderSourceBalance
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime Connected
open scoped Classical InnerProductSpace ENNReal
noncomputable section

theorem law_split {H : HilbertSpace} (T : TranslationAction H) (x : H.carrier) :
    Frequency.law (dynamics T) (SpaceTime.insert T x 0) + Frequency.law T (constantPart T x) =
      Frequency.law T x := by
  apply Measure.ext_of_charFun
  funext p
  rw [Frequency.S.char_sum,Frequency.representation,Frequency.representation,Frequency.representation,
    part_fixed]
  let c := constantPart T x
  let y := (fluctuation T x).val
  have yc : y+c=x := sub_add_cancel _ _
  have mem : c ∈ constants T := (constants T).starProjection_apply_mem _
  have hx : ⟪y,c⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (fluctuation T x).property _ mem
  have hy : ⟪c,T.operator p y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Connected.orthogonal T p y (fluctuation T x).property) _ mem
  change ⟪(0:ℂ),0⟫_ℂ + ⟪y,T.operator p y⟫_ℂ + ⟪c,c⟫_ℂ = _
  rw [inner_zero_left,zero_add,← yc,map_add,mem p,inner_add_left,inner_add_right,inner_add_right,
    hx,hy,zero_add,add_zero]

def restore (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun e => ENNReal.ofReal ((1+|e|)^8))

def damped (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun e => ENNReal.ofReal (UV.inverseMass e))

theorem restore_damped (μ : Measure ℝ) : restore (damped μ) = μ := by
  have a : Measurable (fun e => ENNReal.ofReal (UV.inverseMass e)) := by
    unfold UV.inverseMass
    fun_prop
  have b : Measurable (fun e : ℝ => ENNReal.ofReal ((1+|e|)^8)) := by fun_prop
  rw [restore,damped,← withDensity_mul μ a b]
  have unit : (fun e => ENNReal.ofReal (UV.inverseMass e)) *
      (fun e : ℝ => ENNReal.ofReal ((1+|e|)^8)) = 1 := by
    funext e
    rw [Pi.mul_apply,Pi.one_apply,UV.inverseMass,← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]
  rw [unit,withDensity_one]

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


local notation "E" => CrossTime.sectorSpace B
local notation "G" => native B Q
local notation "R" => SpaceTime.translations G
variable (hg : g.IsSimple) (hs : 0 < slope)

theorem bands (x : E) (s : Set ℝ) (h : MeasurableSet s) :
    (Energy.law B hs x).real s = ‖band B s x‖^2 := by
  rw [Measure.real,Energy.law_apply B hs x h,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem project_split (x : E) :
    Energy.law B hs (continuousPart G x).val + Energy.law B hs (remainder G x) =
      Energy.law B hs x := by
  apply Measure.ext
  intro s h
  rw [← ofReal_measureReal,← ofReal_measureReal (μ := Energy.law B hs x),
    measureReal_add_apply,bands B hs _ s h,bands B hs _ s h,bands B hs _ s h,
    split_bands B Q hs x h]

theorem original : Energy.law B hs (origin B hg hs) = damped S.spectrum := by
  apply Measure.ext
  intro s h
  rw [← ofReal_measureReal,bands B hs _ s h,weighted B hg hs h,damped,withDensity_apply _ h]
  exact ofReal_integral_eq_lintegral_ofReal
    (UV.critical_energy hg hs S.pair.axial S.pair.spectral).integrableOn
    (Eventually.of_forall fun e => by unfold UV.inverseMass; positivity)

theorem marginal_axis (x : sector G) :
    (Frequency.law R x).map time = Energy.law B hs x.val := by
  apply Measure.ext_of_charFun
  funext t
  rw [Energy.axis_char,Frequency.representation,time_law]

def zeroMode : Measure ℝ :=
  (Frequency.law R (constantPart R (continuousPart G (origin B hg hs)))).map time

def unresolved : Measure ℝ := Energy.law B hs (remainder G (origin B hg hs))

theorem distribution :
    marginal B Q hg hs + zeroMode B Q hg hs + unresolved B Q hg hs = damped S.spectrum := by
  rw [← original B hg hs,← project_split B Q hs,marginal,zeroMode,unresolved,
    ← Measure.map_add _ _ Energy.time_measurable]
  change (Frequency.law (dynamics R) (SpaceTime.insert R _ 0) + _).map time + _ = _
  rw [law_split,marginal_axis B Q hs]

theorem spectrum :
    restore (marginal B Q hg hs) + restore (zeroMode B Q hg hs) + restore (unresolved B Q hg hs) =
      S.spectrum := by
  have eq := congrArg restore (distribution B Q hg hs)
  rw [restore_damped] at eq
  simpa only [restore,withDensity_add_measure] using eq

#print axioms spectrum

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source

