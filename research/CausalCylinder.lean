import research.ObserverDensity
import Foundations.Substitutions.YangMills.AdelicVacuum
import Foundations.Substitutions.WilsonTick.RavelTraceCoefficient
import Foundations.Substitutions.WilsonTick.Wick.Trace

/-! A finite observer fixes a cylinder of threads. Conditional readings use
one common completion for both insertions and both signs. -/
namespace NativePisotInterface.Singular
open PisotSpec PisotSpec.Subst JointSpectral JointSpectral.Observer MeasureTheory Filter
open Foundations.Substitutions.YangMills.Spectral
open scoped Topology Classical ENNReal
noncomputable section

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T) (w : Thread)
    (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)
local notation "G" => returnGeometry R len ex tr
local notation "I₀" => startingVertex R len ex tr

def visits (t : ℤ) (k : ℕ) : Finset ℤ :=
  (Finset.range (k+1)).image fun j : ℕ => t - (j : ℤ)

def cylinderAt (t u : ℤ) (k : ℕ) : Set Thread :=
  {v | ∀ i ∈ visits t k ∪ visits u k, v i = w i}

theorem cylinderAt_meas (t u : ℤ) (k : ℕ) : MeasurableSet (cylinderAt w t u k) := by
  unfold cylinderAt
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (show Measurable (fun v : Thread => v i) from measurable_pi_apply i) (measurableSet_singleton (w i))

include len in
theorem mark_agree (v : Thread) (t : ℤ) (k : ℕ) :
    markAt R v k t = markAt R w k t ↔ v t = w t ∧ v (t-1) = w (t-1) := by
  constructor
  · intro h
    have a := congrArg (fun p : Reading => p.2.1) h
    have b := congrArg (fun p : Reading => p.2.2.2.1) h
    change actual R v t k false = actual R w t k false at a
    change actual R v t k false - actual R v (t-1) k false =
      actual R w t k false - actual R w (t-1) k false at b
    rw [a] at b
    exact ⟨(actual_identifies R v len w t k).mp a,
      (actual_identifies R v len w (t-1) k).mp (sub_right_inj.mp b)⟩
  · rintro ⟨a,b⟩
    simp only [markAt,changeAt,actual_read R v len,actual_read R w len,a,b]

theorem visit_eq (v : Thread) (t : ℤ) (k : ℕ)
    (h : ∀ i ∈ visits t k, v i = w i) :
    v t = w t ∧ recent v (t+1) k = recent w (t+1) k := by
  have e (j : ℕ) (hj : j ≤ k) : v (t-j) = w (t-j) :=
    h _ (Finset.mem_image_of_mem (fun i : ℕ => t - (i : ℤ)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  refine ⟨by simpa using e 0 (Nat.zero_le _),?_⟩
  unfold recent
  apply congrArg List.ofFn
  funext j
  simp only [past,add_sub_cancel_right]
  exact e j.val j.isLt.le

theorem input_agree (v : Thread) (t : ℤ) (k : ℕ)
    (h : ∀ i ∈ visits t k, v i = w i) :
    densityInput R v len ex tr k t = densityInput R w len ex tr k t := by
  obtain ⟨a,b⟩ := visit_eq w v t k h
  funext i
  cases i with
  | none => rfl
  | some i =>
    simp only [densityInput,observedInput,Ravel.LevelCarrier.Geometry.oriented,
      Ravel.LevelCarrier.Geometry.clockInput,realized,Subtype.ext_iff,
      orientation_read R v len,orientation_read R w len,a,b]

theorem average_pair (μ : Measure Thread) [IsFiniteMeasure μ] (t u : ℤ) (k : ℕ)
    (mass : Option ((G).Occurrences k I₀) → ℝ)
    {A : Set Thread} (ha : MeasurableSet A) (live : μ A ≠ 0) (h : A ⊆ cylinderAt w t u k) :
    (⨍ v in A, densityPair R v len ex tr k t u mass ∂μ) =
      densityPair R w len ex tr k t u mass := by
  refine Eq.trans (setAverage_congr_fun ha (Eventually.of_forall fun v hv => ?_))
    (setAverage_const live (measure_ne_top μ A) _)
  have e := h hv
  rw [densityPair,densityPair,input_agree R w len ex tr v t k
    (fun i hi => e i (Finset.mem_union_left _ hi)),input_agree R w len ex tr v u k
    (fun i hi => e i (Finset.mem_union_right _ hi)),exposure_eq R v len,exposure_eq R w len]

theorem completion_limit (μ : ℕ → Measure Thread) [∀ d, IsFiniteMeasure (μ d)]
    (t : ℤ) (u : ℕ → ℤ) (mass : ∀ d, Option ((G).Occurrences d I₀) → ℝ)
    (A : ℕ → Set Thread) (ha : ∀ d, MeasurableSet (A d)) (live : ∀ d, μ d (A d) ≠ 0)
    (h : ∀ d, A d ⊆ cylinderAt w t (u d) d) :
    Tendsto (fun d => scale (exposureAt R w d t) *
      (⨍ v in A d, densityPair R v len ex tr d t (u d) (mass d) ∂(μ d))) atTop (𝓝 0) := by
  apply (density_limit R w len ex tr t u mass).congr
  intro d
  rw [average_pair R w len ex tr (μ d) t (u d) d (mass d) (ha d) (live d) (h d)]

/- Time share of an indexed child in the actual complete population.
Occurrences of the same overlap remain distinct. -/
variable (k : ℕ)
local notation "Occ" => Ravel.LevelCarrier.Geometry.Occurrences G k I₀

def timeShare (u : ℤ) (a : Occ) :=
  (if a.1.val = recent w (u+1) k then (G).clockTime k I₀ a else 0) / ovLen ℓ R.root

theorem timeShare_total (u : ℤ) :
    ∑ a : Occ, timeShare R w len ex tr k u a = 1 := by
  unfold timeShare
  rw [← Finset.sum_div,recorded_time R w len ex tr k u]
  exact div_self (ovLen_pos len.1 (tr.overlap _ R.mem)).ne'

theorem timeShare_read (u : ℤ) (a : Occ) :
    timeShare R w len ex tr k u a = if a.1.val = recent w (u+1) k then
      ovLen ℓ a.2.1.val / ((β^R.depth)^k * ovLen ℓ R.root) else 0 := by
  rw [timeShare,time_exact R len ex tr k]
  split
  · simp only [div_eq_mul_inv,mul_inv_rev]; ring
  · exact zero_div _

theorem power_average (t u : ℤ) :
    exposureAt R w k t ^ 3 * (G).power k I₀ (densityInput R w len ex tr k u) =
      (48 / Real.pi * ovLen ℓ R.root) * ∑ a : Occ,
        timeShare R w len ex tr k u a * (ovLen ℓ R.root / ovLen ℓ a.2.1.val)^3 := by
  rw [power_identity R w len ex tr k t u,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [timeShare,shape,unitVolume_exact]
  split
  · have hw := (ovLen_pos len.1 (tr.overlap _ R.mem)).ne'
    have hp := Real.pi_pos.ne'
    field_simp
    ring
  · rw [zero_div,zero_mul,mul_zero,mul_zero]

/- If either sign is unresolved, use the mass of the joint agreement event. -/
include len in
theorem signed_average (μ : Measure Thread) [IsFiniteMeasure μ] (A : Set Thread)
    (live : μ A ≠ 0) (t u : ℤ) :
    (⨍ v in A, orientation R v t k * orientation R v u k ∂μ) =
      2 * μ.real (A ∩ {v : Thread | v t = v u}) / μ.real A - 1 := by
  let B := {v : Thread | v t = v u}
  have hb : MeasurableSet B := measurableSet_eq_fun
    (show Measurable (fun v : Thread => v t) from measurable_pi_apply t)
    (show Measurable (fun v : Thread => v u) from measurable_pi_apply u)
  have eq : (fun v : Thread => orientation R v t k * orientation R v u k) =
      fun v => B.indicator (fun _ => (2 : ℝ)) v - 1 := by
    funext v
    rw [signed_pair R v len]
    by_cases e : v t = v u
    · rw [if_pos e,Set.indicator_of_mem (show v ∈ B from e)]
      norm_num
    · rw [if_neg e,Set.indicator_of_notMem (show v ∉ B from e),zero_sub]
  have nz : μ.real A ≠ 0 := (ENNReal.toReal_pos live (measure_ne_top μ A)).ne'
  rw [eq,setAverage_eq,integral_sub ((integrable_const _).indicator hb) (integrable_const _),
    setIntegral_indicator hb,setIntegral_const,setIntegral_const]
  simp only [smul_eq_mul,B]
  field_simp

/-- Condition the recorded occupation measure on this encounter before
reading its signed density in the observer's own spacetime. -/
def conditionalDensity (t : ℤ) :=
  eventDensity R w t k / (logMeasure R w k {markAt R w k t}).toReal

include len ex tr in
theorem conditional_read (t : ℤ) :
    conditionalDensity R w k t =
      orientation R w t k / (exposureAt R w k t ^ 4 * (Real.pi / 24)) := by
  have hr := exposure_positive R w len ex tr k t
  rw [conditionalDensity,event_atom,ENNReal.toReal_ofReal hr.le,
    eventDensity,density_formula _ hr,unitVolume_exact]
  simp only [div_eq_mul_inv,mul_inv_rev,pow_succ _ 3]
  ring

include len ex tr in
theorem conditional_mass (g : Motion) (t : ℤ) :
    (∫ _ : Momentum in liveCell R w k g t, conditionalDensity R w k t) =
      orientation R w t k := by
  have hr := exposure_positive R w len ex tr k t
  rw [setIntegral_const,smul_eq_mul,live_volume R w len ex tr,conditional_read R w len ex tr]
  exact mul_div_cancel₀ _ (mul_pos (pow_pos hr 4) (div_pos Real.pi_pos (by norm_num))).ne'

include len ex tr in
theorem conditional_pair (t u : ℤ) :
    exposureAt R w k t ^ 8 * (conditionalDensity R w k t * conditionalDensity R w k u) =
      (24 / Real.pi)^2 * (if w t = w u then 1 else -1) := by
  rw [conditional_read R w len ex tr,conditional_read R w len ex tr,
    show exposureAt R w k u = exposureAt R w k t by
      rw [exposure_eq R w len,exposure_eq R w len],div_mul_div_comm,signed_pair R w len]
  have hr := (exposure_positive R w len ex tr k t).ne'
  have hp := Real.pi_pos.ne'
  field_simp

include len ex tr in
theorem conditional_average (μ : Measure Thread) [IsFiniteMeasure μ] (A : Set Thread)
    (live : μ A ≠ 0) (t u : ℤ) :
    (⨍ v in A, scale (exposureAt R v k t) *
      (conditionalDensity R v k t * conditionalDensity R v k u) ∂μ) =
      ((Real.log ((ovLen ℓ R.root / (β^R.depth)^k)⁻¹))^2 * (24 / Real.pi)^2) *
        (2 * μ.real (A ∩ {v : Thread | v t = v u}) / μ.real A - 1) := by
  let c := (Real.log ((ovLen ℓ R.root / (β^R.depth)^k)⁻¹))^2 * (24 / Real.pi)^2
  have eq : (fun v : Thread => scale (exposureAt R v k t) *
      (conditionalDensity R v k t * conditionalDensity R v k u)) =
      fun v => c * (orientation R v t k * orientation R v u k) := by
    funext v
    rw [scale,mul_comm (_ ^ 8),mul_assoc,conditional_pair R v len ex tr,
      exposure_eq R v len,signed_pair R v len]
    exact (mul_assoc _ _ _).symm
  rw [eq,← signed_average R len k μ A live t u,setAverage_eq,setAverage_eq,
    integral_const_mul,smul_eq_mul,smul_eq_mul]
  exact mul_left_comm _ _ _

theorem endpoints (t u : ℤ) {v : Thread} (hv : v ∈ cylinderAt w t u k) :
    v t = v u ↔ w t = w u := by
  rw [(visit_eq w v t k (fun i hi => hv i (Finset.mem_union_left _ hi))).1,
    (visit_eq w v u k (fun i hi => hv i (Finset.mem_union_right _ hi))).1]

section
variable {X : Type} [MeasurableSpace X] (readout : X → Thread)

omit [MeasurableSpace X] in
theorem agreement_event (t u : ℤ) {A : Set X}
    (h : A ⊆ readout ⁻¹' cylinderAt w t u k) :
    A ∩ {x | readout x t = readout x u} = if w t = w u then A else ∅ := by
  ext x
  by_cases hx : x ∈ A
  · have e := endpoints w k t u (v := readout x) (h hx)
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,hx,true_and,e]
    split <;> simp_all only [Set.notMem_empty]
  · split <;> simp [hx]

theorem agreement_probability (μ : Measure X) [IsFiniteMeasure μ] (t u : ℤ)
    {A : Set X} (live : μ A ≠ 0) (h : A ⊆ readout ⁻¹' cylinderAt w t u k) :
    μ.real (A ∩ {x | readout x t = readout x u}) / μ.real A =
      if w t = w u then 1 else 0 := by
  rw [agreement_event w k readout t u h]
  split
  · exact div_self (ENNReal.toReal_pos live (measure_ne_top μ A)).ne'
  · rw [measureReal_empty,zero_div]

open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open scoped InnerProductSpace
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {μ : Measure X} [IsProbabilityMeasure μ] (J : JointVacuum C hp μ)

theorem vacuum_agreement (t u : ℤ) {A : Set X} (ha : MeasurableSet A)
    (live : μ A ≠ 0) (h : A ⊆ readout ⁻¹' cylinderAt w t u k) :
    (⟪vacuum C hp,J.event (A ∩ {x | readout x t = readout x u}) (vacuum C hp)⟫_ℂ).re /
      (⟪vacuum C hp,J.event A (vacuum C hp)⟫_ℂ).re =
      if w t = w u then 1 else 0 := by
  have hm : MeasurableSet (A ∩ {x | readout x t = readout x u}) := by
    rw [agreement_event w k readout t u h]
    split
    · exact ha
    · exact MeasurableSet.empty
  rw [J.expectation hm,J.expectation ha,Complex.ofReal_re,Complex.ofReal_re]
  exact agreement_probability w k readout μ t u live h
end

include len ex tr in
theorem conditioned_abs (μ : Measure Thread) [IsFiniteMeasure μ] (t u : ℤ)
    {A : Set Thread} (live : μ A ≠ 0) (h : A ⊆ cylinderAt w t u k) :
    |⨍ v in A, scale (exposureAt R v k t) *
      (conditionalDensity R v k t * conditionalDensity R v k u) ∂μ| =
      (Real.log (exposureAt R w k t)⁻¹)^2 * (24 / Real.pi)^2 := by
  have e := agreement_probability w k id μ t u live (A := A) h
  simp only [id_eq] at e
  rw [conditional_average R len ex tr k μ A live t u,exposure_eq R w len,
    mul_div_assoc,e,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  split <;> norm_num

include len ex tr in
theorem conditioned_escape (μ : Measure Thread) [IsFiniteMeasure μ] (t : ℤ) (u : ℕ → ℤ)
    (A : ℕ → Set Thread) (live : ∀ d, μ (A d) ≠ 0)
    (h : ∀ d, A d ⊆ cylinderAt w t (u d) d) :
    Tendsto (fun d => |⨍ v in A d, scale (exposureAt R v d t) *
      (conditionalDensity R v d t * conditionalDensity R v d (u d)) ∂μ|) atTop atTop := by
  have small : Tendsto (fun d => exposureAt R w d t) atTop (𝓝[>] 0) :=
    radius_limit R len ex tr (past w (t+1))
  have lg := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp small)
  have lim := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp lg).atTop_mul_const
    (pow_pos (div_pos (by norm_num : (0:ℝ) < 24) Real.pi_pos) 2)
  apply lim.congr
  intro d
  rw [conditioned_abs R w len ex tr d μ t (u d) (live d) (h d),Real.log_inv]
  rfl


open PisotSpec PisotSpec.AdelicSadic Foundations.Substitutions.Evolution
open Foundations.Substitutions.Evolution.CausalSectors SadicGeomContext

open Foundations.Substitutions.YangMills.Spectral.JointVacuum
theorem decoded_agreement {d : ℕ} [NeZero d] {F : Family d}
    (seq : ℕ → F.ι) (hd : 2 ≤ d) (j : Fin d) (readout : ShiftSpace F seq → Thread)
    (t u : ℤ) {U : Set (ShiftSpace F seq)}
    (live : (canonicalCtx F).haar (decoded seq hd j U) ≠ 0)
    (h : U ⊆ readout ⁻¹' cylinderAt w t u k) :
    (canonicalCtx F).haar.real
        (decoded seq hd j (U ∩ {x | readout x t = readout x u})) /
      (canonicalCtx F).haar.real (decoded seq hd j U) =
        if w t = w u then 1 else 0 := by
  rw [agreement_event w k readout t u h]
  split
  · exact div_self (ENNReal.toReal_pos live (measure_ne_top _ _)).ne'
  · rw [decoded,Set.preimage_empty,measureReal_empty,zero_div]

include len ex tr in
theorem conditioned_hierarchy (μ : Measure Thread) [IsFiniteMeasure μ] (t : ℤ) (u : ℕ → ℤ)
    (A : ℕ → Set Thread) (live : ∀ d, μ (A d) ≠ 0)
    (h : ∀ d, A d ⊆ cylinderAt w t (u d) d)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ) (props : P.Properties order) :
    ∀ᶠ d in atTop, |(scale (exposureAt R w d t) • P.traceTwo (exposureAt R w d t)).re| <
      |⨍ v in A d, scale (exposureAt R v d t) *
        (conditionalDensity R v d t * conditionalDensity R v d (u d)) ∂μ| := by
  let c := 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  have lim : Tendsto (fun r => (scale r • P.traceTwo r).re) (𝓝[>] (0:ℝ)) (𝓝 c) :=
    Complex.continuous_re.continuousAt.tendsto.comp props.nonfree.shortDistance
  have small : Tendsto (fun d => exposureAt R w d t) atTop (𝓝[>] 0) :=
    radius_limit R len ex tr (past w (t+1))
  filter_upwards [((lim.comp small).abs).eventually (gt_mem_nhds (lt_add_one |c|)),
    (conditioned_escape R w len ex tr μ t u A live h).eventually
      (eventually_ge_atTop (|c| + 1))] with d low high
  exact lt_of_lt_of_le low high

end

namespace Past
open PisotSpec.AdelicSadic SadicGeomContext
open Foundations.Substitutions.YangMills.Spectral.JointVacuum
noncomputable section
variable {d : ℕ} [NeZero d] {F : Family d} (seq : ℕ → F.ι) (hd : 2 ≤ d) (j : Fin d)
local notation "X" => ShiftSpace F seq
local notation "C" => canonicalCtx F

/-- The cut is at zero. Only the letters at -1 through -k are observed. -/
def record (w : X) (k : ℕ) : Set X :=
  {v | ∀ i : ℕ, i < k → v.val (-1 - (i : ℤ)) = w.val (-1 - (i : ℤ))}

omit [NeZero d] in
theorem nested (w : X) {m k : ℕ} (h : m ≤ k) : record seq w k ⊆ record seq w m :=
  fun _ hv i hi => hv i (hi.trans_le h)

omit [NeZero d] in
theorem coord (i : ℤ) : Continuous (fun w : X => w.val i) :=
  (continuous_apply i).comp continuous_subtype_val

omit [NeZero d] in
theorem record_open (w : X) (k : ℕ) : IsOpen (record seq w k) := by
  induction k with
  | zero => simp [record]
  | succ k ih =>
    have e : record seq w (k+1) = record seq w k ∩
        (fun v : X => v.val (-1 - (k : ℤ))) ⁻¹' {w.val (-1 - (k : ℤ))} := by
      ext v
      exact ⟨fun h => ⟨nested seq w (Nat.le_succ k) h,h k (Nat.lt_succ_self k)⟩,
        fun h i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
          (h.1 i) (fun e => e.symm ▸ h.2)⟩
    rw [e]
    exact ih.inter ((isOpen_discrete _).preimage (coord seq _))

/-- Two legal continuations agreeing on the entire past have the same
Adelic phase. Shift them together into their common past. The phase
difference is constant and both shifted words have a common limit. -/
theorem phase_eq (w v : X) (h : ∀ k, v ∈ record seq w k) :
    (C).codingMap seq hd j v = (C).codingMap seq hd j w := by
  let pair (k : ℕ) := (iterateShift seq (-(k:ℤ)) v,iterateShift seq (-(k:ℤ)) w)
  obtain ⟨z,q,hq,lim⟩ := CompactSpace.tendsto_subseq pair
  have eq : z.1 = z.2 := by
    apply Subtype.ext
    funext i
    apply tendsto_nhds_unique_of_eventuallyEq
      (((coord seq i).tendsto _).comp lim.fst_nhds) (((coord seq i).tendsto _).comp lim.snd_nhds)
    filter_upwards [hq.tendsto_atTop.eventually (eventually_ge_atTop (i.toNat+1))] with a ha
    change v.val (i + -(q a : ℤ)) = w.val (i + -(q a : ℤ))
    let m := ((q a : ℤ) - i - 1).toNat
    rw [show i + -(q a : ℤ) = -1 - (m : ℤ) by unfold m; omega]
    exact h (m+1) m (Nat.lt_succ_self _)
  have sub := (((C).coding_cont seq hd j).tendsto _ |>.comp lim.fst_nhds).sub
    (((C).coding_cont seq hd j).tendsto _ |>.comp lim.snd_nhds)
  rw [eq,sub_self] at sub
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds sub
  filter_upwards with a
  simp only [Function.comp_apply,pair,coding_equiv,orbit,add_sub_add_right_eq_sub]

theorem eventually_fixed (readout : X → Bool) (hc : Continuous readout) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    ∀ᶠ k in atTop, ∀ v ∈ record seq w k, readout v = readout w := by
  filter_upwards [(C).decode_ae seq hd j rfl] with y hy
  let w := (C).decode seq hd j rfl y
  suffices ∃ m, ∀ v ∈ record seq w m, readout v = readout w by
    obtain ⟨m,hm⟩ := this
    exact (eventually_ge_atTop m).mono fun k hk v hv => hm v (nested seq w hk hv)
  by_contra! bad
  choose v hv diff using bad
  obtain ⟨z,q,hq,lim⟩ := CompactSpace.tendsto_subseq v
  have zpast : ∀ k, z ∈ record seq w k := by
    intro k i hi
    apply tendsto_nhds_unique_of_eventuallyEq (((coord seq _).tendsto _).comp lim)
      tendsto_const_nhds
    filter_upwards [hq.tendsto_atTop.eventually (eventually_ge_atTop k)] with a ha
    exact hv (q a) i (hi.trans_le ha)
  have zw : w = z := hy.2 z ((phase_eq seq hd j w z zpast).trans hy.1)
  have near := ((hc.tendsto _).comp lim).eventually (isOpen_discrete {readout z} |>.mem_nhds
    (Set.mem_singleton _))
  obtain ⟨a,ha⟩ := near.exists
  exact diff (q a) ((show readout (v (q a)) = readout z from ha).trans (congrArg readout zw.symm))


theorem past_live :
    ∀ᵐ y ∂(C).haar, ∀ k, (C).haar (decoded seq hd j
      (record seq ((C).decode seq hd j rfl y) k)) ≠ 0 := by
  filter_upwards [(C).decode_ae seq hd j rfl] with y hy
  intro k
  let U := record seq ((C).decode seq hd j rfl y) k
  let B := ((C).codingMap seq hd j '' Uᶜ)ᶜ
  have op : IsOpen B :=
    (((record_open seq _ k).isClosed_compl.isCompact.image
      ((C).coding_cont seq hd j)).isClosed).isOpen_compl
  have mem : y ∈ B := by
    rintro ⟨v,hv,eq⟩
    apply hv
    rw [← hy.2 v eq]
    exact fun _ _ => rfl
  apply ne_of_gt
  refine lt_of_lt_of_le (op.measure_pos (C).haar ⟨y,mem⟩) (measure_mono_ae ?_)
  filter_upwards [(C).decode_ae seq hd j rfl] with x hx hb
  by_contra hn
  exact hb ⟨_,hn,hx.1⟩

/-- Both insertions are functions of a single decoded word. -/
def prediction (w : X) (k : ℕ) (a b : X → Bool) :=
  (C).haar.real (decoded seq hd j (record seq w k ∩ {v | a v = b v})) /
    (C).haar.real (decoded seq hd j (record seq w k))

theorem fixed_prediction (a b : X → Bool) (ha : Continuous a) (hb : Continuous b) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    ∀ᶠ k in atTop, prediction seq hd j w k a b = if a w = b w then 1 else 0 := by
  filter_upwards [past_live seq hd j,eventually_fixed seq hd j a ha,
    eventually_fixed seq hd j b hb] with y live fa fb
  let w := (C).decode seq hd j rfl y
  filter_upwards [fa,fb] with k ea eb
  have eq : record seq w k ∩ {v | a v = b v} =
      if a w = b w then record seq w k else ∅ := by
    ext v
    by_cases hv : v ∈ record seq w k
    · simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,ea v hv,eb v hv]
      change (v ∈ record seq w k ∧ a w = b w) ↔ _
      split <;> rename_i e <;> simp [e,hv]
    · split <;> simp [hv]
  change prediction seq hd j w k a b = if a w = b w then 1 else 0
  rw [prediction,eq]
  split
  · exact div_self (ENNReal.toReal_pos (live k) (measure_ne_top _ _)).ne'
  · rw [decoded,Set.preimage_empty,measureReal_empty,zero_div]


/-- Split the entire current cylinder by the next older letter. This
applies equally to its full mass and to its agreement mass. -/
theorem refine_mass (w : X) (k : ℕ) {E : Set X} (he : MeasurableSet E) :
    (C).haar.real (decoded seq hd j (record seq w k ∩ E)) =
      ∑ i : Fin d, (C).haar.real (decoded seq hd j
        ((record seq w k ∩ E) ∩ {v | v.val (-1 - (k : ℤ)) = i})) := by
  let U := record seq w k ∩ E
  let piece (i : Fin d) := decoded seq hd j (U ∩ {v | v.val (-1 - (k : ℤ)) = i})
  have cover : decoded seq hd j U = ⋃ i, piece i := by
    ext y
    rw [Set.mem_iUnion]
    exact ⟨fun h => ⟨((C).decode seq hd j rfl y).val (-1 - (k : ℤ)),h,rfl⟩,
      fun ⟨_,h⟩ => h.1⟩
  rw [cover]
  apply measureReal_iUnion_fintype
  · intro i l ne
    exact Set.disjoint_left.mpr fun y hi hl => ne (hi.2.symm.trans hl.2)
  · intro i
    apply decoded_meas
    exact ((record_open seq w k).measurableSet.inter he).inter
      ((coord seq _).measurable (measurableSet_singleton i))
  · exact fun _ => measure_ne_top _ _

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T) (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)

/- The two signed densities use the same decoded word, even when the
readout or the second interaction time changes with resolution. -/
include len ex tr in
theorem native_trace (w : X) (k : ℕ) (t u : ℤ) (readout : X → Thread)
    (hr : Measurable readout) (live : (C).haar (decoded seq hd j (record seq w k)) ≠ 0) :
    (⨍ y in decoded seq hd j (record seq w k),
      let v := readout ((C).decode seq hd j rfl y)
      scale (exposureAt R v k t) * (conditionalDensity R v k t * conditionalDensity R v k u)
      ∂(C).haar) =
    ((Real.log ((ovLen ℓ R.root / (β^R.depth)^k)⁻¹))^2 * (24 / Real.pi)^2) *
      (2 * prediction seq hd j w k (fun x => readout x t) (fun x => readout x u) - 1) := by
  let A := decoded seq hd j (record seq w k)
  let f := readout ∘ (C).decode seq hd j rfl
  let B := {y | f y t = f y u}
  let c := (Real.log ((ovLen ℓ R.root / (β^R.depth)^k)⁻¹))^2 * (24 / Real.pi)^2
  have mf : Measurable f := hr.comp ((C).decode_meas seq hd j rfl)
  have hb : MeasurableSet B := measurableSet_eq_fun
    ((measurable_pi_apply t).comp mf) ((measurable_pi_apply u).comp mf)
  have eq : (fun y => scale (exposureAt R (f y) k t) *
      (conditionalDensity R (f y) k t * conditionalDensity R (f y) k u)) =
      fun y => c * (B.indicator (fun _ => (2:ℝ)) y - 1) := by
    funext y
    rw [scale,mul_comm (_ ^ 8),mul_assoc,conditional_pair R (f y) len ex tr,
      exposure_eq R (f y) len,← mul_assoc]
    apply congrArg (c * ·)
    by_cases e : f y t = f y u
    · rw [if_pos e,Set.indicator_of_mem (show y ∈ B from e)]
      norm_num
    · rw [if_neg e,Set.indicator_of_notMem (show y ∉ B from e),zero_sub]
  change (⨍ y in A, scale (exposureAt R (f y) k t) *
    (conditionalDensity R (f y) k t * conditionalDensity R (f y) k u) ∂(C).haar) =
    c * (2 * ((C).haar.real (A ∩ B) / (C).haar.real A) - 1)
  have nz : (C).haar.real A ≠ 0 := (ENNReal.toReal_pos live (measure_ne_top _ _)).ne'
  rw [eq,setAverage_eq,integral_const_mul,integral_sub ((integrable_const _).indicator hb)
    (integrable_const _),setIntegral_indicator hb,setIntegral_const,setIntegral_const]
  simp only [smul_eq_mul]
  field_simp

include len ex tr in
theorem fixed_trace_escape (t u : ℤ) (readout : X → Thread) (hc : Continuous readout) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    Tendsto (fun k => |⨍ z in decoded seq hd j (record seq w k),
                      let v := readout ((C).decode seq hd j rfl z)
                      scale (exposureAt R v k t) *
                        (conditionalDensity R v k t * conditionalDensity R v k u)
                      ∂(C).haar|) atTop atTop := by
  filter_upwards [past_live seq hd j, fixed_prediction seq hd j _ _
    ((continuous_apply t).comp hc) ((continuous_apply u).comp hc)] with y live pred
  let w := (C).decode seq hd j rfl y
  have small : Tendsto (fun k => exposureAt R (readout w) k t) atTop (𝓝[>] 0) :=
    radius_limit R len ex tr (past (readout w) (t+1))
  have lg := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp small)
  have lim := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp lg).atTop_mul_const
    (pow_pos (div_pos (by norm_num : (0:ℝ) < 24) Real.pi_pos) 2)
  apply lim.congr'
  filter_upwards [pred] with k e
  simp only [Function.comp_apply] at e ⊢
  change prediction seq hd j w k (fun x => readout x t) (fun x => readout x u) =
    (if readout w t = readout w u then 1 else 0) at e
  rw [native_trace seq hd j R len ex tr w k t u readout hc.measurable (live k),e,
    abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),Real.log_inv,
    exposure_eq R (readout w) len]
  split <;> norm_num

open Foundations.Substitutions.YangMills.Spectral
open JointSpectral JointSpectral.Observer

/-- Multiplication in the product of the phase operator algebras
composes the two fields at the same compatible phase. -/
def sectionField (w : ShiftSpace F seq) (k : ℕ) (readout : ShiftSpace F seq → Thread) (g : Motion) (l : EventLabels.carrier) (f : YangMills.TestFunction)
    (y : ↥(decoded seq hd j (record seq w k))) :=
  (system R (readout ((canonicalCtx F).decode seq hd j rfl y.val)) len ex tr k g).field l f

theorem section_W3 (w : ShiftSpace F seq) (k : ℕ) (readout : ShiftSpace F seq → Thread) (g : Motion) (l r : EventLabels.carrier) {f q : YangMills.TestFunction}
    (sep : YangMills.FieldSystem.SpacelikeSeparated f q) :
    Commute (sectionField seq hd j R len ex tr w k readout g l f)
      (sectionField seq hd j R len ex tr w k readout g r q) := by
  unfold Commute SemiconjBy
  funext y
  apply LinearMap.ext
  intro v
  exact cell_locality R (readout ((canonicalCtx F).decode seq hd j rfl y.val))
    len ex tr k g l r f q sep v


/- Observe the successive extensions at the forward edge of the past
cylinder. The initial mark is measured from zero. Later increments are
differences of the two successive measured contrasts on the same side. -/
def edgeMark (v : Thread) (s : Bool) (k : ℕ) :=
  contrast R (fun i => v i) k s / gain R false false

def incrementAt (v : Thread) (s : Bool) : ℕ → ℝ
  | 0 => edgeMark R v s 0
  | i+1 => edgeMark R v s (i+1) - edgeMark R v s i

def perReturn (v : Thread) (s : Bool) (k : ℕ) :=
  (∑ i ∈ Finset.range (k+1), incrementAt R v s i) / ((k:ℝ)+1)

include len ex in
theorem mark_orientation (v : Thread) (s : Bool) (k : ℕ) :
    edgeMark R v s k = orientation R v k k := by
  rw [edgeMark,contrast_read R len ex,orientation_read R v len]
  have nz := (gain_pair R len false).1
  cases e : v k
  · exact div_self nz
  · rw [show gain R true false = -gain R false false from (neg_sub _ _).symm,neg_div,div_self nz]
    rfl

include len ex in
theorem perReturn_read (v : Thread) (s : Bool) (k : ℕ) :
    perReturn R v s k = orientation R v k k / ((k:ℝ)+1) := by
  have telescope : ∑ i ∈ Finset.range (k+1), incrementAt R v s i = edgeMark R v s k := by
    induction k with
    | zero => rw [Finset.sum_range_one,incrementAt]
    | succ k ih => rw [Finset.sum_range_succ,ih,incrementAt,add_sub_cancel]
  rw [perReturn,telescope,mark_orientation R len ex]

/-- One density for each cut of the same measured interval. -/
def returnDensity (v : Thread) (s : Bool) (k : ℕ) :=
  perReturn R v s k / volume.real (diamond (exposureAt R v k k))

include len ex tr in
theorem density_read (v : Thread) (s : Bool) (k : ℕ) :
    returnDensity R v s k = conditionalDensity R v k k / ((k:ℝ)+1) := by
  rw [returnDensity,perReturn_read R len ex,volume_exact (exposure_positive R v len ex tr k k),
    unitVolume_exact,conditional_read R v len ex tr]
  exact div_right_comm _ _ _

include len ex tr in
theorem pair_read (v : Thread) (k : ℕ) :
    scale (exposureAt R v k k) * (returnDensity R v false k * returnDensity R v true k) =
      ((Real.log ((ovLen ℓ R.root / (β^R.depth)^k)⁻¹) / ((k:ℝ)+1)) * (24 / Real.pi))^2 := by
  rw [density_read R len ex tr,density_read R len ex tr,div_mul_div_comm,scale,
    mul_comm (_ ^ 8),mul_assoc,← mul_div_assoc,conditional_pair R v len ex tr,if_pos rfl,
    exposure_eq R v len]
  rw [mul_pow,div_pow,mul_one,← sq,← mul_div_assoc,div_pow,div_mul_eq_mul_div]

include len ex tr in
theorem cylinder_pair (w : X) (k : ℕ) (readout : X → Thread)
    (live : (C).haar (decoded seq hd j (record seq w k)) ≠ 0) :
    (⨍ y in decoded seq hd j (record seq w k),
      let v := readout ((C).decode seq hd j rfl y)
      scale (exposureAt R v k k) * (returnDensity R v false k * returnDensity R v true k)
      ∂(C).haar) =
      ((Real.log ((ovLen ℓ R.root / (β^R.depth)^k)⁻¹) / ((k:ℝ)+1)) * (24 / Real.pi))^2 := by
  refine Eq.trans (setAverage_congr_fun (decoded_meas seq hd j (record_open seq w k).measurableSet)
    (Eventually.of_forall fun y _ => ?_)) (setAverage_const live (measure_ne_top _ _) _)
  exact pair_read R len ex tr _ k


include len ex tr in
theorem resolution_count (v : Thread) (t : ℤ) (k : ℕ) :
    Real.log (ovLen ℓ R.root / exposureAt R v k t) / Real.log (β ^ R.depth) = (k:ℝ) := by
  have hw := (ovLen_pos len.1 (tr.overlap _ R.mem)).ne'
  have hb := Real.log_pos (one_lt_pow₀ ex R.positive.ne')
  rw [exposure_eq R v len,div_div_eq_mul_div,mul_comm,
    mul_div_cancel_right₀ _ hw,Real.log_pow,mul_div_cancel_right₀ _ hb.ne']

include len ex tr in
theorem rate_limit :
    Tendsto (fun k : ℕ => Real.log ((ovLen ℓ R.root / (β^R.depth)^k)⁻¹) / ((k:ℝ)+1))
      atTop (𝓝 (Real.log (β^R.depth))) := by
  have hw := (ovLen_pos len.1 (tr.overlap _ R.mem)).ne'
  have hb := zero_lt_one.trans (one_lt_pow₀ ex R.positive.ne')
  let b := Real.log (β^R.depth)
  let c := Real.log (ovLen ℓ R.root) + b
  have grows : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have lim := (tendsto_const_nhds (x := b)).sub
    ((tendsto_const_nhds (x := c)).div_atTop grows)
  rw [sub_zero] at lim
  apply lim.congr
  intro k
  rw [Real.log_inv,Real.log_div hw (pow_ne_zero _ hb.ne'),Real.log_pow]
  change b - c / ((k:ℝ)+1) = -(_ - (k:ℝ)*b) / _
  have nz := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) k) zero_lt_one).ne'
  field_simp
  unfold c
  ring

include len ex tr in
theorem cylinder_limit (readout : ℕ → X → Thread) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    Tendsto (fun k => ⨍ z in decoded seq hd j (record seq w k),
                      let v := readout k ((C).decode seq hd j rfl z)
                      scale (exposureAt R v k k) *
                        (returnDensity R v false k * returnDensity R v true k)
                      ∂(C).haar) atTop (𝓝 ((Real.log (β^R.depth) * (24 / Real.pi))^2)) := by
  filter_upwards [past_live seq hd j] with y live
  apply (((rate_limit R len ex tr).mul_const (24 / Real.pi)).pow 2).congr
  intro k
  exact (cylinder_pair seq hd j R len ex tr _ k (readout k) (live k)).symm


/-- Number of completed returns at the probe's time resolution. -/
def depthAt (r : ℝ) := ⌊Real.log (ovLen ℓ R.root / r) / Real.log (β ^ R.depth)⌋₊

include len ex tr in
theorem depth_clock (v : Thread) (t : ℤ) (k : ℕ) :
    depthAt R (exposureAt R v k t) = k := by
  rw [depthAt,resolution_count R len ex tr,Nat.floor_natCast]

include len ex tr in
theorem probe_rate :
    Tendsto (fun r : ℝ => Real.log r⁻¹ / ((depthAt R r:ℝ)+1)) (𝓝[>] 0)
      (𝓝 (Real.log (β^R.depth))) := by
  let b := Real.log (β^R.depth)
  let W := ovLen ℓ R.root
  let x (r : ℝ) := Real.log (W/r) / b
  have hw : 0 < W := ovLen_pos len.1 (tr.overlap _ R.mem)
  have hb : 0 < b := Real.log_pos (one_lt_pow₀ ex R.positive.ne')
  have hx : Tendsto x (𝓝[>] 0) atTop :=
    (Real.tendsto_log_atTop.comp (show Tendsto (fun r : ℝ => W / r) (𝓝[>] 0) atTop by
      simp only [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop hw)).atTop_div_const hb
  have up := (tendsto_const_nhds (x := b)).sub ((tendsto_const_nhds (x := Real.log W)).div_atTop hx)
  have down := (tendsto_nat_floor_div_atTop.comp hx).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hx)
  rw [sub_zero] at up
  rw [add_zero] at down
  have lim := up.div down one_ne_zero
  rw [div_one] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin,hx.eventually (eventually_gt_atTop 0)] with r hr hxr
  have pos : 0 < r := hr
  change (b - Real.log W / x r) / ((⌊x r⌋₊:ℝ) / x r + 1 / x r) =
    Real.log r⁻¹ / ((⌊x r⌋₊:ℝ) + 1)
  have base : b * x r = Real.log W + Real.log r⁻¹ := by
    rw [show x r = Real.log (W/r) / b from rfl,mul_div_cancel₀ _ hb.ne',
      Real.log_div hw.ne' pos.ne',Real.log_inv,sub_eq_add_neg]
  rw [← add_div,div_div_eq_mul_div,sub_mul,div_mul_cancel₀ _ hxr.ne',base,add_sub_cancel_left]

/-- Use the actual probe volume between successive clock thresholds. -/
def probe (v : Thread) (s : Bool) (r : ℝ) :=
  perReturn R v s (depthAt R r) / volume.real (diamond r)

include len ex tr in
theorem probe_clock (v : Thread) (s : Bool) (k : ℕ) :
    probe R v s (exposureAt R v k k) = returnDensity R v s k := by
  rw [probe,depth_clock R len ex tr,returnDensity]

include len ex in
theorem probe_pair (v : Thread) {r : ℝ} (hr : 0 < r) :
    scale r * (probe R v false r * probe R v true r) =
      (Real.log r⁻¹ / ((depthAt R r:ℝ)+1) * (24 / Real.pi))^2 := by
  rw [probe,probe,perReturn_read R len ex,perReturn_read R len ex,← sq,
    div_pow,div_pow,orientation_unit R v len,volume_exact hr,unitVolume_exact,scale]
  have hp := Real.pi_pos.ne'
  have hn := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) (depthAt R r)) zero_lt_one).ne'
  have nr := hr.ne'
  field_simp

include len ex in
theorem increment_read (v : Thread) (s : Bool) (i : ℕ) :
    incrementAt R v s (i+1) =
      2 * changeAt R v ((i:ℤ)+1) i false / gain R false false := by
  rw [incrementAt,mark_orientation R len ex,mark_orientation R len ex,
    orientation,orientation,changeAt,Nat.cast_succ,add_sub_cancel_right,
    actual_read R v len,actual_read R v len,actual_read R v len,← sub_div,
    sub_sub_sub_cancel_right,mul_sub]

/-- The Haar integral is taken after multiplying the two sides. -/
def probeMean (w : X) (readout : X → Thread) (r : ℝ) :=
  ⨍ y in decoded seq hd j (record seq w (depthAt R r)),
    let v := readout ((C).decode seq hd j rfl y)
    probe R v false r * probe R v true r ∂(C).haar

include len ex tr in
theorem probe_limit (readout : X → Thread) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    Tendsto (fun r => scale r * probeMean seq hd j R w readout r)
                      (𝓝[>] (0:ℝ)) (𝓝 ((Real.log (β^R.depth) * (24 / Real.pi))^2)) := by
  filter_upwards [past_live seq hd j] with y live
  let w := (C).decode seq hd j rfl y
  apply (((probe_rate R len ex tr).mul_const (24 / Real.pi)).pow 2).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  let k := depthAt R r
  let A := decoded seq hd j (record seq w k)
  have ha : MeasurableSet A := decoded_meas seq hd j (record_open seq w k).measurableSet
  have same (v : Thread) :
      probe R v false r * probe R v true r =
        probe R (readout w) false r * probe R (readout w) true r := by
    simp only [probe,perReturn_read R len ex,← sq,div_pow,orientation_unit R _ len]
  have avg : probeMean seq hd j R w readout r =
      probe R (readout w) false r * probe R (readout w) true r := by
    refine Eq.trans (setAverage_congr_fun ha (Eventually.of_forall fun _ _ => same _))
      (setAverage_const (live k) (measure_ne_top _ _) _)
  rw [avg,probe_pair R len ex (readout w) (show 0 < r from hr)]

/-- The density is a phasewise scalar on the existing local operator,
with both the resolution and the cylinder set by the same clock. -/
def probeField (w : ShiftSpace F seq) (readout : ShiftSpace F seq → Thread) (g : Motion)
    (r : ℝ) (s : Bool) (l : EventLabels.carrier) (f : YangMills.TestFunction)
    (y : ↥(decoded seq hd j (record seq w (depthAt R r)))) :=
  (probe R (readout ((canonicalCtx F).decode seq hd j rfl y.val)) s r : ℂ) •
    sectionField seq hd j R len ex tr w (depthAt R r) readout g l f y

theorem probe_W3 (w : ShiftSpace F seq) (readout : ShiftSpace F seq → Thread) (g : Motion)
    (r : ℝ) (a b : Bool) (l m : EventLabels.carrier) {f q : YangMills.TestFunction}
    (sep : YangMills.FieldSystem.SpacelikeSeparated f q) :
    Commute (probeField seq hd j R len ex tr w readout g r a l f)
      (probeField seq hd j R len ex tr w readout g r b m q) := by
  unfold Commute SemiconjBy
  funext y
  have h := section_W3 seq hd j R len ex tr w (depthAt R r) readout g l m sep
  have hy : Commute (sectionField seq hd j R len ex tr w (depthAt R r) readout g l f y)
      (sectionField seq hd j R len ex tr w (depthAt R r) readout g m q y) :=
    congrFun h.eq y
  exact ((hy.smul_left (probe R (readout ((C).decode seq hd j rfl y.val)) a r : ℂ)).smul_right
    (probe R (readout ((C).decode seq hd j rfl y.val)) b r : ℂ)).eq


theorem scaled_product (w : ShiftSpace F seq) (readout : ShiftSpace F seq → Thread)
    (g : Motion) {r : ℝ} (hr : 0 < r) (l m : EventLabels.carrier)
    (f q : YangMills.TestFunction) (y : ↥(decoded seq hd j (record seq w (depthAt R r)))) :
    (scale r : ℂ) • (probeField seq hd j R len ex tr w readout g r false l f y *
      probeField seq hd j R len ex tr w readout g r true m q y) =
    Complex.ofReal ((Real.log r⁻¹ / ((depthAt R r:ℝ)+1) * (24 / Real.pi))^2) •
      (sectionField seq hd j R len ex tr w (depthAt R r) readout g l f y *
       sectionField seq hd j R len ex tr w (depthAt R r) readout g m q y) := by
  rw [probeField,probeField,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,mul_assoc (scale r),probe_pair R len ex _ hr]

include len ex tr in
theorem amplitude_check (readout : X → Thread)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (test : P.TraceTest) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    (∀ᶠ r in 𝓝[>] (0:ℝ), probeMean seq hd j R w readout r = (P.traceTwo r).re) →
                      (Real.log (β^R.depth) * (24 / Real.pi))^2 =
                        3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 := by
  filter_upwards [probe_limit seq hd j R len ex tr readout] with y lim
  intro w eq
  have target : Tendsto (fun r => (scale r • P.traceTwo r).re) (𝓝[>] (0:ℝ))
      (𝓝 (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4)) :=
    Complex.continuous_re.continuousAt.tendsto.comp test.shortDistance
  apply tendsto_nhds_unique_of_eventuallyEq lim target
  filter_upwards [eq] with r h
  change probeMean seq hd j R ((C).decode seq hd j rfl y) readout r = _ at h
  rw [h,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]


open Foundations.Substitutions.WilsonTick

/-- If infinitesimal elapsed time is reported in the current exposure's
own units, the density is fixed by invariance under a change of units. -/
theorem relative_rate_unique (q : ℝ → ℝ) (unit : q 1 = 1)
    (rescale : ∀ a x : ℝ, 0 < a → 0 < x → a * q (a*x) = q x)
    {x : ℝ} (hx : 0 < x) : q x = 1 / x := by
  have e := rescale x 1 hx zero_lt_one
  rw [mul_one,unit,mul_comm] at e
  exact (eq_div_iff hx.ne').mpr e

def encounter (v : Thread) (k : ℕ) :=
  (logMeasure R v k {markAt R v k k}).toReal

include len ex tr in
theorem encounter_eq (v : Thread) (k : ℕ) :
    encounter R v k = exposureAt R v k k := by
  rw [encounter,event_atom,ENNReal.toReal_ofReal (exposure_positive R v len ex tr k k).le]

def clockSpan (a b : ℝ) := ∫ x in a..b, (1:ℝ) / x

theorem span_read {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    clockSpan a b = Real.log b - Real.log a := by
  rw [clockSpan,integral_one_div_of_pos ha hb,Real.log_div hb.ne' ha.ne']

/-- Include the partially resolved interval after the last whole return. -/
def elapsedResolution (v : Thread) (k : ℕ) (r : ℝ) :=
  (∑ i ∈ Finset.range k, clockSpan (encounter R v (i+1)) (encounter R v i)) +
    clockSpan r (encounter R v k)

include len ex tr in
theorem resolution_exact (v : Thread) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    elapsedResolution R v k r = Real.log (ovLen ℓ R.root) - Real.log r := by
  have pos (i : ℕ) : 0 < encounter R v i := by
    rw [encounter_eq R len ex tr]
    exact exposure_positive R v len ex tr i i
  induction k with
  | zero =>
    rw [elapsedResolution,Finset.sum_range_zero,zero_add,span_read hr (pos 0),
      encounter_eq R len ex tr,exposure_eq R v len,pow_zero,div_one]
  | succ k ih =>
    unfold elapsedResolution at ih ⊢
    rw [Finset.sum_range_succ,← ih,span_read (pos (k+1)) (pos k),
      span_read hr (pos (k+1)),span_read hr (pos k)]
    abel

def response (v : Thread) (s : Bool) (r : ℝ) :=
  (∑ i ∈ Finset.range (depthAt R r + 1), incrementAt R v s i) /
    elapsedResolution R v (depthAt R r) r

include len ex tr in
theorem response_read (v : Thread) (s : Bool) {r : ℝ} (hr : 0 < r) :
    response R v s r = orientation R v (depthAt R r) (depthAt R r) /
      (Real.log (ovLen ℓ R.root) - Real.log r) := by
  have e := perReturn_read R len ex v s (depthAt R r)
  unfold perReturn at e
  have nz := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) (depthAt R r)) zero_lt_one).ne'
  rw [response,resolution_exact R len ex tr v _ hr,(div_left_inj' nz).mp e]


/-- Contract the two signed responses with the project's axial Green
tensor. This is the quadratic part of the component convention. -/
def channel (G : YangMills.GaugeGroup) (v : Thread) (s : Bool) (r : ℝ)
    (a b : CellIndex G) := response R v s r * greenComponent G r a b

def contraction (G : YangMills.GaugeGroup) (v : Thread) (r : ℝ) :=
  (∑ a, ∑ b, channel R G v false r a b * channel R G v true r a b) / 2

include len ex tr in
theorem contraction_exact (G : YangMills.GaugeGroup) (v : Thread) {r : ℝ} (hr : 0 < r) :
    contraction R G v r =
      (1 / (Real.log (ovLen ℓ R.root) - Real.log r)^2) *
        (6 * (Module.finrank ℝ G.lieAlgebra : ℝ) / (Real.pi^4 * r^8)) / 2 := by
  have pair (a b : CellIndex G) :
      channel R G v false r a b * channel R G v true r a b =
        (1 / (Real.log (ovLen ℓ R.root) - Real.log r)^2) * greenComponent G r a b ^ 2 := by
    rw [channel,channel,response_read R len ex tr v false hr,response_read R len ex tr v true hr,
      ← sq,mul_pow,div_pow,orientation_unit R v len]
  unfold contraction
  simp only [pair,← Finset.mul_sum,greenComponent_sq G hr]

def gaugeMean (G : YangMills.GaugeGroup) (w : X) (readout : X → Thread) (r : ℝ) :=
  ⨍ y in decoded seq hd j (record seq w (depthAt R r)),
    contraction R G (readout ((C).decode seq hd j rfl y)) r ∂(C).haar

include len ex tr in
theorem gauge_exact (G : YangMills.GaugeGroup) (readout : X → Thread) :
    ∀ᵐ y ∂(C).haar, ∀ r : ℝ, 0 < r →
      scale r * gaugeMean seq hd j R G ((C).decode seq hd j rfl y) readout r =
        (Real.log r⁻¹ / (Real.log (ovLen ℓ R.root) - Real.log r))^2 *
        (3 * (Module.finrank ℝ G.lieAlgebra : ℝ) / Real.pi^4) := by
  filter_upwards [past_live seq hd j] with y live
  intro r hr
  let w := (C).decode seq hd j rfl y
  let k := depthAt R r
  have e : gaugeMean seq hd j R G w readout r =
      (1 / (Real.log (ovLen ℓ R.root) - Real.log r)^2) *
        (6 * (Module.finrank ℝ G.lieAlgebra : ℝ) / (Real.pi^4 * r^8)) / 2 := by
    refine Eq.trans (setAverage_congr_fun (decoded_meas seq hd j (record_open seq w k).measurableSet)
      (Eventually.of_forall fun z _ => ?_)) (setAverage_const (live k) (measure_ne_top _ _) _)
    exact contraction_exact R len ex tr G _ hr
  rw [e,scale,div_pow]
  by_cases hz : Real.log (ovLen ℓ R.root) - Real.log r = 0
  · simp [hz]
  have hp := Real.pi_pos.ne'
  have nr := hr.ne'
  field_simp
  ring

include len ex tr in
theorem gauge_limit (G : YangMills.GaugeGroup) (readout : X → Thread) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    Tendsto (fun r => scale r * gaugeMean seq hd j R G w readout r)
                      (𝓝[>] (0:ℝ)) (𝓝 (3 * (Module.finrank ℝ G.lieAlgebra : ℝ) / Real.pi^4)) := by
  filter_upwards [gauge_exact seq hd j R len ex tr G readout] with y hy
  let a := Real.log (ovLen ℓ R.root)
  let c := 3 * (Module.finrank ℝ G.lieAlgebra : ℝ) / Real.pi^4
  have grows : Tendsto (fun r : ℝ => a - Real.log r) (𝓝[>] 0) atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_left _ a
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have lim := (((tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := a)).div_atTop grows)).pow 2).mul_const c
  rw [sub_zero,one_pow,one_mul] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin,grows.eventually (eventually_gt_atTop 0)] with r hr pos
  rw [hy r hr,Real.log_inv]
  change (1 - a / (a - Real.log r))^2 * c = (-Real.log r / (a - Real.log r))^2 * c
  rw [← div_self pos.ne',← sub_div,sub_right_comm,sub_self,zero_sub]


include len ex tr in
theorem gauge_nonfree (G : YangMills.GaugeGroup) (hg : G.IsSimple) (readout : X → Thread) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    ∀ terms, ¬ (fun r => (gaugeMean seq hd j R G w readout r : ℂ))
                      =ᶠ[𝓝[>] (0:ℝ)] YangMills.Hierarchy.wickProfile terms := by
  filter_upwards [gauge_limit seq hd j R len ex tr G readout] with y lim
  intro w terms
  apply Wick.excludes (Wick.amplitude_positive hg).ne' _ terms
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp lim).congr
  intro r
  rw [Function.comp_apply,Complex.ofReal_mul,Complex.real_smul]
  rfl

def gaugeField (G : YangMills.GaugeGroup) (w : ShiftSpace F seq)
    (readout : ShiftSpace F seq → Thread) (g : Motion) (r : ℝ)
    (s : Bool) (a b : CellIndex G) (l : EventLabels.carrier) (f : YangMills.TestFunction)
    (y : ↥(decoded seq hd j (record seq w (depthAt R r)))) :=
  (channel R G (readout ((canonicalCtx F).decode seq hd j rfl y.val)) s r a b : ℂ) •
    sectionField seq hd j R len ex tr w (depthAt R r) readout g l f y

theorem gauge_W3 (G : YangMills.GaugeGroup) (w : ShiftSpace F seq)
    (readout : ShiftSpace F seq → Thread) (g : Motion) (r : ℝ)
    (s t : Bool) (a b c e : CellIndex G) (l m : EventLabels.carrier)
    {f q : YangMills.TestFunction} (sep : YangMills.FieldSystem.SpacelikeSeparated f q) :
    Commute (gaugeField seq hd j R len ex tr G w readout g r s a b l f)
      (gaugeField seq hd j R len ex tr G w readout g r t c e m q) := by
  unfold Commute SemiconjBy
  funext y
  have h := section_W3 seq hd j R len ex tr w (depthAt R r) readout g l m sep
  have hy : Commute (sectionField seq hd j R len ex tr w (depthAt R r) readout g l f y)
      (sectionField seq hd j R len ex tr w (depthAt R r) readout g m q y) :=
    congrFun h.eq y
  let v := readout ((C).decode seq hd j rfl y.val)
  exact ((hy.smul_left (channel R G v s r a b : ℂ)).smul_right
    (channel R G v t r c e : ℂ)).eq

/-- Compare with the actual fourth moment without equating a Green
tensor with a Wilson expectation. -/
theorem cell_difference (G : YangMills.GaugeGroup) (v : Thread) (r : ℝ)
    {l : ℕ+} (μ : Measure (YangMills.Configuration G l)) [IsProbabilityMeasure μ]
    (x y : YangMills.Site l) :
    4 * (cellPair μ x y - contraction R G v r) =
      2 * (∑ a, ∑ b, ((cellSecond μ x y a b)^2 -
        channel R G v false r a b * channel R G v true r a b)) +
        ∑ a, ∑ b, cellFourthRemainder μ x y a b := by
  rw [mul_sub,cellPair_components,contraction]
  simp only [Finset.sum_sub_distrib]
  ring


local notation "Geom" => returnGeometry R len ex tr
local notation "Root" => startingVertex R len ex tr

open Matrix
set_option maxHeartbeats 600000 in
theorem current_center (v : Thread) (k : ℕ) (t : ℤ) :
    inner ℂ (ground R len ex tr k)
      (eventCurrent R v len ex tr k t ⟨ground R len ex tr k,Submodule.mem_top⟩).val = 0 := by
  let M := (Geom).exchange k Root fun a =>
    Complex.I * (↑((Geom).flux k Root (densityInput R v len ex tr k t) a) : ℂ)
  change inner ℂ (ground R len ex tr k) (Matrix.toEuclideanLin M (ground R len ex tr k)) = 0
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (M *ᵥ WithLp.ofLp (ground R len ex tr k))
    (star (WithLp.ofLp (ground R len ex tr k))) = 0
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_option,M,Ravel.LevelCarrier.Geometry.exchange,
    ground,constantMode,PiLp.smul_apply,WithLp.ofLp_smul,Pi.smul_apply,Pi.star_apply,zero_mul,
    Finset.sum_const_zero,zero_add,add_zero,neg_mul,Finset.sum_neg_distrib,
    Finset.sum_mul,neg_add_cancel]

theorem section_center (v : Thread) (k : ℕ) (g : Motion)
    (l : EventLabels.carrier) (f : YangMills.TestFunction) :
    inner ℂ (ground R len ex tr k)
      (((system R v len ex tr k g).field l f) ⟨ground R len ex tr k,Submodule.mem_top⟩).val = 0 := by
  change inner ℂ (ground R len ex tr k)
    ((Finsupp.linearCombination ℂ (smeared R v len ex tr k g) l f)
      ⟨ground R len ex tr k,Submodule.mem_top⟩).val = 0
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,
    smeared,LinearMap.smulRight_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,inner_sum,
    inner_smul_right,current_center R len ex tr v k,mul_zero,Finset.sum_const_zero]

theorem gauge_center (G : YangMills.GaugeGroup) (w : ShiftSpace F seq)
    (readout : ShiftSpace F seq → Thread) (g : Motion) (r : ℝ)
    (s : Bool) (a b : CellIndex G) (l : EventLabels.carrier) (f : YangMills.TestFunction)
    (y : ↥(decoded seq hd j (record seq w (depthAt R r)))) :
    let Ω := ground R len ex tr (depthAt R r)
    inner ℂ Ω (gaugeField seq hd j R len ex tr G w readout g r s a b l f y
      ⟨Ω,Submodule.mem_top⟩).val = 0 := by
  intro Ω
  rw [gaugeField,LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right,
    sectionField,section_center,mul_zero]


theorem gauge_product (G : YangMills.GaugeGroup) (w : ShiftSpace F seq)
    (readout : ShiftSpace F seq → Thread) (g : Motion) (r : ℝ)
    (l m : EventLabels.carrier) (f q : YangMills.TestFunction)
    (y : ↥(decoded seq hd j (record seq w (depthAt R r)))) :
    (2:ℂ)⁻¹ • (∑ a, ∑ b,
      gaugeField seq hd j R len ex tr G w readout g r false a b l f y *
      gaugeField seq hd j R len ex tr G w readout g r true a b m q y) =
      (contraction R G (readout ((C).decode seq hd j rfl y.val)) r : ℂ) •
        (sectionField seq hd j R len ex tr w (depthAt R r) readout g l f y *
         sectionField seq hd j R len ex tr w (depthAt R r) readout g m q y) := by
  simp only [gaugeField,smul_mul_assoc,mul_smul_comm,smul_smul,← Finset.sum_smul,
    contraction,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [div_eq_mul_inv,mul_comm _ (2:ℂ)⁻¹]
  apply congrArg (fun z : ℂ => z • _)
  apply congrArg ((2 : ℂ)⁻¹ * ·)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact mul_comm _ _


/- As for the Pisot velocity, use the Gram operator of the actual
Hamiltonian commutator. Here the state is the constant ground vector. -/
variable (v : Thread) (k : ℕ) (t : ℤ)
local notation "Slots" => Ravel.LevelCarrier.Geometry.Occurrences Geom k Root
local notation "Dom" => Ravel.LevelCarrier.Geometry.Domain Geom k Root
local notation "Ω" => ground R len ex tr k
local notation "J" => eventCurrent R v len ex tr k t

def vacuumVector : Dom := ⟨Ω, Submodule.mem_top⟩
local notation "vac" => vacuumVector R len ex tr k

def pulseMatrix :=
  (Geom).exchange k Root fun a =>
    Complex.I * (↑((Geom).flux k Root (densityInput R v len ex tr k t) a) : ℂ)
local notation "M₀" => pulseMatrix R len ex tr v k t

theorem pulse_adjoint : (M₀)ᴴ = M₀ := by
  ext a b
  cases a <;> cases b <;>
    simp [pulseMatrix,Matrix.conjTranspose_apply,Ravel.LevelCarrier.Geometry.exchange]

theorem pulse_symmetric (x y : Dom) :
    inner ℂ x.val (J y).val = inner ℂ (J x).val y.val := by
  change inner ℂ x.val (Matrix.toEuclideanLin (M₀) y.val) =
    inner ℂ (Matrix.toEuclideanLin (M₀) x.val) y.val
  rw [← LinearMap.adjoint_inner_right,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    pulse_adjoint]

theorem active_flux : ∃ a : Slots, (Geom).flux k Root (densityInput R v len ex tr k t) a ≠ 0 := by
  have pos := ovLen_pos len.1 (tr.overlap _ R.mem)
  rw [← recorded_time R v len ex tr k t] at pos
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  refine ⟨a,?_⟩
  rw [density_flux]
  split
  · intro hz
    have e := coefficient_sq _ (time_positive R len ex tr k a) (orientation_unit R v len k t)
    rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0)] at e
    exact (one_div_pos.mpr (mul_pos (pow_pos (time_positive R len ex tr k a) 2)
      unitVolume_pos)).ne e
  · next miss => exact False.elim (ha (if_neg miss))

def pulseNorm := ‖(J vac).val‖

set_option maxHeartbeats 600000 in
theorem pulse_pos : 0 < pulseNorm R len ex tr v k t := by
  obtain ⟨a,ha⟩ := active_flux R len ex tr v k t
  have nz : constantMode R len ex tr k ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun x : EuclideanSpace ℂ (Option Slots) => x none) h : (1:ℂ) = 0)
  apply norm_pos_iff.mpr
  intro zero
  change Matrix.toEuclideanLin (M₀) Ω = 0 at zero
  have e := congrArg (fun x : EuclideanSpace ℂ (Option Slots) => x (some a)) zero
  change ((M₀) *ᵥ WithLp.ofLp Ω) (some a) = 0 at e
  rw [Matrix.mulVec,dotProduct,Fintype.sum_option] at e
  simp only [pulseMatrix,Ravel.LevelCarrier.Geometry.exchange,zero_mul,Finset.sum_const_zero,
    add_zero] at e
  apply (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)) _) e
  change (‖constantMode R len ex tr k‖⁻¹ : ℝ) • (1:ℂ) ≠ 0
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr nz)) one_ne_zero

def insertionAt (c : ℝ) : Module.End ℂ Dom :=
  (↑(c / pulseNorm R len ex tr v k t) : ℂ) • J

theorem unit_pair (a b : ℝ) :
    inner ℂ Ω ((insertionAt R len ex tr v k t a * insertionAt R len ex tr v k t b) vac).val =
      (↑(a*b) : ℂ) := by
  rw [insertionAt,insertionAt,smul_mul_assoc,mul_smul_comm,smul_smul,
    LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right]
  change _ * inner ℂ (vac).val (J (J vac)).val = _
  rw [pulse_symmetric R len ex tr v k t,inner_self_eq_norm_sq_to_K]
  have p := (pulse_pos R len ex tr v k t).ne'
  change (↑(a / pulseNorm R len ex tr v k t) * ↑(b / pulseNorm R len ex tr v k t)) *
    (↑(pulseNorm R len ex tr v k t) : ℂ)^2 = _
  simp only [← Complex.ofReal_pow,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  unfold pulseNorm at *
  field_simp


def pulsePair (a b : ℝ) :=
  (inner ℂ Ω ((insertionAt R len ex tr v k t a * insertionAt R len ex tr v k t b) vac).val).re

theorem pulsePair_read (a b : ℝ) : pulsePair R len ex tr v k t a b = a*b := by
  rw [pulsePair,unit_pair,Complex.ofReal_re]

theorem pulse_center (a : ℝ) : inner ℂ Ω (insertionAt R len ex tr v k t a vac).val = 0 := by
  rw [insertionAt,LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right,
    vacuumVector,current_center,mul_zero]

def pulseTrace (G : YangMills.GaugeGroup) (r : ℝ) :=
  (∑ a, ∑ b, pulsePair R len ex tr v k t
    (channel R G v false r a b) (channel R G v true r a b)) / 2

theorem pulseTrace_eq (G : YangMills.GaugeGroup) (r : ℝ) :
    pulseTrace R len ex tr v k t G r = contraction R G v r := by
  simp only [pulseTrace,pulsePair_read,contraction]

/-- The same vacuum pairing on the unabridged centered Wilson cells,
allowing even the selected thread to depend on the configuration. -/
theorem wilson_read (G : YangMills.GaugeGroup) {l : ℕ+}
    (μ : Measure (YangMills.Configuration G l)) (x y : YangMills.Site l)
    (history : YangMills.Configuration G l → Thread) :
    (∫ U, pulsePair R len ex tr (history U) k t
      (centeredCell μ x U) (centeredCell μ y U) ∂μ) = cellPair μ x y := by
  simp only [pulsePair_read,cellPair]

def vacuumTrace (G : YangMills.GaugeGroup) (w : X) (readout : X → Thread) (r : ℝ) :=
  ⨍ y in decoded seq hd j (record seq w (depthAt R r)),
    pulseTrace R len ex tr (readout ((C).decode seq hd j rfl y)) (depthAt R r)
      (depthAt R r) G r ∂(C).haar

theorem vacuumTrace_eq (G : YangMills.GaugeGroup) (w : X) (readout : X → Thread) :
    vacuumTrace seq hd j R len ex tr G w readout = gaugeMean seq hd j R G w readout := by
  funext r
  simp only [vacuumTrace,gaugeMean,pulseTrace_eq]

theorem vacuum_statistics (G : YangMills.GaugeGroup) (hg : G.IsSimple) (readout : X → Thread) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    let f := vacuumTrace seq hd j R len ex tr G w readout
                    Tendsto (fun r => scale r * f r) (𝓝[>] (0:ℝ))
                      (𝓝 (3 * (Module.finrank ℝ G.lieAlgebra : ℝ) / Real.pi^4)) ∧
                    ∀ terms, ¬ (fun r => (f r : ℂ)) =ᶠ[𝓝[>] (0:ℝ)] YangMills.Hierarchy.wickProfile terms := by
  filter_upwards [gauge_limit seq hd j R len ex tr G readout,
    gauge_nonfree seq hd j R len ex tr G hg readout] with y h e
  dsimp only
  rw [vacuumTrace_eq]
  exact ⟨h,e⟩


/-- Keep the test smearing when moving between different observer times. -/
def normalizedTest (g : Motion) (a : ℝ) (f : YangMills.TestFunction) :=
  testCoefficient R v k g t f • insertionAt R len ex tr v k t a

theorem normalized_W3 (u : ℤ) (g : Motion) (a b : ℝ) {f q : YangMills.TestFunction}
    (sep : YangMills.FieldSystem.SpacelikeSeparated f q) :
    Commute (normalizedTest R len ex tr v k t g a f)
      (normalizedTest R len ex tr v k u g b q) := by
  have h := smeared_exchange R v len ex tr k g t u sep
  simp only [smeared,LinearMap.smulRight_apply] at h
  unfold normalizedTest insertionAt
  rw [smul_comm (testCoefficient R v k g t f),smul_comm (testCoefficient R v k g u q)]
  exact (h.smul_left _).smul_right _

theorem insertion_symmetric (a : ℝ) (x y : Dom) :
    inner ℂ x.val (insertionAt R len ex tr v k t a y).val =
      inner ℂ (insertionAt R len ex tr v k t a x).val y.val := by
  rw [insertionAt,LinearMap.smul_apply,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,inner_smul_right,inner_smul_left,Complex.conj_ofReal,
    pulse_symmetric]

def responseVector := (insertionAt R len ex tr v k t 1 vac).val

theorem response_unit : ‖responseVector R len ex tr v k t‖ = 1 := by
  rw [responseVector,insertionAt,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    norm_smul,Complex.norm_real,Real.norm_of_nonneg
      (one_div_pos.mpr (pulse_pos R len ex tr v k t)).le]
  exact one_div_mul_cancel (pulse_pos R len ex tr v k t).ne'

def mixed (u : ℤ) :=
  (inner ℂ Ω ((insertionAt R len ex tr v k t 1 *
    insertionAt R len ex tr v k u 1) vac).val).re

theorem mixed_exact (u : ℤ) :
    mixed R len ex tr v k t u = 1 -
      ‖responseVector R len ex tr v k t - responseVector R len ex tr v k u‖^2 / 2 := by
  have e := insertion_symmetric R len ex tr v k t 1 vac
    (insertionAt R len ex tr v k u 1 vac)
  unfold mixed
  change (inner ℂ (vac).val (insertionAt R len ex tr v k t 1
    (insertionAt R len ex tr v k u 1 vac)).val).re = _
  rw [e,@norm_sub_sq ℂ,response_unit,response_unit]
  unfold responseVector
  change _ = 1 - (1^2 - 2 * (inner ℂ (insertionAt R len ex tr v k t 1 vac).val (insertionAt R len ex tr v k u 1 vac).val).re + 1^2) / 2
  ring

theorem mixed_one (u : ℤ) :
    mixed R len ex tr v k t u = 1 ↔
      responseVector R len ex tr v k t = responseVector R len ex tr v k u := by
  rw [mixed_exact,sub_eq_self,div_eq_zero_iff]
  simp [sub_eq_zero]


set_option maxHeartbeats 600000 in
theorem slot_zero (a : Slots) :
    responseVector R len ex tr v k t (some a) = 0 ↔
      (Geom).flux k Root (densityInput R v len ex tr k t) a = 0 := by
  have nz : constantMode R len ex tr k ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun x : EuclideanSpace ℂ (Option Slots) => x none) h : (1:ℂ) = 0)
  have nz' : (Ω) none ≠ 0 :=
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr nz)) (one_ne_zero : (1:ℂ) ≠ 0)
  have nc := (one_div_pos.mpr (pulse_pos R len ex tr v k t)).ne'
  change (↑(1 / pulseNorm R len ex tr v k t) : ℂ) *
    (((M₀) *ᵥ WithLp.ofLp Ω) (some a)) = 0 ↔ _
  rw [Matrix.mulVec,dotProduct,Fintype.sum_option]
  simp only [pulseMatrix,Ravel.LevelCarrier.Geometry.exchange,zero_mul,Finset.sum_const_zero,
    add_zero,mul_eq_zero,Complex.ofReal_eq_zero,Complex.I_ne_zero,nc,false_or]
  exact or_iff_left nz'

theorem mixed_history (u : ℤ) (hk : 0 < k) :
    mixed R len ex tr v k t u = 1 ↔ recent v (t+1) k = recent v (u+1) k := by
  rw [mixed_one]
  constructor
  · intro eq
    obtain ⟨a,ha⟩ := active_flux R len ex tr v k t
    have hb : (Geom).flux k Root (densityInput R v len ex tr k u) a ≠ 0 := by
      intro h
      apply ha
      rw [← slot_zero R len ex tr v k t a,eq]
      exact (slot_zero R len ex tr v k u a).mpr h
    rw [density_flux] at ha hb
    exact (of_not_not (fun h => ha (if_neg h))).symm.trans
      (of_not_not (fun h => hb (if_neg h)))
  · intro eq
    have field := congrFun (List.ofFn_injective eq) ⟨0,hk⟩
    have bit : v t = v u := by simpa only [past,add_sub_cancel_right,Nat.cast_zero,sub_zero] using field
    have inp : densityInput R v len ex tr k t = densityInput R v len ex tr k u := by
      funext a
      cases a with
      | none => rfl
      | some a =>
        simp only [densityInput,observedInput,Ravel.LevelCarrier.Geometry.oriented,
          Ravel.LevelCarrier.Geometry.clockInput,realized,Subtype.ext_iff,
          orientation_read R v len,bit,eq]
    simp only [responseVector,insertionAt,pulseNorm,eventCurrent,inp]


/-- Remove only the recorded orientation. The width and all occurrence
indices still belong to the original level. -/
def signal (a : Slots) :=
  orientation R v t k * (Geom).flux k Root (densityInput R v len ex tr k t) a

def totalSignal := ∑ a : Slots, signal R len ex tr v k t a

def clockRatio := (T.sup' ⟨R.root,R.mem⟩ (ovLen ℓ)) / ovLen ℓ R.root

theorem signal_time (a : Slots) :
    signal R len ex tr v k t a * (Geom).clockTime k Root a * Real.sqrt unitVolume =
      if a.1.val = recent v (t+1) k then 1 else 0 := by
  rw [signal,density_flux]
  split
  · have h := time_positive R len ex tr k a
    have hu := unitVolume_pos
    have e := orientation_unit R v len k t
    rw [coefficient,density_formula _ h,volume_exact h,Real.sqrt_mul (pow_pos h 4).le,
      show (Geom).clockTime k Root a ^ 4 = ((Geom).clockTime k Root a ^ 2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
    field_simp
    ring_nf
    simp [e,Real.sq_sqrt hu.le]
  · rw [mul_zero,zero_mul,zero_mul]

theorem signal_nonneg (a : Slots) : 0 ≤ signal R len ex tr v k t a := by
  have h := signal_time R len ex tr v k t a
  rw [mul_assoc] at h
  apply nonneg_of_mul_nonneg_left _ (mul_pos (time_positive R len ex tr k a)
    (Real.sqrt_pos.mpr unitVolume_pos))
  rw [h]
  split <;> first | exact zero_le_one | exact le_rfl

include len tr in
theorem clockRatio_pos : 0 < clockRatio R :=
  have hw := ovLen_pos len.1 (tr.overlap _ R.mem)
  div_pos (hw.trans_le (Finset.le_sup' (ovLen ℓ) R.mem)) hw

theorem root_capture :
    ovLen ℓ R.root ≤ totalSignal R len ex tr v k t *
      ((clockRatio R * exposureAt R v k t)^2 * Real.sqrt unitVolume) := by
  have hw := ovLen_pos len.1 (tr.overlap _ R.mem)
  have mx (a : Slots) : (Geom).clockTime k Root a ≤ clockRatio R * exposureAt R v k t := by
    rw [time_exact R len ex tr,clockRatio,exposure_eq R v len,← mul_div_assoc,
      div_mul_cancel₀ _ hw.ne']
    exact div_le_div_of_nonneg_right (Finset.le_sup' (ovLen ℓ)
      (show a.2.1.val ∈ T from a.2.1.property)) (pow_pos (pow_pos (zero_lt_one.trans ex) _) _).le
  rw [← recorded_time R v len ex tr k t,totalSignal,Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := congrArg (· * (Geom).clockTime k Root a) (signal_time R len ex tr v k t a)
  simp only [ite_mul,one_mul,zero_mul] at h
  rw [← h,mul_right_comm _ (Real.sqrt _),mul_assoc (signal _ _ _ _ _ _ _ _),← sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (time_positive R len ex tr k a).le
      (mx a) 2) (Real.sqrt_nonneg _)) (signal_nonneg R len ex tr v k t a)

theorem total_pos : 0 < totalSignal R len ex tr v k t :=
  pos_of_mul_pos_left ((ovLen_pos len.1 (tr.overlap _ R.mem)).trans_le
    (root_capture R len ex tr v k t)) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

def scatter :=
  (∑ a : Slots, signal R len ex tr v k t a ^ 2) / totalSignal R len ex tr v k t ^ 2

theorem scatter_exact :
    scatter R len ex tr v k t * totalSignal R len ex tr v k t ^ 2 * 2 =
      (Geom).power k Root (densityInput R v len ex tr k t) := by
  rw [scatter,div_mul_cancel₀ _ (pow_pos (total_pos R len ex tr v k t) 2).ne',mul_comm]
  simp only [signal,mul_pow,orientation_unit R v len,one_mul,Ravel.LevelCarrier.Geometry.power]


theorem scatter_nonneg : 0 ≤ scatter R len ex tr v k t :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem scatter_bound :
    scatter R len ex tr v k t ≤ exposureAt R v k t *
      (densityCap R * (clockRatio R ^ 2 * Real.sqrt unitVolume)^2 /
        (ovLen ℓ R.root ^ 2 * 2)) := by
  let r := exposureAt R v k t
  let b := clockRatio R ^ 2 * Real.sqrt unitVolume
  let s := totalSignal R len ex tr v k t
  let q := scatter R len ex tr v k t
  have hw := ovLen_pos len.1 (tr.overlap _ R.mem)
  have hr : 0 < r := exposure_positive R v len ex tr k t
  have h : ovLen ℓ R.root ≤ s * (b * r^2) := by
    unfold b
    rw [mul_right_comm _ (Real.sqrt _),← mul_pow]
    exact root_capture R len ex tr v k t
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos (pow_pos hw 2) two_pos)]
  calc
    _ ≤ q * ((s * (b * r^2))^2 * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hw.le h 2) two_pos.le) (scatter_nonneg R len ex tr v k t)
    _ = r * ((r^3 * (q * s^2 * 2)) * b^2) := by ring
    _ ≤ _ := by
      unfold q s
      rw [scatter_exact]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (power_scale R v len ex tr k t t) (sq_nonneg b)) hr.le

theorem scatter_limit (history : ℕ → Thread) (times : ℕ → ℤ) :
    Tendsto (fun m => scatter R len ex tr (history m) m (times m)) atTop (𝓝 0) := by
  have h : Tendsto (fun m => exposureAt R (fun _ => false) m 0) atTop (𝓝[>] 0) :=
    radius_limit R len ex tr (past (fun _ => false) (0+1))
  have lim := (tendsto_nhdsWithin_iff.mp h).1.mul_const
    (densityCap R * (clockRatio R ^ 2 * Real.sqrt unitVolume)^2 / (ovLen ℓ R.root ^ 2 * 2))
  rw [zero_mul] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun m => scatter_nonneg R len ex tr (history m) m (times m)) fun m => ?_
  rw [show exposureAt R (fun _ => false) m 0 = exposureAt R (history m) m (times m) by
    rw [exposure_eq R _ len,exposure_eq R _ len]]
  exact scatter_bound R len ex tr (history m) m (times m)

def ray : EuclideanSpace ℂ (Option Slots) := WithLp.toLp 2 fun
  | none => -Complex.I
  | some a => Complex.I * ↑(signal R len ex tr v k t a / totalSignal R len ex tr v k t)

def rootUnit : EuclideanSpace ℂ (Option Slots) := WithLp.toLp 2 fun
  | none => -Complex.I
  | some _ => 0

theorem root_norm : ‖rootUnit R len ex tr k‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fintype.sum_option,rootUnit]

theorem ray_distance :
    ‖ray R len ex tr v k t - rootUnit R len ex tr k‖ =
      Real.sqrt (scatter R len ex tr v k t) := by
  rw [EuclideanSpace.norm_eq,scatter,Finset.sum_div,Fintype.sum_option]
  simp only [ray,rootUnit,PiLp.sub_apply,sub_self,norm_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,sub_zero,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow]

def baseScale := ‖constantMode R len ex tr k‖⁻¹ * totalSignal R len ex tr v k t

theorem baseScale_pos : 0 < baseScale R len ex tr v k t := by
  have nz : constantMode R len ex tr k ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun x : EuclideanSpace ℂ (Option Slots) => x none) h : (1:ℂ) = 0)
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr nz)) (total_pos R len ex tr v k t)

set_option maxHeartbeats 600000 in
theorem pulse_ray :
    orientation R v t k • (J vac).val =
      baseScale R len ex tr v k t • ray R len ex tr v k t := by
  have hs : (↑(totalSignal R len ex tr v k t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (total_pos R len ex tr v k t).ne'
  change orientation R v t k • Matrix.toEuclideanLin (M₀) Ω = _
  ext i : 1
  change (↑(orientation R v t k) : ℂ) * (((M₀) *ᵥ WithLp.ofLp Ω) i) =
    (↑(baseScale R len ex tr v k t) : ℂ) * (ray R len ex tr v k t i)
  rw [Matrix.mulVec,dotProduct,Fintype.sum_option]
  cases i <;> simp only [pulseMatrix,Ravel.LevelCarrier.Geometry.exchange,zero_mul,
    Finset.sum_const_zero,zero_add,add_zero,ground,constantMode,WithLp.ofLp_smul,
    Pi.smul_apply,WithLp.ofLp_toLp,Complex.real_smul,mul_one,ray,baseScale,
    Complex.ofReal_mul]
  · unfold totalSignal signal
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [signal,Complex.ofReal_div,Complex.ofReal_mul]
    field_simp


def aligned := orientation R v t k • responseVector R len ex tr v k t

theorem aligned_unit : ‖aligned R len ex tr v k t‖ = 1 := by
  rw [aligned,norm_smul,response_unit,mul_one,Real.norm_eq_abs,orientation_read R v len]
  split <;> simp

theorem ray_aligned :
    ray R len ex tr v k t = (pulseNorm R len ex tr v k t / baseScale R len ex tr v k t) •
      aligned R len ex tr v k t := by
  have p := (pulse_pos R len ex tr v k t).ne'
  have b := (baseScale_pos R len ex tr v k t).ne'
  rw [aligned,responseVector,insertionAt,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    Complex.coe_smul,smul_comm (orientation R v t k),pulse_ray,smul_smul,smul_smul]
  rw [mul_assoc,show pulseNorm R len ex tr v k t / baseScale R len ex tr v k t *
    (1 / pulseNorm R len ex tr v k t * baseScale R len ex tr v k t) = 1 by field_simp,one_smul]

theorem aligned_root :
    ‖aligned R len ex tr v k t - rootUnit R len ex tr k‖ ≤
      2 * Real.sqrt (scatter R len ex tr v k t) := by
  let a := aligned R len ex tr v k t
  let b := ray R len ex tr v k t
  let z := rootUnit R len ex tr k
  let c := pulseNorm R len ex tr v k t / baseScale R len ex tr v k t
  have cpos : 0 < c := div_pos (pulse_pos R len ex tr v k t) (baseScale_pos R len ex tr v k t)
  have e : b = c • a := ray_aligned R len ex tr v k t
  have ha : ‖a‖ = 1 := aligned_unit R len ex tr v k t
  have hz : ‖z‖ = 1 := root_norm R len ex tr k
  have hb : ‖b‖ = c := by rw [e,norm_smul,ha,mul_one,Real.norm_of_nonneg cpos.le]
  have h : ‖a - b‖ ≤ ‖b - z‖ := by
    calc
      ‖a - b‖ = ‖((1:ℝ) - c) • a‖ := by rw [sub_smul,one_smul,← e]
      _ = |‖b‖ - ‖z‖| := by rw [norm_smul,ha,mul_one,Real.norm_eq_abs,hb,hz,abs_sub_comm]
      _ ≤ _ := abs_norm_sub_norm_le b z
  rw [← ray_distance,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub a b z).trans (add_le_add_left h _)

theorem oriented_exact (u : ℤ) :
    orientation R v t k * orientation R v u k * mixed R len ex tr v k t u =
      1 - ‖aligned R len ex tr v k t - aligned R len ex tr v k u‖^2 / 2 := by
  have e := insertion_symmetric R len ex tr v k t 1 vac (insertionAt R len ex tr v k u 1 vac)
  have hm : mixed R len ex tr v k t u = (inner ℂ
      (responseVector R len ex tr v k t) (responseVector R len ex tr v k u)).re :=
    congrArg Complex.re e
  rw [hm,@norm_sub_sq ℂ,aligned_unit,aligned_unit]
  unfold aligned
  rw [← Complex.coe_smul (orientation R v t k),← Complex.coe_smul (orientation R v u k),
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,RCLike.re_to_complex]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem moving_limit (history : ℕ → Thread) (a b : ℕ → ℤ) :
    Tendsto (fun m => orientation R (history m) (a m) m * orientation R (history m) (b m) m *
      mixed R len ex tr (history m) m (a m) (b m)) atTop (𝓝 1) := by
  have side (f : ℕ → ℤ) :
      Tendsto (fun m => ‖aligned R len ex tr (history m) m (f m) - rootUnit R len ex tr m‖)
        atTop (𝓝 0) := by
    have h := ((scatter_limit R len ex tr history f).sqrt).const_mul 2
    rw [Real.sqrt_zero,mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => norm_nonneg _) (fun m => aligned_root R len ex tr _ _ _)
  have up := (side a).add (side b)
  rw [add_zero] at up
  have dist : Tendsto (fun m => ‖aligned R len ex tr (history m) m (a m) -
      aligned R len ex tr (history m) m (b m)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
      (fun _ => norm_nonneg _) fun m => ?_
    rw [norm_sub_rev (aligned R len ex tr (history m) m (b m)) (rootUnit R len ex tr m)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have result := (tendsto_const_nhds (x := (1:ℝ))).sub ((dist.pow 2).div_const 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero] at result
  exact result.congr (fun m => (oriented_exact R len ex tr _ _ _ _).symm)


def twoTime (u : ℤ) (a b : ℝ) :=
  (inner ℂ Ω ((insertionAt R len ex tr v k t a *
    insertionAt R len ex tr v k u b) vac).val).re

theorem twoTime_read (u : ℤ) (a b : ℝ) :
    twoTime R len ex tr v k t u a b = a * b * mixed R len ex tr v k t u := by
  have sc (i : ℤ) (c : ℝ) : insertionAt R len ex tr v k i c =
      (c : ℂ) • insertionAt R len ex tr v k i 1 := by
    rw [insertionAt,insertionAt,smul_smul,← Complex.ofReal_mul,mul_one_div]
  rw [twoTime,sc t a,sc u b,smul_mul_assoc,mul_smul_comm,smul_smul,
    LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right,
    ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

/-- Recenter the forward reading on its own interaction time, without
changing the underlying two-sided thread. -/
def atEvent (i : ℤ) := advance v (i - (k : ℤ))

def separatedTrace (u : ℤ) (G : YangMills.GaugeGroup) (r : ℝ) :=
  (∑ a, ∑ b, twoTime R len ex tr v k t u
    (channel R G (atEvent v k t) false r a b)
    (channel R G (atEvent v k u) true r a b)) / 2

theorem separated_exact (u : ℤ) (G : YangMills.GaugeGroup) {r : ℝ}
    (hr : 0 < r) (depth : depthAt R r = k) :
    separatedTrace R len ex tr v k t u G r =
      contraction R G v r *
        (orientation R v t k * orientation R v u k * mixed R len ex tr v k t u) := by
  have mark (i : ℤ) (s : Bool) : response R (atEvent v k i) s r =
      orientation R v i k / (Real.log (ovLen ℓ R.root) - Real.log r) := by
    rw [response_read R len ex tr _ _ hr,depth,orientation_read R _ len,orientation_read R v len]
    simp only [atEvent,advance,add_sub_cancel]
  rw [separatedTrace,contraction,div_mul_eq_mul_div,Finset.sum_mul]
  apply congrArg (· / (2:ℝ))
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [twoTime_read,channel,channel,channel,channel,mark,mark,
    response_read R len ex tr v false hr,response_read R len ex tr v true hr,
    ← sq,mul_pow,div_pow,orientation_unit R v len]
  simp only [div_eq_mul_inv,← inv_pow]
  ring


def overlapFactor (u : ℤ) :=
  orientation R v t k * orientation R v u k * mixed R len ex tr v k t u

theorem factor_cont (u : ℤ) : Continuous (fun v => overlapFactor R len ex tr v k t u) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have agree (i : ℤ) : ∀ᶠ v : Thread in 𝓝 w, ∀ m ∈ visits i k, v m = w m :=
    (eventually_all_finset _).mpr fun m _ =>
      ((continuous_apply m).tendsto w).eventually
        ((isOpen_discrete {w m}).mem_nhds (Set.mem_singleton _))
  apply tendsto_const_nhds.congr'
  filter_upwards [agree t,agree u] with v ht hu
  simp only [overlapFactor,mixed,insertionAt,pulseNorm,eventCurrent,
    input_agree R w len ex tr v t k ht,input_agree R w len ex tr v u k hu,
    orientation_read R v len,orientation_read R w len,(visit_eq w v t k ht).1,
    (visit_eq w v u k hu).1]

def overlapMean (w : X) (readout : X → Thread) (u : ℤ) :=
  ⨍ y in decoded seq hd j (record seq w k),
    overlapFactor R len ex tr (readout ((C).decode seq hd j rfl y)) k t u ∂(C).haar

theorem integrable_decode (p : X → ℝ) (hp : Continuous p) :
    Integrable (p ∘ (C).decode seq hd j rfl) (C).haar := by
  let : IsProbabilityMeasure ((C).symbolicLaw seq hd j rfl) :=
    Measure.isProbabilityMeasure_map ((C).decode_meas seq hd j rfl).aemeasurable
  exact ((C).decode_preserves seq hd j rfl).integrable_comp_of_integrable (g := p)
    (hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem average_squeeze {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (A : ℕ → Set Z) (f : ℕ → Z → ℝ) (live : ∀ m, μ (A m) ≠ 0)
    (hf : ∀ m, Integrable (f m) μ)
    (lim : ∀ p : ℕ → Z, Tendsto (fun m => f m (p m)) atTop (𝓝 1)) :
    Tendsto (fun m => ⨍ z in A m, f m z ∂μ) atTop (𝓝 1) := by
  choose lo _ lower using fun m => exists_le_setAverage (live m) (measure_ne_top _ _)
    (hf m).integrableOn
  choose hi _ upper using fun m => exists_setAverage_le (live m) (measure_ne_top _ _)
    (hf m).integrableOn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (lim lo) (lim hi) lower upper

theorem overlap_average (a b : ℕ → ℤ) (readout : ℕ → X → Thread)
    (hc : ∀ m, Continuous (readout m)) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    Tendsto (fun m => overlapMean seq hd j R len ex tr m (a m) w
                      (readout m) (b m)) atTop (𝓝 1) := by
  filter_upwards [past_live seq hd j] with y live
  let w := (C).decode seq hd j rfl y
  let U (m : ℕ) := decoded seq hd j (record seq w m)
  let p (m : ℕ) := (fun v => overlapFactor R len ex tr v m (a m) (b m)) ∘ readout m
  have hp (m : ℕ) : Continuous (p m) := (factor_cont R len ex tr m (a m) (b m)).comp (hc m)
  exact average_squeeze (C).haar U (fun m => p m ∘ (C).decode seq hd j rfl) live
    (fun m => integrable_decode seq hd j (p m) (hp m))
    (fun q => moving_limit R len ex tr (fun m => readout m ((C).decode seq hd j rfl (q m))) a b)


def movingTrace (G : YangMills.GaugeGroup) (w : X) (readout : ℕ → X → Thread)
    (a b : ℕ → ℤ) (r : ℝ) :=
  let m := depthAt R r
  ⨍ z in decoded seq hd j (record seq w m),
    separatedTrace R len ex tr (readout m ((C).decode seq hd j rfl z)) m (a m) (b m) G r ∂(C).haar

theorem moving_trace_exact (G : YangMills.GaugeGroup) (w : X) (readout : ℕ → X → Thread)
    (a b : ℕ → ℤ) {r : ℝ} (hr : 0 < r)
    (live : (C).haar (decoded seq hd j (record seq w (depthAt R r))) ≠ 0) :
    movingTrace seq hd j R len ex tr G w readout a b r =
      gaugeMean seq hd j R G w (readout 0) r *
        overlapMean seq hd j R len ex tr (depthAt R r) (a (depthAt R r)) w
          (readout (depthAt R r)) (b (depthAt R r)) := by
  let m := depthAt R r
  let U := decoded seq hd j (record seq w m)
  let c := contraction R G (readout 0 w) r
  have same (v : Thread) : contraction R G v r = c :=
    (contraction_exact R len ex tr G v hr).trans (contraction_exact R len ex tr G _ hr).symm
  have base : gaugeMean seq hd j R G w (readout 0) r = c := by
    refine Eq.trans (setAverage_congr_fun (decoded_meas seq hd j (record_open seq w m).measurableSet)
      (Eventually.of_forall fun _ _ => same _)) (setAverage_const live (measure_ne_top _ _) _)
  have eq (v : Thread) : separatedTrace R len ex tr v m (a m) (b m) G r =
      c * overlapFactor R len ex tr v m (a m) (b m) := by
    rw [separated_exact R len ex tr v m (a m) (b m) G hr rfl,same,overlapFactor]
  rw [base]
  let z (x : (C).GroupSpace) := readout m ((C).decode seq hd j rfl x)
  let f (x : (C).GroupSpace) := overlapFactor R len ex tr (z x) m (a m) (b m)
  have funEq : (fun x => separatedTrace R len ex tr (z x) m (a m) (b m) G r) =
      (fun x => c * f x) := funext fun x => eq (z x)
  change (⨍ x in U, separatedTrace R len ex tr (z x) m (a m) (b m) G r ∂(C).haar) =
    c * (⨍ x in U, f x ∂(C).haar)
  rw [funEq]
  rw [setAverage_eq,setAverage_eq,integral_const_mul,smul_eq_mul,smul_eq_mul,mul_left_comm]

include len ex tr in
theorem depth_limit : Tendsto (depthAt R) (𝓝[>] 0) atTop := by
  have hw := ovLen_pos len.1 (tr.overlap _ R.mem)
  have hb := Real.log_pos (one_lt_pow₀ ex R.positive.ne')
  have h : Tendsto (fun r : ℝ => ovLen ℓ R.root / r) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hw
  exact tendsto_nat_floor_atTop.comp ((Real.tendsto_log_atTop.comp h).atTop_div_const hb)

theorem moving_trace_limit (G : YangMills.GaugeGroup) (a b : ℕ → ℤ)
    (readout : ℕ → X → Thread) (hc : ∀ m, Continuous (readout m)) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    Tendsto (fun r => scale r * movingTrace seq hd j R len ex tr G w readout a b r)
                      (𝓝[>] (0:ℝ)) (𝓝 (3 * (Module.finrank ℝ G.lieAlgebra : ℝ) / Real.pi^4)) := by
  filter_upwards [past_live seq hd j,gauge_limit seq hd j R len ex tr G (readout 0),
    overlap_average seq hd j R len ex tr a b readout hc] with y live coeff gram
  have lim := coeff.mul (gram.comp (depth_limit R len ex tr))
  rw [mul_one] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [moving_trace_exact seq hd j R len ex tr G _ readout a b hr (live _),mul_assoc]
  rfl

theorem moving_nonfree (G : YangMills.GaugeGroup) (hg : G.IsSimple) (a b : ℕ → ℤ)
    (readout : ℕ → X → Thread) (hc : ∀ m, Continuous (readout m)) :
    ∀ᵐ y ∂(C).haar, let w := (C).decode seq hd j rfl y
                    ∀ terms, ¬ (fun r => (movingTrace seq hd j R len ex tr G w readout a b r : ℂ))
                      =ᶠ[𝓝[>] (0:ℝ)] YangMills.Hierarchy.wickProfile terms := by
  filter_upwards [moving_trace_limit seq hd j R len ex tr G a b readout hc] with y lim
  intro w terms
  apply Wick.excludes (Wick.amplitude_positive hg).ne' _ terms
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp lim).congr
  intro r
  rw [Function.comp_apply,Complex.ofReal_mul,Complex.real_smul]
  rfl


/-- Insert the original centered cells at distinct interaction times.
The law is unchanged and the two coefficients use one configuration. -/
def wilsonPulse (u : ℤ) {G : YangMills.GaugeGroup} {l : ℕ+}
    (μ : Measure (YangMills.Configuration G l)) (x y : YangMills.Site l) (z : ℝ) :=
  ∫ U, twoTime R len ex tr v k t u
    (orientation R v t k * (z * centeredCell μ x U))
    (orientation R v u k * (z * centeredCell μ y U)) ∂μ

theorem wilsonGram (u : ℤ) {G : YangMills.GaugeGroup} {l : ℕ+}
    (μ : Measure (YangMills.Configuration G l)) (x y : YangMills.Site l) (z : ℝ) :
    wilsonPulse R len ex tr v k t u μ x y z =
      (z^2 * cellPair μ x y) * overlapFactor R len ex tr v k t u := by
  rw [wilsonPulse,cellPair,← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [twoTime_read,overlapFactor]
  ring

theorem wilson_profile (u : ℤ) {G : YangMills.GaugeGroup}
    (W : YangMills.WilsonFamily G) (Z : ℕ → ℝ) (N p i : ℕ) :
    let L := W.period p * W.denominator N
    let μ := YangMills.wilsonLaw G L (W.beta N p) W.haar
    wilsonPulse R len ex tr v k t u μ (tsite L i) 0 (Z N) =
      cellMomentProfile W Z N p i * overlapFactor R len ex tr v k t u := by
  intro L μ
  have e : cellMomentProfile W Z N p i = Z N ^ 2 * cellPair μ (tsite L i) 0 :=
    congrArg Complex.re (cellMoment_pair W Z N p (tsite L i) 0)
  rw [wilsonGram,e]

theorem wilson_defect (u : ℤ) {G : YangMills.GaugeGroup} {l : ℕ+}
    (μ : Measure (YangMills.Configuration G l)) [IsProbabilityMeasure μ]
    (x y : YangMills.Site l) {r : ℝ} (hr : 0 < r) (depth : depthAt R r = k) :
    4 * (wilsonPulse R len ex tr v k t u μ x y 1 - separatedTrace R len ex tr v k t u G r) =
      (2 * (∑ a, ∑ b, ((cellSecond μ x y a b)^2 -
        channel R G v false r a b * channel R G v true r a b)) +
        ∑ a, ∑ b, cellFourthRemainder μ x y a b) * overlapFactor R len ex tr v k t u := by
  rw [wilsonGram,one_pow,one_mul,separated_exact R len ex tr v k t u G hr depth,
    ← cell_difference R G v r μ x y,overlapFactor,← sub_mul,mul_assoc 4]


/-- Both sides evaluated with the original coupling, mesh, sites and
normalization. The common signed vacuum factor multiplies all terms. -/
theorem profile_difference (u : ℤ) {G : YangMills.GaugeGroup}
    (W : YangMills.WilsonFamily G) (Z : ℕ → ℝ) (N p i : ℕ) {r : ℝ}
    (hr : 0 < r) (depth : depthAt R r = k) :
    let L := W.period p * W.denominator N
    let μ := YangMills.wilsonLaw G L (W.beta N p) W.haar
    let s := r^4 * Real.log r⁻¹ * Z N
    scale r * (wilsonPulse R len ex tr v k t u μ (tsite L i) 0 (Z N) -
        separatedTrace R len ex tr v k t u G r) =
      (3 * (Module.finrank ℝ G.lieAlgebra : ℝ) / Real.pi^4 +
        traceQuadraticError μ (tsite L i) 0 s + traceFourthError μ (tsite L i) 0 s -
        scale r * contraction R G v r) * overlapFactor R len ex tr v k t u := by
  intro L μ s
  have e : scale r * cellMomentProfile W Z N p i =
      3 * (Module.finrank ℝ G.lieAlgebra : ℝ) / Real.pi^4 +
        traceQuadraticError μ (tsite L i) 0 s + traceFourthError μ (tsite L i) 0 s :=
    cellMoment_coefficient W Z N p i r
  have pEq : wilsonPulse R len ex tr v k t u μ (tsite L i) 0 (Z N) =
      cellMomentProfile W Z N p i * overlapFactor R len ex tr v k t u :=
    wilson_profile R len ex tr v k t u W Z N p i
  rw [pEq,separated_exact R len ex tr v k t u G hr depth,← e,overlapFactor,
    ← sub_mul,← mul_assoc (scale r),mul_sub]

end
end Past
end NativePisotInterface.Singular
#print axioms NativePisotInterface.Singular.Past.unit_pair
#print axioms NativePisotInterface.Singular.Past.vacuum_statistics
#print axioms NativePisotInterface.Singular.Past.wilson_read
#print axioms NativePisotInterface.Singular.Past.mixed_exact
#print axioms NativePisotInterface.Singular.Past.normalized_W3
#print axioms NativePisotInterface.Singular.Past.mixed_history
#print axioms NativePisotInterface.Singular.Past.moving_limit
#print axioms NativePisotInterface.Singular.Past.separated_exact
#print axioms NativePisotInterface.Singular.Past.overlap_average
#print axioms NativePisotInterface.Singular.Past.moving_trace_limit
#print axioms NativePisotInterface.Singular.Past.moving_nonfree
#print axioms NativePisotInterface.Singular.Past.wilson_profile
#print axioms NativePisotInterface.Singular.Past.wilson_defect
#print axioms NativePisotInterface.Singular.Past.profile_difference
