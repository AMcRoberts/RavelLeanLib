import research.WilsonMesh
import research.CausalCylinderMixedAxis
import research.CausalCylinderEnergyCensus

/-! Recover the two energy measures on a shared sequence of meshes.
The scalar section at precision i supplies the UV weight. Both the
stationary and the displaced rows use the original Wilson grid indices. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces Scalar Scalar.Betti Scalar.ArithmeticDiagram PointCounts
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime SpaceTime LocalHull
open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical InnerProductSpace
noncomputable section

/-- The odd track indices 4n+1 have paired time 4(n+1). -/
theorem four_time (n : ℕ) :
    (times (4*n+1)).val + (times (4*n+1)).val = 4 * ((n:ℝ)+1) := by
  rw [times,if_neg (by omega),show (4*n+1)/2 = 2*n by omega]
  change (↑(2*n:ℕ) + 1 + 1 : ℝ) + _ = _
  unfold integers
  push_cast
  ring

def energySample (ρ : Measure ℝ) (n : ℕ) := energyRead ρ (4*((n:ℝ)+1))

/-- Rescale energy once, use the integer-time determination theorem,
then undo the invertible change of coordinate. -/
theorem four_ext {ρ τ : Measure ℝ} (r : HasEnergyCutoffs ρ) (t : HasEnergyCutoffs τ)
    (rn : ρ (Set.Iio 0) = 0) (tn : τ (Set.Iio 0) = 0)
    (eq : ∀ n, energySample ρ n = energySample τ n) : ρ = τ := by
  let f := fun E : ℝ => 4 * E
  have fm : Measurable f := measurable_const.mul measurable_id
  have coord (x E : ℝ) : -x * f E = -(4*x) * E := by unfold f; ring
  have cut {μ : Measure ℝ} (h : HasEnergyCutoffs μ) : HasEnergyCutoffs (μ.map f) := by
    intro x xp
    rw [lintegral_map (by fun_prop) fm]
    simp_rw [coord]
    exact h _ (mul_pos (by norm_num) xp)
  have nonneg {μ : Measure ℝ} (h : μ (Set.Iio 0) = 0) : μ.map f (Set.Iio 0) = 0 := by
    rw [Measure.map_apply fm measurableSet_Iio]
    have pre : f ⁻¹' Set.Iio 0 = Set.Iio 0 := by
      ext E
      change (4:ℝ)*E < 0 ↔ E < 0
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 4) :
        (4:ℝ)*E < 4*0 ↔ E < 0)
    rwa [pre]
  have value (μ : Measure ℝ) (n : ℕ) :
      energyRead (μ.map f) ((n:ℝ)+1) = energySample μ n := by
    rw [energyRead,integral_map fm.aemeasurable (by fun_prop)]
    simp_rw [coord]
    rfl
  have same := CloverSplit.energy_ext (cut r) (cut t) (nonneg rn) (nonneg tn)
    (fun n => (value ρ n).trans ((eq n).trans (value τ n).symm))
  have undo : (fun E : ℝ => E / 4) ∘ f = id := by
    funext E
    exact mul_div_cancel_left₀ E (by norm_num : (4:ℝ) ≠ 0)
  have back := congrArg (Measure.map (fun E : ℝ => E / 4)) same
  rwa [Measure.map_map (by fun_prop) fm,Measure.map_map (by fun_prop) fm,undo,
    Measure.map_id,Measure.map_id] at back

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    {K : Record (allWords (grid g s) A) W S row base rows}
    (B : Action (grid g s) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < s)

def pairOn (b : Thread (Fine.forgetGrid g s)) (m o : ℕ → ℕ) (i : ℕ)
    (u : Moves) (z : ℕ × ℕ) :=
  Fine.reflected g s b (scheduled ((grid g s).frame 0) i)
    (scheduled ((grid g s).frame u) i) (m z.2) (o z.1)

include hs in
theorem pair_on_grid (b : Thread (Fine.forgetGrid g s)) (i : ℕ) (u : Moves) :
    Tendsto (pairOn b m o i u) CloverSplit.nested
      (𝓝 ⟪LocalHull.placed B 0 i, LocalHull.placed B u i⟫_ℂ) := by
  refine (scheduled_limit hs B 0 u i i).congr fun z => ?_
  exact (Fine.reflected_exact g s hs b _ _ _ _).symm

/-- The two observations are made on exactly the same grids. The
difference is signed before either of the two orders is read. -/
def Samples (b : Thread (Fine.forgetGrid g s)) (m o : ℕ → ℕ)
    (kept lost : Measure ℝ) : Prop :=
  (HasEnergyCutoffs kept ∧ kept (Set.Iio 0) = 0) ∧
  (HasEnergyCutoffs lost ∧ lost (Set.Iio 0) = 0) ∧
  ∀ i : ℕ, ∃ d : ℕ → ℂ, ∃ e : ℕ → ℂ,
    (∀ n, Tendsto (pairOn b m o i (approach n)) CloverSplit.nested (𝓝 (d n)) ∧
      Tendsto (fun z => pairOn b m o i 0 z - pairOn b m o i (approach n) z)
        CloverSplit.nested (𝓝 (e n))) ∧
    Tendsto d atTop (𝓝 (energyRead kept ((times i).val + (times i).val) : ℂ)) ∧
    Tendsto e atTop (𝓝 (energyRead lost ((times i).val + (times i).val) : ℂ))

theorem samples_unique {b : Thread (Fine.forgetGrid g s)} {ρ τ ρ' τ' : Measure ℝ}
    (first : Samples b m o ρ τ) (second : Samples b m o ρ' τ') : (ρ,τ) = (ρ',τ') := by
  have same (n : ℕ) : energySample ρ n = energySample ρ' n ∧
      energySample τ n = energySample τ' n := by
    obtain ⟨d,e,rows,fd,fe⟩ := first.2.2 (4*n+1)
    obtain ⟨d',e',rows',sd,se⟩ := second.2.2 (4*n+1)
    have ed := funext fun k => tendsto_nhds_unique (rows k).1 (rows' k).1
    have ee := funext fun k => tendsto_nhds_unique (rows k).2 (rows' k).2
    rw [ed,four_time] at fd
    rw [ee,four_time] at fe
    rw [four_time] at sd se
    exact ⟨Complex.ofReal_injective (tendsto_nhds_unique fd sd),
      Complex.ofReal_injective (tendsto_nhds_unique fe se)⟩
  exact Prod.ext (four_ext first.1.1 second.1.1 first.1.2 second.1.2 (fun n => (same n).1))
    (four_ext first.2.1.1 second.2.1.1 first.2.1.2 second.2.1.2 (fun n => (same n).2))

local notation "retained" => Tangent.visible B Q hg hs + Tangent.fixed B Q hg hs
local notation "omitted" => Tangent.hidden B Q hg hs

theorem native_samples (b : Thread (Fine.forgetGrid g s)) :
    Samples b m o (retained) (omitted) := by
  have sub : retained ≤ S.spectrum := by
    rw [← Tangent.partition B Q hg hs]
    exact Measure.le_add_right le_rfl
  have valid {μ : Measure ℝ} (le : μ ≤ S.spectrum) :
      HasEnergyCutoffs μ ∧ μ (Set.Iio 0) = 0 :=
    ⟨fun t ht => (lintegral_mono' le le_rfl).trans_lt (B.E.cut t ht),
      le_antisymm ((le _).trans_eq B.E.hn) bot_le⟩
  refine ⟨valid sub,valid (Tangent.hidden_le B Q hg hs),fun i => ?_⟩
  let time := (times i).val + (times i).val
  have tp : 0 < time := add_pos (times i).property (times i).property
  have split : energyRead (retained) time + energyRead (omitted) time = S.timeRead time := by
    have h := energyRead_integrable B.E.cut tp
    rw [← Tangent.partition B Q hg hs] at h
    rw [S.pair.spectral.2.2.2.2.1 time tp,← Tangent.partition B Q hg hs,energyRead,energyRead,
      energyRead,integral_add_measure (integrable_add_measure.mp h).1 (integrable_add_measure.mp h).2]
  let d := fun n => S.kernel (positions 0 (approach n) i i)
  let total := (S.timeRead time : ℂ)
  have limit : Tendsto d atTop (𝓝 (energyRead (retained) time : ℂ)) := by
    have h := observed_limit B Q hs i i
    rw [mixed_pair B Q hs hg] at h
    have e := add_right_cancel (split.trans (Source.clock_identity B Q hg hs tp).symm)
    rw [e]
    exact h
  refine ⟨d,fun n => total - d n,fun n => ?_,limit,?_⟩
  · have h := pair_on_grid B hs b i (approach n)
    rw [LocalHull.lattice B hs (generic_approach i i n)] at h
    have all := pair_on_grid B hs b i 0
    rw [orig B] at all
    exact ⟨h,all.sub h⟩
  · have dif : total - (energyRead (retained) time : ℂ) = (energyRead (omitted) time : ℂ) := by
      rw [sub_eq_iff_eq_add',← Complex.ofReal_add,split]
    rw [← dif]
    exact tendsto_const_nhds.sub limit

open UV.Recut (radius radius_positive)

variable {X : Surface.Variety} {M : Model X} {exc : Finset Place} (D : MarkedSection M exc)

/-- The readings on a fixed pair of schedules determine at most one
positive scale even when the representing measures are chosen afresh. -/
def scaleSet (b : Thread (Fine.forgetGrid g s)) (m o : ℕ → ℕ) : Set ℝ :=
  {c | 0 < c ∧ ∃ (μ ν : Measure ℝ), Samples b m o μ ν ∧
    UVRead (fun t => c^2 * energyRead (μ + ν) t) (CloverNative.target g)}

include hg in
theorem scale_unique (b : Thread (Fine.forgetGrid g s)) (m o : ℕ → ℕ) :
    (scaleSet b m o).Subsingleton := by
  rintro c ⟨cp,μ,ν,first,f⟩ d ⟨dp,μ',ν',second,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (samples_unique first second)
  unfold UVRead at f h
  have same : d^2 * CloverNative.target g = c^2 * CloverNative.target g := by
    apply tendsto_nhds_unique (f.const_mul (d^2))
    refine (h.const_mul (c^2)).congr fun t => ?_
    rw [mul_left_comm (c^2) (zoomWeight t),mul_left_comm (d^2) (zoomWeight t),
      mul_left_comm (c^2) (d^2)]
  have sq := mul_right_cancel₀ (Wick.amplitude_positive hg).ne' same
  exact (Real.sqrt_sq cp.le).symm.trans
    ((congrArg Real.sqrt sq.symm).trans (Real.sqrt_sq dp.le))

/-- The section's exact reciprocal-time reading accounts for both
components before summing at a changing reciprocal time. -/
def SplitRead (b : Thread (Fine.forgetGrid g s)) (m o : ℕ → ℕ)
    (ρ : Measure ℝ) (full projected : ℕ → ℝ) : Prop :=
  (∃! p : Measure ℝ × Measure ℝ, Samples b m o p.1 p.2) ∧
  (scaleSet b m o).Subsingleton ∧
  ∀ p : Measure ℝ × Measure ℝ, Samples b m o p.1 p.2 →
    p.1 + p.2 = ρ ∧
    ∀ i extra,
      D.uvWeight i extra * energyRead p.1 (radius i) = projected i ∧
      D.uvWeight i extra * energyRead p.2 (radius i) = full i - projected i

include B Q hg hs in
theorem split_read (b : Thread (Fine.forgetGrid g s)) :
    SplitRead D b m o S.spectrum (diagonal K.law) (LocalHull.price S) := by
  have real := native_samples B Q hg hs b
  have sum := Tangent.partition B Q hg hs
  refine ⟨⟨(retained,omitted),real,fun _ h => samples_unique h real⟩,
    scale_unique hg b m o,fun p hp => ?_⟩
  have eq : p = (retained,omitted) := samples_unique hp real
  subst p
  refine ⟨sum,?_⟩
  intro i extra
  have tp := radius_positive i
  have int := energyRead_integrable B.E.cut tp
  rw [← sum] at int
  have total : energyRead (retained) (radius i) + energyRead (omitted) (radius i) =
      S.timeRead (radius i) := by
    rw [S.pair.spectral.2.2.2.2.1 _ tp,← sum,energyRead,energyRead,energyRead,
      integral_add_measure (integrable_add_measure.mp int).1 (integrable_add_measure.mp int).2]
  have kept : energyRead (retained) (radius i) = limitPair S i :=
    (add_right_cancel (total.trans (Source.clock_identity B Q hg hs tp).symm)).trans
      (physical_pair B Q hs hg i).symm
  rw [D.uv_weight,exact_diagonal K,LocalHull.price,← total,mul_add,kept,add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

include B Q hg hs in
/-- Across all representations of the two measures the admissible
calibrations agree with the row used by the joint consumer. -/
theorem scales_from_history (b : Thread (Fine.forgetGrid g s)) :
    scaleSet b m o = {c | S.Calibrated c} := by
  have nativePair := native_samples B Q hg hs b
  have law (c : ℝ) :
      UVRead (fun t => c^2 * energyRead S.spectrum t) (CloverNative.target g) ↔
        UVRead (fun t => c^2 * S.timeRead t) (CloverNative.target g) := by
    unfold UVRead
    apply tendsto_congr'
    filter_upwards [self_mem_nhdsWithin] with t tp
    rw [S.pair.spectral.2.2.2.2.1 t tp]
  ext c
  constructor
  · rintro ⟨cp,μ,ν,test,hit⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (samples_unique test nativePair)
    rw [Tangent.partition B Q hg hs] at hit
    exact ⟨cp,(law c).mp hit⟩
  · intro h
    refine ⟨h.1,retained,omitted,nativePair,?_⟩
    rw [Tangent.partition B Q hg hs]
    exact (law c).mpr h.2
end
end Foundations.Logic.Survival.ExactWilson.Modular
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.four_ext
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.split_read
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.scales_from_history
