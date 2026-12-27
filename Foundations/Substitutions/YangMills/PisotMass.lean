import Foundations.Substitutions.Evolution.PisotChart
import Foundations.Substitutions.Model.NativeTileField
import Foundations.Substitutions.Dynamics.IntrinsicTiling
import Foundations.Substitutions.YangMills.SpectralFromDecay

/-! The native Pisot mass, with all eigenvalue multiplicities retained.
The probability law is on the physical mass coordinate. -/

namespace Foundations.Substitutions.YangMills
open MeasureTheory Set Model Model.PisotMassGap NativeMass
open scoped ENNReal
noncomputable section

variable {L V : Type*} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC]

def masses (j : C.NC) : ℝ :=
  (neutral_positive_semidefinite C.system.beta (fun i : C.NC => C.mass i.val)
    C.ncCountMatrix).isHermitian.eigenvalues j / speedSquared C

def countingLaw : Measure ℝ := NativeMassMeasure.atomic (masses C) (fun _ => 1)

def massProbability : ProbabilityMeasure ℝ :=
  ⟨(countingLaw C univ)⁻¹ • countingLaw C, by
    have total : countingLaw C univ = (Fintype.card C.NC : ℝ≥0∞) := by
      rw [countingLaw,NativeMassMeasure.atomic_total,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,mul_one]
    have ne : countingLaw C univ ≠ 0 := total ▸ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    have fin : countingLaw C univ ≠ ⊤ := NativeMassMeasure.atomic_finite _ _ fun _ => ENNReal.one_ne_top
    exact ⟨by rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel ne fin]⟩⟩

theorem mass_minimum :
    (∀ i, massGap C ≤ masses C i) ∧ ∃ j, masses C j = massGap C := by
  let e := (neutral_positive_semidefinite C.system.beta (fun i : C.NC => C.mass i.val)
    C.ncCountMatrix).isHermitian.eigenvalues
  obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  have low (i : C.NC) : C.neutralGroundEnergy ≤ e i := Finset.inf'_le e (Finset.mem_univ i)
  have eq : masses C j = massGap C :=
    congrArg (fun y : ℝ => y / speedSquared C)
      (le_antisymm (Finset.le_inf' Finset.univ_nonempty e (fun i hi => least i hi)) (low j))
  have nn : 0 ≤ speedSquared C := (velocity_gram C).eigenvalues_nonneg j |>.trans
    (Finset.le_sup' _ (Finset.mem_univ j))
  exact ⟨fun i => div_le_div_of_nonneg_right (low i) nn,j,eq⟩

theorem mass_support :
    (massProbability C : Measure ℝ) (Iio (massGap C)) = 0 ∧
    0 < (massProbability C : Measure ℝ) {massGap C} := by
  obtain ⟨low,j,eq⟩ := mass_minimum C
  have zero : countingLaw C (Iio (massGap C)) = 0 :=
    NativeMassMeasure.atomic_below_zero _ _ _ low
  have pos : 1 ≤ countingLaw C {masses C j} :=
    NativeMassMeasure.atomic_at_least_weight (masses C) (fun _ => 1) j
  rw [eq] at pos
  have fin : countingLaw C univ ≠ ⊤ := NativeMassMeasure.atomic_finite _ _ fun _ => ENNReal.one_ne_top
  change ((countingLaw C univ)⁻¹ • countingLaw C : Measure ℝ) _ = 0 ∧
    0 < ((countingLaw C univ)⁻¹ • countingLaw C : Measure ℝ) _
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,zero,mul_zero]
  exact ⟨rfl,pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_pos.mpr fin).ne' (zero_lt_one.trans_le pos).ne')⟩

theorem sharp_gap :
    IsGreatest {d : ℝ | (massProbability C : Measure ℝ) (Iio d) = 0} (massGap C) := by
  refine ⟨(mass_support C).1,fun d hd => le_of_not_gt fun lt => ?_⟩
  exact (mass_support C).2.ne' (measure_mono_null (singleton_subset_iff.mpr lt) hd)

/-- Sharp vanishing of the mass spectral projections on all states. -/
theorem spectral_cut (d : ℝ) :
    (∀ f : Lp ℂ 2 (massProbability C : Measure ℝ),
      ∀ᵐ m ∂(massProbability C : Measure ℝ), m < d → f m = 0) ↔ d ≤ massGap C := by
  let μ : Measure ℝ := massProbability C
  constructor
  · intro all
    apply (sharp_gap C).2
    have one := all (Lp.const 2 μ (1:ℂ))
    have empty : ∀ᵐ m ∂μ, ¬ m < d := by
      filter_upwards [one,Lp.coeFn_const 2 μ (1:ℂ)] with m h e
      exact fun lt => one_ne_zero (e.symm.trans (h lt))
    rw [ae_iff] at empty
    simp only [not_not] at empty
    exact empty
  · intro le f
    have empty : μ (Iio d) = 0 := measure_mono_null (Iio_subset_Iio le) (mass_support C).1
    apply ae_iff.mpr
    exact measure_mono_null (fun _ h => (Classical.not_imp.mp h).1) empty

/-- The sharp rate uses physical masses and retains every eigenspace. -/
theorem laplace_rate :
    IsGreatest {d : ℝ | ∀ w : C.NC → ℝ, (∀ j, 0 ≤ w j) → ∀ t : ℝ, 0 ≤ t →
      (∑ j, w j * Real.exp (-t * masses C j)) ≤
        (∑ j, w j) * Real.exp (-t * d)} (massGap C) := by
  obtain ⟨low,j,eq⟩ := mass_minimum C
  refine ⟨fun w hw t ht => NativeMassMeasure.finite_laplace_bound _ _ _ _
    (low) hw ht,?_⟩
  intro d hd
  have a := hd (fun k => if k = j then 1 else 0)
    (fun k => by split <;> first | exact zero_le_one | exact le_rfl) 1 zero_le_one
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,neg_one_mul,eq,Real.exp_le_exp,neg_le_neg_iff] at a
  exact a


/-- The spectral projection of multiplication by the native mass coordinate
onto the open lower interval. -/
def lowerProjection (μ : Measure ℝ) (d : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let restrict (f : Lp ℂ 2 μ) :=
    ((Lp.memLp f).indicator (measurableSet_Iio (a := d))).toLp ((Iio d).indicator f)
  have read (f : Lp ℂ 2 μ) : ⇑(restrict f) =ᵐ[μ] (Iio d).indicator f :=
    MemLp.coeFn_toLp _
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := restrict
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [read (f+g),read f,read g,Lp.coeFn_add f g,
          Lp.coeFn_add (restrict f) (restrict g)] with m a b c e h
        rw [a,h,Pi.add_apply,b,c]
        by_cases hm : m ∈ Iio d
        · rw [indicator_of_mem hm,indicator_of_mem hm,indicator_of_mem hm,e,Pi.add_apply]
        · rw [indicator_of_notMem hm,indicator_of_notMem hm,indicator_of_notMem hm,add_zero]
      map_smul' := by
        intro z f
        apply Lp.ext
        filter_upwards [read (z • f),read f,Lp.coeFn_smul z f,
          Lp.coeFn_smul z (restrict f)] with m a b c h
        change restrict (z • f) m = (z • restrict f : Lp ℂ 2 μ) m
        rw [a,h,Pi.smul_apply,b]
        by_cases hm : m ∈ Iio d
        · rw [indicator_of_mem hm,indicator_of_mem hm,c,Pi.smul_apply]
        · rw [indicator_of_notMem hm,indicator_of_notMem hm,smul_zero] }
  refine L.mkContinuous 1 (fun f => ?_)
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [read f] with m h
  change ‖restrict f m‖ ≤ _
  rw [h]
  exact norm_indicator_le_norm_self _ _

theorem lowerProjection_ae (μ : Measure ℝ) (d : ℝ) (f : Lp ℂ 2 μ) :
    ⇑(lowerProjection μ d f) =ᵐ[μ] (Iio d).indicator f := by
  change ⇑(((Lp.memLp f).indicator (measurableSet_Iio (a := d))).toLp _) =ᵐ[μ] _
  exact MemLp.coeFn_toLp _

theorem projection_gap (d : ℝ) :
    lowerProjection (massProbability C : Measure ℝ) d = 0 ↔ d ≤ massGap C := by
  let μ : Measure ℝ := massProbability C
  have read := lowerProjection_ae μ d
  rw [← spectral_cut]
  constructor
  · intro h f
    have eq := read f
    change lowerProjection μ d = 0 at h
    rw [h,zero_apply] at eq
    filter_upwards [eq,Lp.coeFn_zero ℂ 2 μ] with m a b lt
    rw [indicator_of_mem (show m ∈ Iio d from lt)] at a
    exact a.symm.trans b
  · intro h
    apply ContinuousLinearMap.ext
    intro f
    rw [zero_apply]
    apply Lp.ext
    filter_upwards [read f,h f,Lp.coeFn_zero ℂ 2 μ] with m a b c
    rw [a,c]
    by_cases hm : m ∈ Iio d
    · exact (indicator_of_mem hm _).trans (b hm)
    · exact indicator_of_notMem hm _

open Filter Topology

/-- The project continuum theorem receives the native mass itself.
Weights and step times may change along the chosen refinement. -/
theorem native_continuum_gap (w : ℕ → C.NC → ℝ) (hw : ∀ k i, 0 ≤ w k i)
    {steps : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ steps k) {t a b : ℝ}
    (time : Tendsto steps atTop (𝓝 t))
    (initial : Tendsto (fun k => ∑ i, w k i) atTop (𝓝 a))
    (final : Tendsto (fun k => ∑ i, w k i * Real.exp (-steps k * masses C i))
      atTop (𝓝 b)) :
    b ≤ Real.exp (-massGap C * t) * a := by
  apply continuum_gap time initial final
  intro k
  rw [mul_comm (Real.exp _),neg_mul,← mul_neg,mul_comm (massGap C)]
  exact (laplace_rate C).1 _ (hw k) _ (nonneg k)

open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling
open Foundations.Substitutions.Geometry.PhysicalWordRealization CompactOriginalPhysicalSource

theorem invariant_probability {n : ℕ} {σ : Subst n} {ℓ : Fin n → ℝ}
    (law : InvariantFlow σ ℓ) :
    ∃ ν : ProbabilityMeasure (PhysicalTiling σ.img ℓ),
      ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) (ν : Measure _) (ν : Measure _) := by
  obtain ⟨μ,hμ,inv⟩ := law
  exact ⟨⟨μ,hμ⟩,inv⟩

/-- The invariant law and the sharp spectral cut use the same substitution,
lengths and complete packet. The normalized mass law coerces to a measure
without changing the bottom of its support. -/
theorem pisot_measure_and_gap_with {n : ℕ} {σ : Subst n} (size : 2 ≤ n)
    (hσ : σ.InvertiblePisot) (property : (Fin n → ℝ) → Prop)
    (establish : ∀ β ℓ, IsPisotPoly σ.mat.charpoly β → σ.LengthVec β ℓ → property ℓ) :
    ∃ (β : ℝ) (ℓ : Fin n → ℝ) (one_le : 1 ≤ β)
      (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
      (len : σ.LengthVec β ℓ),
      letI := nodeFintype finite
      letI := Classical.decEq (Node σ β ℓ)
      let B := packet one_le finite len
      ∃ (_ : Nonempty B.NC) (ν : ProbabilityMeasure (PhysicalTiling σ.img ℓ)),
        property ℓ ∧ (∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) (ν : Measure _) (ν : Measure _)) ∧
        0 < massGap B ∧
        0 < (massProbability B : Measure ℝ) {massGap B} ∧
        IsGreatest {d : ℝ | (massProbability B : Measure ℝ) (Iio d) = 0} (massGap B) ∧
        (∀ d : ℝ, lowerProjection (massProbability B : Measure ℝ) d = 0 ↔ d ≤ massGap B) ∧
        ∀ d : ℝ, (∀ f : Lp ℂ 2 (massProbability B : Measure ℝ),
          ∀ᵐ m ∂(massProbability B : Measure ℝ), m < d → f m = 0) ↔ d ≤ massGap B := by
  obtain ⟨det,β,pisot⟩ := hσ
  obtain ⟨ℓ,len⟩ := Resolution.exists_lengthVec det pisot
  have fin := OverlapCoincidence.realized_finite pisot len
  have hb := pisot.2.1.le
  have hσ : σ.InvertiblePisot := ⟨det,β,pisot⟩
  obtain ⟨ne,pos⟩ := massGap_pos hb fin len (σ.invertiblePisot_isPrimitive hσ)
    (σ.lam_injective_of_invertiblePisot hσ pisot len)
    (PisotSpec.SplitSlow.no_real_trap_of_det_ne_zero pisot len det) size
  let := nodeFintype fin
  let := Classical.decEq (Node σ β ℓ)
  let B := packet hb fin len
  have ex := len.one_lt_of_isPrimitive (σ.invertiblePisot_isPrimitive hσ) size
  let a : Fin n := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) size⟩
  have flow : InvariantFlow σ ℓ := (SpectralBridge.PisotSpectrum.invariant_exists_iff len).mp
    ((SpectralBridge.PisotSpectrum.tiling_nonempty_iff len a).mpr ex)
  obtain ⟨ν,inv⟩ := invariant_probability flow
  exact ⟨β,ℓ,hb,fin,len,ne,ν,establish β ℓ pisot len,inv,pos,(mass_support B).2,sharp_gap B,projection_gap B,spectral_cut B⟩

/-- The invariant law and the sharp spectral cut use the same substitution,
lengths and complete packet. The normalized mass law coerces to a measure
without changing the bottom of its support. -/
theorem pisot_measure_and_gap {n : ℕ} {σ : Subst n} (size : 2 ≤ n)
    (hσ : σ.InvertiblePisot) :
    ∃ (β : ℝ) (ℓ : Fin n → ℝ) (one_le : 1 ≤ β)
      (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
      (len : σ.LengthVec β ℓ),
      letI := nodeFintype finite
      letI := Classical.decEq (Node σ β ℓ)
      let B := packet one_le finite len
      ∃ (_ : Nonempty B.NC) (ν : ProbabilityMeasure (PhysicalTiling σ.img ℓ)),
        (∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) (ν : Measure _) (ν : Measure _)) ∧
        0 < massGap B ∧
        0 < (massProbability B : Measure ℝ) {massGap B} ∧
        IsGreatest {d : ℝ | (massProbability B : Measure ℝ) (Iio d) = 0} (massGap B) ∧
        (∀ d : ℝ, lowerProjection (massProbability B : Measure ℝ) d = 0 ↔ d ≤ massGap B) ∧
        ∀ d : ℝ, (∀ f : Lp ℂ 2 (massProbability B : Measure ℝ),
          ∀ᵐ m ∂(massProbability B : Measure ℝ), m < d → f m = 0) ↔ d ≤ massGap B := by
  obtain ⟨β,ℓ,hb,fin,len,ne,ν,_,rest⟩ :=
    pisot_measure_and_gap_with size hσ (fun _ => True) (fun _ _ _ _ => True.intro)
  exact ⟨β,ℓ,hb,fin,len,ne,ν,rest⟩

/-- One length vector determines the CA chart, the physical flow and the
packet with sharp mass cutoff. No separate locality input is required. -/
theorem pisot_local_measure_and_gap {d : ℕ} {σ : Subst (d+1)} (size : 2 ≤ d+1)
    (hσ : σ.InvertiblePisot) :
    ∃ (β : ℝ) (ℓ : Fin (d+1) → ℝ) (one_le : 1 ≤ β)
      (finite : {o : Overlap (d+1) | σ.RealOverlap β ℓ o}.Finite)
      (len : σ.LengthVec β ℓ),
      letI := nodeFintype finite
      letI := Classical.decEq (Node σ β ℓ)
      let B := packet one_le finite len
      ∃ (_ : Nonempty B.NC) (ν : ProbabilityMeasure (PhysicalTiling σ.img ℓ)),
        Evolution.PisotLorentz.LocalMoments σ ℓ ∧
        (∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) (ν : Measure _) (ν : Measure _)) ∧
        0 < massGap B ∧
        0 < (massProbability B : Measure ℝ) {massGap B} ∧
        IsGreatest {d : ℝ | (massProbability B : Measure ℝ) (Iio d) = 0} (massGap B) ∧
        (∀ d : ℝ, lowerProjection (massProbability B : Measure ℝ) d = 0 ↔ d ≤ massGap B) ∧
        ∀ d : ℝ, (∀ f : Lp ℂ 2 (massProbability B : Measure ℝ),
          ∀ᵐ m ∂(massProbability B : Measure ℝ), m < d → f m = 0) ↔ d ≤ massGap B := by
  exact pisot_measure_and_gap_with size hσ (Evolution.PisotLorentz.LocalMoments σ)
    (fun _ _ pisot len => Evolution.PisotLorentz.local_moments pisot hσ.1 len)

end
end Foundations.Substitutions.YangMills

#print axioms Foundations.Substitutions.YangMills.mass_support
#print axioms Foundations.Substitutions.YangMills.sharp_gap
#print axioms Foundations.Substitutions.YangMills.laplace_rate
#print axioms Foundations.Substitutions.YangMills.projection_gap
#print axioms Foundations.Substitutions.YangMills.native_continuum_gap
#print axioms Foundations.Substitutions.YangMills.pisot_measure_and_gap

#print axioms Foundations.Substitutions.YangMills.pisot_local_measure_and_gap
