import Foundations.Substitutions.WilsonTick.RavelCloverSpectralLimit
import Foundations.Substitutions.WilsonTick.RavelWilsonSpectralLimit

/-! # Identification of the full measure from the integer-time reads
One positive time shift makes the measure finite. The compact coordinate
exp(-E) then permits the same moment argument as for the finite transfer.
Undo both changes only after identifying the entire measure.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace CloverSplit
variable {ρ τ : Measure ℝ}

private def weight (E : ℝ) := ENNReal.ofReal (Real.exp (-E))
private theorem wm : Measurable weight := by unfold weight; fun_prop

private def coord (E : ℝ) : Sym1 :=
  ⟨Real.exp (-max E 0), (by linarith [Real.exp_pos (-max E 0)]),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private theorem cm : Measurable coord := by
  exact (show Continuous (fun E : ℝ => Real.exp (-max E 0)) by fun_prop).subtype_mk _ |>.measurable

private def compact (ρ : Measure ℝ) := (ρ.withDensity weight).map coord

private theorem finite (hc : HasEnergyCutoffs ρ) : IsFiniteMeasure (compact ρ) := by
  have : IsFiniteMeasure (ρ.withDensity weight) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simpa only [weight,neg_mul,one_mul] using hc 1 zero_lt_one
  exact Measure.isFiniteMeasure_map _ _

private theorem pos (hn : ρ (Iio 0) = 0) : ∀ᵐ E ∂ρ, 0 ≤ E := by
  rw [ae_iff]
  simpa only [not_le] using! hn

private theorem moments (hn : ρ (Iio 0) = 0) (n : ℕ) :
    (∫ x, (x:ℝ)^n ∂compact ρ) = energyRead ρ ((n:ℝ)+1) := by
  have h : Continuous (fun x : Sym1 => (x:ℝ)^n) := continuous_subtype_val.pow _
  rw [compact,integral_map cm.aemeasurable h.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul wm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [pos hn] with E he
  simp only [weight,coord,max_eq_left he,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    smul_eq_mul,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

private theorem recover (hn : ρ (Iio 0) = 0) :
    ((compact ρ).map (fun x : Sym1 => -Real.log (x:ℝ))).withDensity
      (fun E => (weight E)⁻¹) = ρ := by
  have m : Measurable (fun x : Sym1 => -Real.log (x:ℝ)) := by fun_prop
  have e : ((fun x : Sym1 => -Real.log (x:ℝ)) ∘ coord) =ᵐ[ρ.withDensity weight] id := by
    filter_upwards [(withDensity_absolutelyContinuous ρ weight).ae_le (pos hn)] with E h
    simp [coord,max_eq_left h]
  rw [compact,Measure.map_map m cm,Measure.map_congr e,Measure.map_id]
  exact withDensity_inv_same wm (Eventually.of_forall fun E =>
    (ENNReal.ofReal_pos.mpr (Real.exp_pos (-E))).ne')
    (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)

theorem energy_ext (hr : HasEnergyCutoffs ρ) (ht : HasEnergyCutoffs τ)
    (hρ : ρ (Iio 0) = 0) (hτ : τ (Iio 0) = 0)
    (eq : ∀ n : ℕ, energyRead ρ ((n:ℝ)+1) = energyRead τ ((n:ℝ)+1)) : ρ = τ := by
  have := finite hr
  have := finite ht
  have e : compact ρ = compact τ := measure_eq_of_moments fun n =>
    (moments hρ n).trans ((eq n).trans (moments hτ n).symm)
  exact (recover hρ).symm.trans (by rw [e]; exact recover hτ)


variable {g : YangMills.GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : Bool → ℕ → ℝ → ℝ} {G : Bool → ℝ → ℝ}

theorem diagonal (L : Joint g slope m o F G) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ n : ℕ,
      Tendsto (fun i => ravelTraceSample g slope (traceNormalization g slope)
        (m (j i)) (o (i+2)) ((n:ℝ)+1)) atTop (𝓝 (G true ((n:ℝ)+1) + G false ((n:ℝ)+1))) := by
  let X (i k n : ℕ) := ravelTraceSample g slope (traceNormalization g slope)
    (m k) (o (i+2)) ((n:ℝ)+1)
  let Y (i n : ℕ) := F true (o (i+2)) ((n:ℝ)+1) + F false (o (i+2)) ((n:ℝ)+1)
  have pick (i : ℕ) : ∃ k ≥ i, ∀ n ∈ Finset.range (i+1),
      dist (X i k n) (Y i n) < ((i:ℝ)+1)⁻¹ := by
    have good : ∀ᶠ k in atTop, ∀ n ∈ Finset.range (i+1),
        dist (X i k n) (Y i n) < ((i:ℝ)+1)⁻¹ := by
      apply (eventually_all_finset _).mpr
      intro n hn
      have lt : n < o (i+2) := by
        have hh : i+2 ≤ o (i+2) := L.volumeMono.id_le (i+2)
        rw [Finset.mem_range] at hn
        omega
      have pos : 0 < (n:ℝ)+1 := by positivity
      have mem : (n:ℝ)+1 ∈ timeRange (o (i+2)) :=
        ⟨pos,add_lt_add_left (by exact_mod_cast lt) _⟩
      have t : Tendsto (fun k => X i k n) atTop (𝓝 (Y i n)) :=
        mesh_total L _ _ mem _ ((oddScale_tendsto pos.le).comp L.meshMono.tendsto_atTop)
      exact Metric.tendsto_nhds.mp t _ (by positivity)
    exact ((eventually_ge_atTop i).and good).exists
  choose j hj he using pick
  refine ⟨j,tendsto_atTop_mono hj tendsto_id,fun n => ?_⟩
  have seq := show Tendsto (fun i : ℕ => i+2) atTop atTop from tendsto_atTop_mono (fun i : ℕ => Nat.le_add_right i 2) tendsto_id
  have hy := ((L.volume true ((n:ℝ)+1) (by positivity)).add
    (L.volume false ((n:ℝ)+1) (by positivity))).comp seq
  have inv : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [eventually_ge_atTop n,inv.eventually (gt_mem_nhds (half_pos hp)),
      Metric.tendsto_nhds.mp hy _ (half_pos hp)] with i hi h1 h2
  exact lt_of_le_of_lt (dist_triangle _ (Y i n) _)
    ((add_lt_add ((he i n (Finset.mem_range.mpr (by omega))).trans h1) h2).trans_eq (add_halves ε))

open CompactlySupported in
/-- The sum is obtained from the actual finite spectral laws. Once identified,
the result holds at every positive time and for arbitrary moving addresses. -/
theorem finite_law_limit (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (hr : Represents (G true) ρ) (ht : Represents (G false) τ) :
    ∃ j v : ℕ → ℕ, Tendsto j atTop atTop ∧ StrictMono v ∧
      let N := m ∘ j
      let p := fun i => o (v i + 2)
      let Z := traceNormalization g slope
      (∀ f : C_c(ℝ, ℝ), Tendsto (fun i => ∫ E, f E ∂traceEnergyMeasure
        (spectralLaw g hs.le Z (N i) (p i))) atTop (𝓝 (∫ E, f E ∂(ρ+τ)))) ∧
      (∀ t : ℝ, 0 < t → ∀ n : ℕ → ℕ,
        Tendsto (fun i => wilsonTime (N i) (n i)) atTop (𝓝 t) →
        Tendsto (fun i => Z (N i)^2 * ravelTwoPoint g slope (N i) (p i) (n i))
          atTop (𝓝 (energyRead (ρ+τ) t))) := by
  obtain ⟨j,hj,dia⟩ := diagonal L
  have hN := L.meshMono.tendsto_atTop.comp hj
  have hp := L.volumeMono.tendsto_atTop.comp
    (show Tendsto (fun i : ℕ => i+2) atTop atTop from tendsto_atTop_mono (fun i : ℕ => Nat.le_add_right i 2) tendsto_id)
  obtain ⟨v,hv,σ,_,hn,hc,weak,read⟩ := wilson_spectral_limit hN hp hg hs
  obtain ⟨cut,zero,_,total,_⟩ := split_total hg hs L hr ht
  have eq : σ = ρ+τ := by
    apply energy_ext hc cut hn zero
    intro n
    let t := (n:ℝ)+1
    have h : 0 < t := by unfold t; positivity
    let k := fun i => 2*oddScale t (m (j (v i)))+1
    have times : Tendsto (fun i => wilsonTime (m (j (v i))) (k i)) atTop (𝓝 t) := by
      simp only [wilsonTime,k,← div_eq_mul_inv]
      exact (oddScale_tendsto h.le).comp (hN.comp hv.tendsto_atTop)
    rw [total _ h]
    have hA := (dia n).comp hv.tendsto_atTop
    simp only [Function.comp_def,ravelTraceSample] at hA
    have hB := read _ h k times
    simp only [Function.comp_def,k,t] at hB
    exact tendsto_nhds_unique hB hA
  subst σ
  exact ⟨j ∘ v,v,hj.comp hv.tendsto_atTop,hv,weak,read⟩

end CloverSplit
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.finite_law_limit
