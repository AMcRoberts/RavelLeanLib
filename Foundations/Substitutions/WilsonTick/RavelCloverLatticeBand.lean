import Foundations.Substitutions.WilsonTick.RavelCloverLatticeSpectrum

/-! # Transfer spectrum in the native and escaping scale alternatives -/
namespace Foundations.Substitutions.WilsonTick.CloverSplit
open MeasureTheory Filter Set Topology YangMills
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ → ℕ}
  {ν : FiniteMeasure TraceEnergyCoordinate}

theorem lattice_le_original (hs : 0 < slope) (N p j : ℕ) (hj : j+1 ≤ N) :
    lattice g slope N p j ≤ (slope * Real.log ((N:ℝ)+2))^2 *
      ravelTwoPoint g slope N p (2*j+3) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have fit : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (by omega) (by omega)
  have h := corr_nonneg false W.haar (ravel_lattice_even (g := g) slope N p)
    (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs.le N p)
    (j := j+1) (by omega) (by omega)
  simp only [part,Bool.false_eq_true,if_false,show 2*(j+1)+1 = 2*j+3 by omega] at h
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (sq_nonneg _)

/-- At every fixed step the ratio of the two logarithms tends to one.
This gives the same power eight at all steps of the limiting measure. -/
theorem lattice_power (hs : 0 < slope) (bound : NativeTraceBound g slope) :
    ∃ B > 0, ∀ {N p : ℕ → ℕ} {ν : FiniteMeasure TraceEnergyCoordinate},
      LatticeLimit g slope N p ν → ∀ j : ℕ, ((2*j+3:ℕ):ℝ)^8 * moment ν j ≤ B := by
  obtain ⟨K,hK,b⟩ := bound
  refine ⟨slope^2*K,by positivity,?_⟩
  intro N p ν L j
  let D := fun i => (N i:ℝ)+2
  let n := ((2*j+3:ℕ):ℝ)
  have np : 0 < n := by unfold n; positivity
  have far : Tendsto D atTop atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).comp L.mesh
  have log := Real.tendsto_log_atTop.comp far
  have ratio := ((tendsto_const_nhds (x := Real.log n)).div_atTop log).const_sub 1
  rw [sub_zero] at ratio
  have h := ((ratio.pow 2).mul (L.reads j)).const_mul (n^8)
  rw [one_pow,one_mul] at h
  apply le_of_tendsto h
  filter_upwards [L.mesh.eventually b,L.mesh.eventually_ge_atTop (j+1),
    (far.const_mul_atTop radius_pos).eventually_ge_atTop n,far.eventually_gt_atTop 1]
      with i hi hj fit big
  have e := hi (p i) (j+1) (by omega)
  rw [show 2*(j+1)+1 = 2*j+3 by omega] at e
  have eq := e fit
  have dh : 1 < D i := big
  have pos := Real.log_pos dh
  have dn := zero_lt_one.trans dh
  have c := lattice_le_original (g := g) hs (N i) (p i) j hj
  change n^8 * ((1-Real.log n / Real.log (D i))^2 * lattice g slope (N i) (p i) j) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c (sq_nonneg _))
    (by positivity : 0 ≤ n^8)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left eq (sq_nonneg slope))
  change n^8 * ((1-Real.log n / Real.log (D i))^2 *
    ((slope*Real.log (D i))^2 * _)) = slope^2 * (n^8 * Real.log (D i/n)^2 * _)
  rw [Real.log_div dn.ne' np.ne']
  field_simp

private theorem moment_integrable (ν : FiniteMeasure TraceEnergyCoordinate) (j : ℕ) :
    Integrable (fun x : TraceEnergyCoordinate => (x:ℝ)^j) (ν : Measure TraceEnergyCoordinate) :=
  (show Continuous (fun x : TraceEnergyCoordinate => (x:ℝ)^j) from continuous_subtype_val.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The window of width 1/(2j) at the top transfer value is controlled by the j-th moment. -/
theorem near_one (ν : FiniteMeasure TraceEnergyCoordinate) (j : ℕ) :
    (ν : Measure TraceEnergyCoordinate).real {x | 2*(j:ℝ)*(1-(x:ℝ)) ≤ 1} ≤
      2 * moment ν j := by
  let S := {x : TraceEnergyCoordinate | 2*(j:ℝ)*(1-(x:ℝ)) ≤ 1}
  have hS : MeasurableSet S := by unfold S; measurability
  have low (x : TraceEnergyCoordinate) (hx : x ∈ S) : (1:ℝ)/2 ≤ (x:ℝ)^j := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ (x:ℝ)-1 by linarith [x.property.1]) j
    rw [show 1+((x:ℝ)-1) = x by ring] at h
    change 2*(j:ℝ)*(1-(x:ℝ)) ≤ 1 at hx
    linarith
  have hi := moment_integrable ν j
  have est := (setIntegral_ge_of_const_le hS (measure_ne_top _ _) low hi.integrableOn).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun x => pow_nonneg x.2.1 _))
  change (ν : Measure TraceEnergyCoordinate).real S ≤ 2*moment ν j
  rw [smul_eq_mul] at est
  unfold moment
  linarith


def interiorBand (δ : ℝ) (j : ℕ) : Set TraceEnergyCoordinate :=
  {x | δ ≤ (x:ℝ) ∧ 1 ≤ 2*(j:ℝ)*(1-(x:ℝ))}

theorem first_moment_budget (ν : FiniteMeasure TraceEnergyCoordinate) {δ : ℝ} (hd : 0 < δ)
    (j : ℕ) :
    moment ν 1 ≤ δ * moment ν 0 + 2 * moment ν j +
      (ν : Measure TraceEnergyCoordinate).real (interiorBand δ j) := by
  let μ := (ν : Measure TraceEnergyCoordinate)
  let S := interiorBand δ j
  have hS : MeasurableSet S := by unfold S interiorBand; measurability
  let f := fun x : TraceEnergyCoordinate => (x:ℝ)
  have step (x : TraceEnergyCoordinate) :
      f x ≤ δ + 2*(x:ℝ)^j + S.indicator (fun _ => (1:ℝ)) x := by
    have p := pow_nonneg x.property.1 j
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      unfold f
      linarith [x.property.2]
    rw [indicator_of_notMem hx,add_zero]
    unfold f
    by_cases low : δ ≤ (x:ℝ)
    · have miss : 2*(j:ℝ)*(1-(x:ℝ)) < 1 := lt_of_not_ge fun h => hx ⟨low,h⟩
      have h := one_add_mul_le_pow (show (-2:ℝ) ≤ (x:ℝ)-1 by linarith [x.property.1]) j
      rw [show 1+((x:ℝ)-1) = x by ring] at h
      linarith [x.property.2]
    linarith
  have i : Integrable f μ := by simpa only [pow_one] using moment_integrable ν 1
  have a := integrable_const (μ := μ) δ
  have b := (moment_integrable ν j).const_mul (2:ℝ)
  have c := (integrable_const (μ := μ) (1:ℝ)).indicator hS
  have est := integral_mono i ((a.add b).add c) step
  simp only [Pi.add_apply] at est
  have ab : Integrable (fun x : TraceEnergyCoordinate => δ + 2*(x:ℝ)^j) μ := a.add b
  rw [integral_add ab c,integral_add a b,integral_const_mul,
    integral_indicator hS, setIntegral_const, integral_const,smul_eq_mul,smul_eq_mul] at est
  simp only [moment,pow_one,pow_zero,integral_const,smul_eq_mul,mul_one]
  simpa only [μ,S,f,mul_one,mul_comm δ] using est

theorem interior_mass {K b B : ℝ} (hK : 0 < K) (hb : 0 < b) (hB : 0 < B) :
    ∃ δ > 0, ∃ j : ℕ, 0 < j ∧ ∀ ν : FiniteMeasure TraceEnergyCoordinate,
      moment ν 0 ≤ K → b ≤ moment ν 1 →
      (∀ i : ℕ, ((2*i+3:ℕ):ℝ)^8 * moment ν i ≤ B) →
      b/2 ≤ (ν : Measure TraceEnergyCoordinate).real (interiorBand δ j) := by
  let δ := b/(4*K)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (8*B/b)
  have jp : 0 < j := by exact_mod_cast (lt_trans (by positivity : 0 < 8*B/b) hj)
  refine ⟨δ,hd,j,jp,fun ν top seed bound => ?_⟩
  have h := first_moment_budget ν hd j
  have lo : δ*moment ν 0 ≤ b/4 :=
    (mul_le_mul_of_nonneg_left top hd.le).trans_eq (by unfold δ; field_simp)
  have pow : (j:ℝ) ≤ ((2*j+3:ℕ):ℝ)^8 := by
    apply le_trans (b := ((2*j+3:ℕ):ℝ))
    · exact_mod_cast (show j ≤ 2*j+3 by omega)
    · exact le_self_pow₀ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]) (by decide)
  have pay := (div_lt_iff₀ hb).mp (hj.trans_le pow)
  have high : 2 * moment ν j ≤ b/4 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2*j+3:ℕ):ℝ)^8)
    linarith [bound j]
  linarith


/-- If the original scale bound holds, the projected measure has a band
strictly inside the transfer interval, uniformly in the volume schedule. -/
def InteriorSpectrum (g : GaugeGroup) (slope : ℝ) : Prop :=
  ∃ b > 0, ∃ δ > 0, ∃ j : ℕ, 0 < j ∧ ∃ B > 0,
    ∀ (N p : ℕ → ℕ), Tendsto N atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : FiniteMeasure TraceEnergyCoordinate,
        LatticeLimit g slope (N ∘ φ) (p ∘ φ) ν ∧
        b ≤ (ν : Measure TraceEnergyCoordinate).real (interiorBand δ j) ∧
        ∀ i : ℕ, ((2*i+3:ℕ):ℝ)^8 * moment ν i ≤ B

theorem native_interior (hg : g.IsSimple) (hs : 0 < slope) (h : NativeTraceBound g slope) :
    InteriorSpectrum g slope := by
  obtain ⟨K,hK,b,hb,spec⟩ := lattice_spectrum hg hs
  obtain ⟨B,hB,law⟩ := lattice_power hs h
  obtain ⟨δ,hd,j,hj,paid⟩ := interior_mass hK hb hB
  refine ⟨b/2,half_pos hb,δ,hd,j,hj,B,hB,fun N p hN => ?_⟩
  obtain ⟨φ,hφ,ν,L,top,lo⟩ := spec N p hN
  have seed : b ≤ moment ν 1 := by simpa using (lo 0).1
  exact ⟨φ,hφ,ν,L,paid ν top seed (law L),law L⟩

theorem lattice_or_retained (hg : g.IsSimple) (hs : 0 < slope) :
    InteriorSpectrum g slope ∨ PhysicalTraceSignal g slope ∨ TangentTraceSignal g slope hs :=
  (native_or_retained hg hs).imp_left (native_interior hg hs)

end
end Foundations.Substitutions.WilsonTick.CloverSplit
#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.lattice_or_retained
