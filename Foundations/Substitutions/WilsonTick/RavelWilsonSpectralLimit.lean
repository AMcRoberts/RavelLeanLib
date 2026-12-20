import Foundations.Substitutions.WilsonTick.RavelMovingLaplace

/-! # Vague convergence and simultaneous Wilson trace convergence -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology CompactlySupported
open scoped NNReal ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ}

def wilsonTime (N n : ℕ) := (n:ℝ) * ((N:ℝ)+2)⁻¹

def spectralLaw (g : GaugeGroup) (hs : 0 ≤ slope) (Z : ℕ → ℝ) (N p : ℕ) :
    FiniteMeasure TraceEnergyCoordinate :=
  if hn : 1 ≤ N then (ravel_unwrap (g := g) hs Z N p hn).choose else 0

theorem spectralLaw_bounds (hs : 0 ≤ slope) (Z : ℕ → ℝ) {N p n : ℕ} (hn : 1 ≤ N)
    (lo : 3 ≤ n) (hi : 2*n ≤ (ravelLattice g slope N p).val) :
    let b := cooled (spectralLaw g hs Z N p) (wilsonTime N n)
    b ≤ Z N^2 * ravelTwoPoint g slope N p n ∧
    Z N^2 * ravelTwoPoint g slope N p n ≤ (1+wilsonTime N n / ((p:ℝ)+1))*b := by
  have e : ((ravelLattice g slope N p).val : ℝ) * ((N:ℝ)+2)⁻¹ = 2*((p:ℝ)+1) := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    push_cast
    field_simp
  have h := (ravel_unwrap (g := g) hs Z N p hn).choose_spec n lo hi
  rw [e,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  simp only [spectralLaw,dif_pos hn,wilsonTime]
  exact h

variable {N p : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hp : Tendsto p atTop atTop)

include hN hp in
private theorem address_inside {n : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (lim : Tendsto (fun i => wilsonTime (N i) (n i)) atTop (𝓝 t)) :
    ∀ᶠ i in atTop, 3 ≤ n i ∧ 2*n i ≤ (ravelLattice g slope (N i) (p i)).val := by
  have den : Tendsto (fun i => (N i:ℝ)+2) atTop atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).comp hN
  have vol : Tendsto (fun i => (p i:ℝ)+1) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp hp
  have small : Tendsto (fun i => 3*((N i:ℝ)+2)⁻¹) atTop (𝓝 0) := by
    simpa using den.inv_tendsto_atTop.const_mul (3:ℝ)
  filter_upwards [small.eventually (gt_mem_nhds (half_pos ht)),
    lim.eventually (lt_mem_nhds (half_lt_self ht)),lim.eventually (gt_mem_nhds
      (show t < t+1 by linarith)),vol.eventually_ge_atTop (t+1)] with i a b c d
  have lo : (3:ℝ) ≤ n i := le_of_mul_le_mul_right (a.trans b).le (by positivity : 0 < ((N i:ℝ)+2)⁻¹)
  have hi : (n i:ℝ) ≤ ((p i:ℝ)+1)*((N i:ℝ)+2) := by
    apply (div_le_iff₀ (by positivity)).mp
    rw [div_eq_mul_inv]
    exact c.le.trans d
  rw [show (ravelLattice g slope (N i) (p i)).val = _ from ravel_lattice_even slope _ _]
  exact ⟨by exact_mod_cast lo,Nat.mul_le_mul_left _ (by exact_mod_cast hi)⟩

include hN hp in
theorem spectralLaw_tight (hg : g.IsSimple) (hs : 0 < slope) (t : ℝ) (ht : 0 < t) :
    ∀ᶠ i in atTop, cooled (spectralLaw g hs.le (traceNormalization g slope) (N i) (p i)) t ≤
      (traceCap (t/2) : ℝ) := by
  have ht' := half_pos ht
  let n (i : ℕ) := 2*oddScale (t/2) (N i)+1
  have lim : Tendsto (fun i => wilsonTime (N i) (n i)) atTop (𝓝 (t/2)) := by
    simpa only [wilsonTime,n,Function.comp_def,div_eq_mul_inv] using (oddScale_tendsto ht'.le).comp hN
  filter_upwards [address_inside (g := g) (slope := slope) hN hp ht' lim,
    hN.eventually_ge_atTop 1,lim.eventually (gt_mem_nhds (half_lt_self ht)),
    hN.eventually (envelope_cutoff hg hs _ ht'),
    (tendsto_natCast_atTop_atTop.comp hp).eventually_gt_atTop (t/2)] with i fit hn le cut v
  exact (cooled_anti _ le.le).trans ((spectralLaw_bounds hs.le _ hn fit.1 fit.2).1.trans
    (cut (p i) (by change t/2 < (p i:ℝ) at v; linarith)))

include hN hp in
theorem wilson_spectral_limit (hg : g.IsSimple) (hs : 0 < slope) :
    let Z := traceNormalization g slope
    let law := fun i => spectralLaw g hs.le Z (N i) (p i)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : Measure ℝ,
      IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧ HasEnergyCutoffs ρ ∧
      (∀ f : C_c(ℝ, ℝ), Tendsto (fun i => ∫ E, f E ∂traceEnergyMeasure (law (φ i)))
        atTop (𝓝 (∫ E, f E ∂ρ))) ∧
      (∀ t : ℝ, 0 < t → ∀ n : ℕ → ℕ,
        Tendsto (fun i => wilsonTime (N (φ i)) (n i)) atTop (𝓝 t) →
        Tendsto (fun i => Z (N (φ i))^2 * ravelTwoPoint g slope (N (φ i)) (p (φ i)) (n i))
          atTop (𝓝 (energyRead ρ t))) := by
  intro Z law
  have tight : ∀ t : ℝ, ∀ ht : 0 < t, ∃ C : ℝ≥0,
      ∀ᶠ i in atTop, (traceTilt (law i) ht.le).mass ≤ C := by
    intro t ht
    refine ⟨traceCap (t/2),?_⟩
    filter_upwards [spectralLaw_tight hN hp hg hs t ht] with i hi
    rw [cooled_eq _ ht.le] at hi
    exact_mod_cast hi
  obtain ⟨φ,hφ,ρ,hc,hn,hcut,hl,hv⟩ := trace_measure_subsequence law tight
  refine ⟨φ,hφ,ρ,hc,hn,hcut,hv,?_⟩
  have hN' := hN.comp hφ.tendsto_atTop
  have hp' := hp.comp hφ.tendsto_atTop
  have conv (t) (ht : 0 < t) : Tendsto (fun i => cooled (law (φ i)) t) atTop (𝓝 (energyRead ρ t)) := by
    simp_rw [cooled_eq _ ht.le,energyRead_eq hcut ht]
    exact hl t ht
  intro t ht n lim
  have a := cooled_moving hn hcut conv ht lim
  have den : Tendsto (fun i => (p (φ i):ℝ)+1) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp hp'
  have b := ((lim.div_atTop den).const_add 1).mul a
  rw [add_zero,one_mul] at b
  have bound := (address_inside (g := g) (slope := slope) hN' hp' ht lim).and
    (hN'.eventually_ge_atTop 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
    (bound.mono fun i hi => (spectralLaw_bounds hs.le Z hi.2 hi.1.1 hi.1.2).1)
    (bound.mono fun i hi => (spectralLaw_bounds hs.le Z hi.2 hi.1.1 hi.1.2).2)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_spectral_limit
