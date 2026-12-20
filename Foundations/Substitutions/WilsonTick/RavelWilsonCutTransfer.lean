import Foundations.Substitutions.WilsonTick.RavelWilsonCutLaw

/-! # A common spectral measure for all local cuts and all reconstruction depths -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ → ℕ} {ρ : Measure ℝ}

def cutInput (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (r : ℝ) :=
  meshSquare g slope N p r / zoomWeight r

theorem cut_finite_limit
    (conv : ∀ r : ℝ, 0 < r →
      Tendsto (fun i => meshSquare g slope (N i) (p i) r) atTop (𝓝 (spectralSquare ρ r)))
    (cut : HasEnergyCutoffs ρ) (k : ℕ) {r : ℝ} (hr : 0 < r) (fit : 3^k*r ≤ endRadius) :
    Tendsto (fun i => cutRebuild (cutInput g slope (N i) (p i)) k r)
      atTop (𝓝 (cutRebuild (localSquare (energyRead ρ)) k r)) := by
  induction k generalizing r with
  | zero => simp [cutRebuild]
  | succ k ih =>
    have le : r ≤ endRadius :=
      (le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans fit
    rw [pow_succ,mul_assoc] at fit
    have b := ih (by positivity : 0 < 2*r)
      ((mul_le_mul_of_nonneg_left (by linarith : 2*r ≤ 3*r)
        (by positivity : 0 ≤ (3:ℝ)^k)).trans fit)
    have c := ih (by positivity : 0 < 3*r) fit
    have h := (conv r hr).div_const (zoomWeight r)
    rw [spectralSquare_eq cut hr,mul_div_cancel_left₀ _
      (zoomWeight_pos hr ((le.trans end_small).trans_lt radius_lt)).ne'] at h
    exact h.add ((b.const_mul 2).sub c)

theorem wilson_cut_transfer (hN : Tendsto N atTop atTop) (hp : Tendsto p atTop atTop)
    (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : Measure ℝ,
      IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧ HasEnergyCutoffs ρ ∧ TraceControlled ρ ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun i => meshSquare g slope (N (φ i)) (p (φ i)) r)
        atTop (𝓝 (spectralSquare ρ r))) ∧
      (∀ k : ℕ, ∀ r : ℝ, 0 < r → 3^k*r ≤ endRadius →
        ∃ e : ℝ, |e| ≤ (3/64)^k ∧
        Tendsto (fun i => zoomWeight r *
          (stripTrace g slope (N (φ i)) (p (φ i)) (oddAddress (N (φ i)) r) -
           cutRebuild (cutInput g slope (N (φ i)) (p (φ i))) k r)) atTop (𝓝 e)) ∧
      (∀ a : ℝ, UVRead (energyRead ρ) a ↔
        Tendsto (spectralSquare ρ) (𝓝[>] 0) (𝓝 (squareFraction * a))) := by
  obtain ⟨φ,hφ,ρ,hc,hn,cut,cap,_,_,conv⟩ := wilson_spectral_growth hN hp hg hs
  have h := hN.comp hφ.tendsto_atTop
  have sq (r : ℝ) (hr : 0 < r) :
      Tendsto (fun i => meshSquare g slope (N (φ i)) (p (φ i)) r)
        atTop (𝓝 (spectralSquare ρ r)) :=
    meshSquare_limit (g := g) (slope := slope) (p := p ∘ φ) h cut conv hr
  refine ⟨φ,hφ,ρ,hc,hn,cut,cap,sq,?_,spectralSquare_law cut cap⟩
  intro k r hr fit
  have a : Tendsto (fun i => wilsonTime (N (φ i)) (oddAddress (N (φ i)) r)) atTop (𝓝 r) := by
    simpa only [wilsonTime,oddAddress,div_eq_mul_inv,Function.comp_def] using
      (oddScale_tendsto hr.le).comp h
  have f := conv r hr _ a
  have b := cut_finite_limit (N := N ∘ φ) (p := p ∘ φ) sq cut k hr fit
  refine ⟨_,?_,(f.sub b).const_mul (zoomWeight r)⟩
  have bd (t : ℝ) (ht : 0 < t) (hi : t ≤ endRadius) : |zoomWeight t * energyRead ρ t| ≤ 1 := by
    have lt := hi.trans end_small
    have non : 0 ≤ energyRead ρ t := integral_nonneg fun _ => Real.exp_nonneg _
    rw [abs_of_nonneg (mul_nonneg (zoomWeight_pos ht (lt.trans_lt radius_lt)).le non)]
    exact cap t ht lt
  simpa only [mul_one,cutError] using cut_error_bound bd k hr fit

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_cut_transfer
