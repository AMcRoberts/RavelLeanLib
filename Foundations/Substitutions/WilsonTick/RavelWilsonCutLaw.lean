import Foundations.Substitutions.WilsonTick.RavelCutReconstruction

/-! # Local crossing squares on the original Wilson sequence and its spectral limit -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ → ℕ} {ρ : Measure ℝ}

def meshSquare (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (r : ℝ) :=
  let n := oddAddress N r
  let u := oddAddress N (2*r)
  let C := stripTrace g slope N p
  zoomWeight r * (C n - 2*C u + C (n+2*(u-n)))

def spectralSquare (ρ : Measure ℝ) (r : ℝ) :=
  zoomWeight r * ∫ E, Real.exp (-r*E) * (1-Real.exp (-r*E))^2 ∂ρ

theorem spectralSquare_eq (cut : HasEnergyCutoffs ρ) {r : ℝ} (hr : 0 < r) :
    spectralSquare ρ r = zoomWeight r * localSquare (energyRead ρ) r := by
  have a := energyRead_integrable cut hr
  have b := (energyRead_integrable cut (by positivity : 0 < 2*r)).const_mul 2
  have c := energyRead_integrable cut (by positivity : 0 < 3*r)
  have ab : Integrable (fun E => Real.exp (-r*E) - 2*Real.exp (-(2*r)*E)) ρ := a.sub b
  unfold spectralSquare localSquare cutReturn energyRead
  rw [show ∀ a b c : ℝ, a - (b - c) = a - b + c by intros; ring,← integral_const_mul (2:ℝ),← integral_sub a b,← integral_add ab c]
  apply congrArg (zoomWeight r * ·)
  apply integral_congr_ae
  filter_upwards with E
  have h (j : ℕ) : Real.exp (-((j:ℝ)*r)*E) = Real.exp (-r*E)^j := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h2 := h 2
  have h3 := h 3
  simp only [Nat.cast_ofNat] at h2 h3
  rw [h2,h3]
  ring

theorem meshSquare_limit (hN : Tendsto N atTop atTop) (cut : HasEnergyCutoffs ρ)
    (conv : ∀ t : ℝ, 0 < t → ∀ n : ℕ → ℕ,
      Tendsto (fun i => wilsonTime (N i) (n i)) atTop (𝓝 t) →
      Tendsto (fun i => stripTrace g slope (N i) (p i) (n i)) atTop (𝓝 (energyRead ρ t)))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => meshSquare g slope (N i) (p i) r) atTop (𝓝 (spectralSquare ρ r)) := by
  let j := fun i => oddAddress (N i) r
  let k := fun i => oddAddress (N i) (2*r)
  let u := fun i => j i + 2*(k i-j i)
  have s : Tendsto (fun i => wilsonTime (N i) (j i)) atTop (𝓝 r) := by
    simpa only [wilsonTime,j,oddAddress,div_eq_mul_inv,Function.comp_def] using
      (oddScale_tendsto hr.le).comp hN
  have t : Tendsto (fun i => wilsonTime (N i) (k i)) atTop (𝓝 (2*r)) := by
    simpa only [wilsonTime,k,oddAddress,div_eq_mul_inv,Function.comp_def] using
      (oddScale_tendsto (by positivity : 0 ≤ 2*r)).comp hN
  have z : Tendsto (fun i => wilsonTime (N i) (u i)) atTop (𝓝 (3*r)) := by
    rw [show 3*r = 2*(2*r)-r by ring]
    refine ((t.const_mul 2).sub s).congr fun i => ?_
    have le : j i ≤ k i := by
      unfold j k oddAddress
      have e : r ≤ 2*r := by linarith
      have q : oddScale r (N i) ≤ oddScale (2*r) (N i) := Nat.floor_le_floor (by gcongr)
      omega
    unfold u wilsonTime
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub le]
    push_cast
    ring
  rw [spectralSquare_eq cut hr,localSquare,cutReturn,show ∀ a b c : ℝ, a - (b - c) = a - b + c by intros; ring]
  exact (((conv r hr j s).sub ((conv _ (by positivity) k t).const_mul 2)).add
    (conv _ (by positivity) u z)).const_mul _

theorem spectralSquare_law (cut : HasEnergyCutoffs ρ) (cap : TraceControlled ρ) (a : ℝ) :
    UVRead (energyRead ρ) a ↔
    Tendsto (spectralSquare ρ) (𝓝[>] 0) (𝓝 (squareFraction * a)) := by
  have b (r : ℝ) (hr : 0 < r) (hi : r ≤ endRadius) : |zoomWeight r * energyRead ρ r| ≤ 1 := by
    have h := hi.trans end_small
    have non : 0 ≤ energyRead ρ r := integral_nonneg fun _ => Real.exp_nonneg _
    rw [abs_of_nonneg (mul_nonneg (zoomWeight_pos hr (h.trans_lt radius_lt)).le non)]
    exact cap r hr h
  rw [cut_reconstruct b]
  unfold UVRead
  exact tendsto_congr' (by filter_upwards [self_mem_nhdsWithin] with r hr using
    (spectralSquare_eq cut hr).symm)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.meshSquare_limit
#print axioms Foundations.Substitutions.WilsonTick.spectralSquare_law
