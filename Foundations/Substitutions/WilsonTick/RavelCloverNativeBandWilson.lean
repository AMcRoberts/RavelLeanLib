import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandBasis

/-! # One bounded-amplitude sector for the entire Wilson insertion tensor -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


abbrev Code := Σ n : ℕ, (Fin n → Letter) × ℕ

def below (g : GaugeGroup) (slope : ℝ) (N p K : ℕ) (x : Sites g slope N p d) :=
  ∀ a : Fin d → Letter, ‖(family g slope).finiteMoment N p (basis ∘ a) x‖ ≤ K

open scoped Classical in
def retained (g : GaugeGroup) (slope : ℝ) (v : Fin d → Token) (K : ℕ) :
    Kernel g slope d := fun N p x =>
  if below g slope N p K x then (family g slope).finiteMoment N p v x else 0

def sector (g : GaugeGroup) (slope : ℝ) (i : Code) : Kernel g slope i.1 :=
  retained g slope (basis ∘ i.2.1) i.2.2

theorem sector_bound (g : GaugeGroup) (slope : ℝ) (i : Code) : Bounded (sector g slope i) := by
  refine ⟨(i.2.2:ℝ)+1,by positivity,Eventually.of_forall fun N p x => ?_⟩
  unfold sector retained
  split
  · next h => exact (h i.2.1).trans (by linarith)
  · rw [norm_zero]; positivity

theorem sector_expansion (hs : 0 < slope) (v : Fin d → Token) (K N p : ℕ)
    (x : Sites g slope N p d) :
    retained g slope v K N p x =
      ∑ a : Fin d → Letter, weight v a * sector g slope ⟨d,a,K⟩ N p x := by
  classical
  by_cases h : below g slope N p K x
  · simp only [retained,sector,if_pos h]
    exact expand_moment (g := g) hs N p v x
  · simp [sector,retained,h]

theorem sector_smear (hs : 0 < slope) (v : Fin d → Token) (K N p : ℕ) (t : Probe d) :
    kernelSmear (retained g slope v K) N p t =
      ∑ a : Fin d → Letter, weight v a * kernelSmear (sector g slope ⟨d,a,K⟩) N p t := by
  let F := fun x : Sites g slope N p d => t (locate (family g slope) N p x)
  let c := ((family g slope).mesh N : ℂ)^(4*d)
  have distribute (A : Kernel g slope d) :
      kernelSmear A N p t = ∑ x : Sites g slope N p d, c * (F x * A N p x) := by
    unfold kernelSmear
    rw [Finset.mul_sum]
    rfl
  simp_rw [distribute,sector_expansion hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def Density (A : Kernel g slope d) (m o : ℕ → ℕ) (row : Probe d → ℕ → ℂ) (G : Points d → ℂ) :=
  AEStronglyMeasurable G volume ∧
    ∀ t : Probe d, Integrable (fun x => t x * G x) volume ∧
      (∀ p, inBox p t → Tendsto (fun k => kernelSmear A (m k) p t) atTop (𝓝 (row t p))) ∧
      Tendsto (fun k => row t (o k)) atTop (𝓝 (∫ x, t x * G x))

abbrev Rows := ∀ i : Code, Probe i.1 → ℕ → ℂ
abbrev Densities := ∀ i : Code, Points i.1 → ℂ

def combineRow (r : Rows) (v : Fin d → Token) (K : ℕ) (t : Probe d) (p : ℕ) :=
  ∑ a : Fin d → Letter, weight v a * r ⟨d,a,K⟩ t p

def combine (H : Densities) (v : Fin d → Token) (K : ℕ) (x : Points d) :=
  ∑ a : Fin d → Letter, weight v a * H ⟨d,a,K⟩ x

theorem all_tokens (hs : 0 < slope) {m o : ℕ → ℕ} {r : Rows} {H : Densities}
    (h : ∀ i, Density (sector g slope i) m o (r i) (H i))
    (v : Fin d → Token) (K : ℕ) :
    Density (retained g slope v K) m o (combineRow r v K) (combine H v K) := by
  constructor
  · exact Finset.aestronglyMeasurable_fun_sum _ fun a _ => (h ⟨d,a,K⟩).1.const_mul _
  intro t
  have hi (a : Fin d → Letter) : Integrable (fun x => t x * (weight v a * H ⟨d,a,K⟩ x)) volume := by
    simp_rw [mul_left_comm (t _) (weight v a)]
    exact ((h ⟨d,a,K⟩).2 t).1.const_mul _
  unfold combineRow combine
  simp_rw [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun a _ => hi a),fun p hp => ?_,?_⟩
  · simp_rw [sector_smear hs]
    exact tendsto_finsetSum _ fun a _ =>
      (((h ⟨d,a,K⟩).2 t).2.1 p hp).const_mul (weight v a)
  rw [integral_finsetSum _ (fun a _ => hi a)]
  apply tendsto_finsetSum
  intro a _
  simp_rw [mul_left_comm (t _) (weight v a),integral_const_mul]
  exact ((h ⟨d,a,K⟩).2 t).2.2.const_mul _

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
