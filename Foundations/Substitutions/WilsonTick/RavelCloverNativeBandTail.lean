import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandConstruction

/-! # Recovering the uncut lattice smear and isolating its signed remainder -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


variable {N p K : ℕ} {m o : ℕ → ℕ}

def probe (t : WilsonFamily.SeparatedTest d) : Probe d where
  toFun := t
  continuous_toFun := t.continuous
  hasCompactSupport' := t.hasCompactSupport

theorem box_iff (g : GaugeGroup) (slope : ℝ) (t : WilsonFamily.SeparatedTest d) (p : ℕ) :
    (family g slope).suitable p t ↔ inBox p (probe t) := by
  have r : (((family g slope).period p).val:ℝ)/2 = (p:ℝ)+1 := by
    change ((2*p+2:ℕ):ℝ)/2 = _
    push_cast
    ring
  unfold WilsonFamily.suitable
  simp only [r]
  exact ⟨fun h _ hx => h hx,fun h x hx => h x hx⟩

def full (g : GaugeGroup) (slope : ℝ) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (N p : ℕ) :=
  (family g slope).smear N p v t

def cut (g : GaugeGroup) (slope : ℝ) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (K N p : ℕ) :=
  kernelSmear (retained g slope v K) N p (probe t)

open scoped Classical in
def escaped (g : GaugeGroup) (slope : ℝ) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (K N p : ℕ) :=
  ∑ x : Sites g slope N p d,
    if below g slope N p K x then 0 else
      Recut.testWeights g slope t N p x * (family g slope).finiteMoment N p v x

theorem exact_split (g : GaugeGroup) (slope : ℝ) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (K N p : ℕ) :
    full g slope v t N p - cut g slope v t K N p = escaped g slope v t K N p := by
  classical
  have eq : full g slope v t N p =
      ∑ x : Sites g slope N p d, Recut.testWeights g slope t N p x *
        (family g slope).finiteMoment N p v x := by
    unfold full WilsonFamily.smear Recut.testWeights
    rw [Finset.mul_sum]
    simp only [mul_assoc]
    rfl
  have e : cut g slope v t K N p =
      ∑ x : Sites g slope N p d, Recut.testWeights g slope t N p x *
        retained g slope v K N p x := by
    unfold cut kernelSmear Recut.testWeights
    rw [Finset.mul_sum]
    simp only [mul_assoc]
    rfl
  rw [eq,e,← Finset.sum_sub_distrib,escaped]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : below g slope N p K x <;> simp [retained,h]

def SmallTail (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :=
  (∀ p, (family g slope).suitable p t → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ K in atTop, ∀ᶠ j in atTop, ‖escaped g slope v t K (m j) p‖ ≤ ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ᶠ a in atTop, ∀ᶠ j in atTop,
    ‖escaped g slope v t K (m j) (o a)‖ ≤ ε)

def Escape (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :=
  ∃ ε : ℝ, 0 < ε ∧
    ((∃ p, (family g slope).suitable p t ∧ ∃ᶠ K in atTop, ∃ᶠ j in atTop,
      ε < ‖escaped g slope v t K (m j) p‖) ∨
    (∃ᶠ K in atTop, ∃ᶠ a in atTop, ∃ᶠ j in atTop, ε < ‖escaped g slope v t K (m j) (o a)‖))

theorem tail_cases (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :
    Escape g slope m o v t ∨ SmallTail g slope m o v t := by
  by_cases h : SmallTail g slope m o v t
  · exact .inr h
  left
  unfold SmallTail at h
  rw [not_and_or] at h
  rcases h with h|h
  · push Not at h
    obtain ⟨p,fit,ε,ep,h⟩ := h
    exact ⟨ε,ep,.inl ⟨p,fit,h⟩⟩
  · push Not at h
    obtain ⟨ε,ep,h⟩ := h
    exact ⟨ε,ep,.inr h⟩

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
