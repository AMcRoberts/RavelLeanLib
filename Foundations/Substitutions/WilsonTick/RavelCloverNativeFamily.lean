import Foundations.Substitutions.WilsonTick.RavelCloverNativeScale

/-! # The extra scalar insertion in the original Wilson family
The old observable labels keep their old values. All new labels use the
same finite stencil, with amplitude specified before taking limits.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Set Topology YangMills
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def factor (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  scale g slope N p / traceNormalization g slope N

def family (g : GaugeGroup) (slope : ℝ) : WilsonFamily g :=
  let W := cloverFamily g slope
  { W with
    Token := W.Token ⊕ ℂ
    insertion := fun N p v x U => match v with
      | .inl a => W.insertion N p a x U
      | .inr c => (factor g slope N p : ℂ) * W.insertion N p (.inr c) x U }

theorem regular (g : GaugeGroup) (hs : 0 < slope) :
    WilsonRegularity (family g slope) where
  running := (clover_regular g hs).running
  continuous N p v x := by
    cases v with
    | inl a => exact (clover_regular g hs).continuous N p a x
    | inr c => exact ((clover_regular g hs).continuous N p (.inr c) x).const_mul _
  invariant N p v x t U := by
    cases v with
    | inl a => exact (clover_regular g hs).invariant N p a x t U
    | inr c =>
      exact congrArg ((factor g slope N p : ℂ) * ·)
        ((clover_regular g hs).invariant N p (.inr c) x t U)
  localSupport v := by
    cases v with
    | inl a => exact (clover_regular g hs).localSupport a
    | inr c =>
      obtain ⟨S,h⟩ := (clover_regular g hs).localSupport (.inr c)
      exact ⟨S,fun N p x U V e => congrArg ((factor g slope N p : ℂ) * ·) (h N p x U V e)⟩

def labels (c : ℝ) : Fin 2 → (RavelTraceToken ⊕ ℂ) ⊕ ℂ := fun _ => .inr c

def axial (g : GaugeGroup) (slope c : ℝ) (N p n : ℕ) :=
  ((family g slope).finiteMoment N p (labels c)
    ![tsite (ravelLattice g slope N p) n,0]).re

theorem weighted_moment (g : GaugeGroup) (slope c : ℝ) (N p : ℕ)
    (x : Fin 2 → Site (ravelLattice g slope N p)) :
    (family g slope).finiteMoment N p (labels c) x =
      ((c * factor g slope N p)^2 : ℂ) * (cloverFamily g slope).finiteMoment N p cloverLabels x := by
  unfold WilsonFamily.finiteMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  simp only [Fin.prod_univ_two,family,labels,cloverFamily,cloverLabels]
  ring

theorem axial_eq (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ (p n : ℕ) (c : ℝ), axial g slope c N p n = c^2 * read g slope N p n := by
  obtain ⟨_,_,e⟩ := envelope_control hg hs
  filter_upwards [e] with N h p n c
  have hz := h.2.2.1
  let x : Fin 2 → Site (ravelLattice g slope N p) := ![tsite _ n,0]
  have e1 := weighted_moment g slope c N p x
  have e2 := clover_moment (g := g) (slope := slope) (N := N) (p := p) x
  refine (congrArg Complex.re (e1.trans (congrArg (_ * ·) e2))).trans ?_
  unfold x
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,← Complex.ofReal_mul,← Complex.ofReal_pow,
    Complex.ofReal_re,cloverRead,factor,read,raw,cloverF]
  field_simp

def target (g : GaugeGroup) := 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4

theorem calibrated (hg : g.IsSimple) (hs : 0 < slope) {A : ℝ} (hA : 0 < A) :
    ∃ c > 0, ∀ᶠ N in atTop, ∀ p n, A * axial g slope c N p n = target g * read g slope N p n := by
  have hp : 0 < target g := Wick.amplitude_positive hg
  refine ⟨Real.sqrt (target g / A),by positivity,?_⟩
  filter_upwards [axial_eq hg hs] with N h p n
  rw [h,Real.sq_sqrt (by positivity)]
  field_simp

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.calibrated
