import YM.OS.Schwinger
import Foundations.Substitutions.WilsonTick.PhaseTransfer

/-! Per-phase input for the phase transfer, from the vendor's own phase witnesses.

In the retained construction every phase table satisfies `Table.Hierarchy`
(`Selection.Certificate.states`), which contains reflection positivity `RP` and translation
invariance `Homogeneous`. For any future word `x` (all points at positive time), set
`f t = gram (x, x shifted by t)`. Then (`phase_logconvex`):

* `gram (x, x shifted by t)` is the real number `f t`;
* `f t ≥ 0`;
* `f (σ + τ)² ≤ f (2σ) · f (2τ)`, i.e. `f t² ≤ f (t - s) f (t + s)`: `f` is log-convex.

These are exactly the per-phase hypotheses of `phase_transfer`. -/

namespace Foundations.Substitutions.WilsonTick

open YM YM.OS Word
open scoped NNReal ComplexOrder

variable {G : Gauge} {L : Register G} {S : Table L} {a : Axis}

lemma travel_travel (x : Future L a) (σ τ : ℝ≥0) :
    (travel (travel x τ) σ).val = (travel x (σ + τ)).val := by
  simp only [travel, paths]
  congr 2
  push_cast
  rw [add_smul, add_comm]

/-- Translation reduces every Gram entry of shifted copies of `x` to one function of `σ + τ`. -/
lemma gram_shift (hH : S.Homogeneous) (x : Future L a) (σ τ : ℝ≥0) :
    S.gram a (travel x σ).val (travel x τ).val = S.gram a x.val (travel x (σ + τ)).val := by
  rw [sym_time hH a x (travel x τ) σ, travel_travel]

/-- `RP` with one word: diagonal Gram entries are nonnegative reals. -/
lemma gram_diag (hRP : S.RP) (y : Future L a) : 0 ≤ S.gram a y.val y.val := by
  have := hRP a 1 (fun _ => y.val) (fun _ => y.property) (fun _ => 1)
  simpa using this

lemma discriminant {A B Z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ u v : ℝ, 0 ≤ u ^ 2 * A + 2 * u * v * Z + v ^ 2 * B) : Z ^ 2 ≤ A * B := by
  rcases hA.lt_or_eq with hA | hA
  · have := h Z (-A)
    nlinarith
  · subst hA
    by_contra hc
    have hZ : Z ≠ 0 := fun hz => by simp [hz] at hc
    have := h (-(B + 1) / (2 * Z)) 1
    have e : 2 * (-(B + 1) / (2 * Z)) * 1 * Z = -(B + 1) := by field_simp
    nlinarith

/-- Per-phase log-convexity of the reflected two-point function of a future word. -/
theorem phase_logconvex (hRP : S.RP) (hH : S.Homogeneous) (x : Future L a) :
    let f : ℝ≥0 → ℝ := fun t => (S.gram a x.val (travel x t).val).re
    (∀ t, S.gram a x.val (travel x t).val = (f t : ℂ)) ∧ (∀ t, 0 ≤ f t) ∧
      ∀ σ τ : ℝ≥0, f (σ + τ) ^ 2 ≤ f (σ + σ) * f (τ + τ) := by
  intro f
  have hnn : ∀ t, 0 ≤ S.gram a x.val (travel x t).val := fun t => by
    have h := gram_diag hRP (travel x (t / 2))
    rwa [gram_shift hH, add_halves] at h
  have hreal : ∀ t, S.gram a x.val (travel x t).val = (f t : ℂ) := fun t => by
    have := (Complex.nonneg_iff.mp (hnn t)).2
    exact Complex.ext (by simp [f]) (by simp [f, ← this])
  refine ⟨hreal, fun t => (Complex.nonneg_iff.mp (hnn t)).1, fun σ τ => ?_⟩
  have hA : 0 ≤ f (σ + σ) := (Complex.nonneg_iff.mp (hnn _)).1
  have hB : 0 ≤ f (τ + τ) := (Complex.nonneg_iff.mp (hnn _)).1
  refine discriminant hA hB fun u v => ?_
  have h := hRP a 2 ![(travel x σ).val, (travel x τ).val]
    (fun i => by fin_cases i <;> simp [(travel x _).property]) ![(u : ℂ), (v : ℂ)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    gram_shift hH, hreal, Complex.star_def, Complex.conj_ofReal, add_comm τ σ] at h
  have e : ((u : ℂ) * u * (f (σ + σ) : ℂ) + u * v * f (σ + τ) + (v * u * f (σ + τ) + v * v * f (τ + τ))) =
      ((u ^ 2 * f (σ + σ) + 2 * u * v * f (σ + τ) + v ^ 2 * f (τ + τ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e] at h
  exact Complex.zero_le_real.mp h

/-- Mixture to phase, on the actual reflected two-point function of a future word `x`.

A family of phase tables `T i` (each reflection positive and translation invariant, as in
`Selection.Certificate.states`), continuous in the phase on separated words
(`Reconstructed.characterContinuity`), whose average over a full-support probability `P` is the table
`S` on separated words (`Reconstructed.mixture`): if the reflected two-point function of `S` decays
like `C e^{-m t}`, then in every phase `i₀` it decays at rate `m`. -/
theorem mixture_to_phase {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [CompactSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    [P.IsOpenPosMeasure] (T : Ω → Table L) (hT : ∀ i, (T i).RP ∧ (T i).Homogeneous)
    (hcont : ∀ w : L.Word, distinct w → Continuous fun i => (T i).expect w)
    (hmix : ∀ w : L.Word, distinct w → ∫ i, (T i).expect w ∂P = S.expect w)
    (x : Future L a) {m C T₀ : ℝ}
    (hdec : ∀ t : ℝ, T₀ ≤ t → (S.gram a x.val (travel x t.toNNReal).val).re ≤ C * Real.exp (-m * t))
    (i₀ : Ω) {t₁ t : ℝ} (h₁ : 0 < t₁) (h : t₁ < t) :
    ((T i₀).gram a x.val (travel x t.toNNReal).val).re ≤
      Real.exp (-m * (t - t₁)) * ((T i₀).gram a x.val (travel x t₁.toNNReal).val).re := by
  set F : Ω → ℝ → ℝ := fun i t => ((T i).gram a x.val (travel x t.toNNReal).val).re
  have hd : ∀ t : ℝ≥0, distinct (reflect x.val a ++ (travel x t).val) :=
    fun t => twoSides x.property (travel x t).property
  have hc : ∀ t, Continuous fun i => F i t := fun t =>
    Complex.continuous_re.comp (hcont _ (hd _))
  have hlog : ∀ i, ∀ σ τ : ℝ≥0, F i (σ + τ) ^ 2 ≤ F i (σ + σ) * F i (τ + τ) := by
    intro i σ τ
    have := (phase_logconvex (hT i).1 (hT i).2 x).2.2 σ τ
    simpa [F, ← NNReal.coe_add] using this
  refine phase_transfer (F := F) (P := P) (T := T₀) (C := C) (m := m)
    (fun i t _ => (phase_logconvex (hT i).1 (hT i).2 x).2.1 _)
    (fun i s t hs hst => ?_) hc (fun t ht => ?_) i₀ h₁ h
  · have hσ : (0 : ℝ) ≤ (t - s) / 2 := by linarith
    have hτ : (0 : ℝ) ≤ (t + s) / 2 := by linarith
    have := hlog i ⟨(t - s) / 2, hσ⟩ ⟨(t + s) / 2, hτ⟩
    change F i ((t - s) / 2 + (t + s) / 2) ^ 2 ≤
      F i ((t - s) / 2 + (t - s) / 2) * F i ((t + s) / 2 + (t + s) / 2) at this
    rwa [show (t - s) / 2 + (t + s) / 2 = t by ring, show (t - s) / 2 + (t - s) / 2 = t - s by ring,
      show (t + s) / 2 + (t + s) / 2 = t + s by ring] at this
  · have hint : MeasureTheory.Integrable (fun i => (T i).expect (reflect x.val a ++ (travel x t.toNNReal).val)) P := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont _ (hd t.toNNReal)).continuousOn
      exact MeasureTheory.Integrable.of_bound (hcont _ (hd _)).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun i => hM i (Set.mem_univ _))
    calc ∫ i, F i t ∂P = (∫ i, (T i).expect (reflect x.val a ++ (travel x t.toNNReal).val) ∂P).re :=
          integral_re hint
      _ = (S.gram a x.val (travel x t.toNNReal).val).re := by rw [hmix _ (hd _)]; rfl
      _ ≤ _ := hdec t ht

end Foundations.Substitutions.WilsonTick
