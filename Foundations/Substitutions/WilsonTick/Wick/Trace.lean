/-
Adapted from OpenAI-YM-20261028, YM/TraceExtension/Wick/Refute.lean
revision 6acbcb6b04eb916f590d29b184ba7ce511b603bb, Apache-2.0 (see LICENSE and NOTICE).
Modified for RavelLeanLib. Adapted real_profile to ChallengeSpec. Added dyadic error and hierarchy results.
-/
import Foundations.Substitutions.WilsonTick.Wick.Limits
import Foundations.Substitutions.WilsonTick.Wick.Modes

/-! # Nonfree trace test directly on the public hierarchy

Finite mass-shell products have power-log expansions. Even matching the
real part up to a vanishing rescaled dyadic error forces the coefficient
to vanish. No assumption on the imaginary part of the error is needed.
-/
noncomputable section
namespace Foundations.Substitutions.WilsonTick.Wick
open Filter YangMills YangMills.Hierarchy
open scoped Topology InnerProductSpace

theorem real_profile (terms : List (ℂ × Track)) :
    Expands (fun r => (wickProfile terms r).re) := by
  induction terms with
  | nil =>
    simp only [wickProfile, List.map_nil, List.sum_nil, Complex.zero_re]
    exact own board.zero_mem
  | cons y l ih =>
    simp only [wickProfile, List.map_cons, List.sum_cons, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Expands.plus (Expands.scale (moments_expand y.2) y.1.re) ih

def sample (f : ℝ → ℂ) (n : ℕ) : ℝ := share (dyadic n) * (f (dyadic n)).re

theorem no_dyadic_approximation {f : ℝ → ℂ} {A : ℝ} (hA : A ≠ 0)
    (hf : Tendsto (sample f) atTop (𝓝 A)) (terms : List (ℂ × Track)) :
    ¬ Tendsto (fun n => sample f n - sample (wickProfile terms) n) atTop (𝓝 0) := by
  intro h
  have t := hf.sub h
  simp only [sub_sub_cancel, sub_zero] at t
  exact hA (dyadic_limit_zero (real_profile terms 0) t)

theorem excludes {f : ℝ → ℂ} {A : ℝ} (hA : A ≠ 0)
    (hf : Tendsto (fun r => share r • f r) past (𝓝 (A : ℂ)))
    (terms : List (ℂ × Track)) : ¬ f =ᶠ[past] wickProfile terms := by
  have hs : Tendsto (sample f) atTop (𝓝 A) := by
    unfold sample
    simpa only [Function.comp_def, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      (Complex.continuous_re.tendsto _).comp (hf.comp dyadic_tendsto)
  intro eq
  apply no_dyadic_approximation hA hs terms
  apply tendsto_const_nhds.congr'
  filter_upwards [dyadic_tendsto.eventually eq] with n hn
  simp only [sample, show f (dyadic n) = wickProfile terms (dyadic n) from hn, sub_self]

variable {g : GaugeGroup} {C : WilsonFamily g}

theorem amplitude_positive (hg : g.IsSimple) :
    0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 := by
  obtain ⟨X,hX,Y,_,hXY⟩ := hg.1
  have hx : (⟨X,hX⟩ : g.lieAlgebra) ≠ 0 := by
    intro hz
    have h := congrArg Subtype.val hz
    change X = 0 at h
    simp [h] at hXY
  have : Nontrivial g.lieAlgebra := ⟨⟨⟨X,hX⟩, 0, hx⟩⟩
  have hd : 0 < Module.finrank ℝ g.lieAlgebra := Module.finrank_pos
  positivity

def Centered (T : Hierarchy C) : Prop :=
  ∀ f : YangMills.TestFunction, inner ℂ T.theory.fields.vacuum.1
    (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0

def TraceLaw (T : Hierarchy C) : Prop :=
  Tendsto (fun r => share r • T.traceTwo r) past
    (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))

theorem trace_test_iff (hg : g.IsSimple) (T : Hierarchy C) :
    T.TraceTest ↔ Centered T ∧ TraceLaw T := by
  constructor
  · exact fun h => ⟨h.centered, h.shortDistance⟩
  · rintro ⟨hc,ht⟩
    exact ⟨hc, amplitude_positive hg, ht, excludes (amplitude_positive hg).ne' ht⟩

/-- Retain the family, the order of the two limits and the selected phase. -/
theorem joint_existence_iff :
    JointExistence ↔ ∀ G : GaugeGroup, G.IsSimple → ∃ W : WilsonFamily G,
      WilsonRegularity W ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy W, W.Converges (p ∘ q) (fun v => T.correlation none (T.project ∘ v)) ∧
          T.Reconstructed ∧ T.OperatorProductExpansion ∧ Centered T ∧ TraceLaw T := by
  constructor
  · intro h G hg
    obtain ⟨W,hr,hW⟩ := h G hg
    refine ⟨W,hr,fun p hp => ?_⟩
    obtain ⟨q,hq,T,hT⟩ := hW p hp
    exact ⟨q,hq,T,hT.wilson,hT.reconstruction,hT.ope,(trace_test_iff hg T).mp hT.nonfree⟩
  · intro h G hg
    obtain ⟨W,hr,hW⟩ := h G hg
    refine ⟨W,hr,fun p hp => ?_⟩
    obtain ⟨q,hq,T,hc,hR,hO,ht⟩ := hW p hp
    exact ⟨q,hq,T,hc,hR,hO,(trace_test_iff hg T).mpr ht⟩

end Foundations.Substitutions.WilsonTick.Wick
