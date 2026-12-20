import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseBase

/-! # Centering removes each one-letter witness -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

def traceLetter : Letter := some (some none)

theorem centered_one (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (v : Letter) (x : Sites g slope N p 1)
    (e : v = none ∨ v = traceLetter) :
    entry g slope (fun _ => v) N p x = 0 := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  let μ := wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar
  have center (f : Configuration g (ravelLattice g slope N p) → ℝ)
      (c : Continuous f) (m : ∫ U, f U ∂μ = sliceMean μ) :
      ∫ U, ((traceNormalization g slope N * (f U - sliceMean μ) : ℝ) : ℂ) ∂μ = 0 := by
    rw [integral_complex_ofReal,integral_const_mul,integral_sub
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _),m]
    simp
  unfold entry WilsonFamily.finiteMoment
  simp only [Fin.prod_univ_one]
  rcases e with rfl|rfl
  · change (∫ U, (factor g slope N p : ℂ) * (1 *
      ((traceNormalization g slope N * (cloverEnergy (x 0) U - sliceMean μ) : ℝ) : ℂ)) ∂μ) = 0
    have b : 2 ≤ (p+1)*(N+2) := (by omega : 2 ≤ N+2).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    simp only [one_mul,integral_const_mul]
    rw [center _ (clover_cont _) (clover_mean W.haar (ravel_lattice_even slope N p) b (x 0)),mul_zero]
  · change (∫ U, (1 : ℂ) *
      ((traceNormalization g slope N * (symE (x 0) U - sliceMean μ) : ℝ) : ℂ) ∂μ) = 0
    simp only [one_mul]
    exact center _ (symE_continuous _) (sliceMean_eq W.haar _)

theorem low_order (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (a : Letters d) (t : WilsonFamily.SeparatedTest d) (small : d ≤ 1) :
    Tight g slope m o a t := by
  rcases Nat.eq_zero_or_pos d with rfl|pos
  · let f : Fin 0 → Directions := Fin.elim0
    rw [show a = plaq ∘ f from funext (fun i => Fin.elim0 i)]
    exact plaq_only g slope hm f t
  have one : d = 1 := by omega
  subst d
  apply tight_mono hm (compression hg hs a)
  have eq : promote ∘ a = fun _ => promote (a 0) :=
    funext fun i => congrArg (promote ∘ a) (Subsingleton.elim i 0)
  rw [eq]
  have u : promote (a 0) = none ∨ promote (a 0) = traceLetter ∨
      ∃ i, promote (a 0) = plaq i := by
    rcases a 0 with _|(_|(_|i))
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨i,rfl⟩)
  rcases u with c|c|⟨i,hi⟩
  · exact tight_of_cap hm (C := 0) (Eventually.of_forall fun N p x =>
      (norm_eq_zero.mpr (centered_one g slope N p _ x (.inl c))).le) t
  · exact tight_of_cap hm (C := 0) (Eventually.of_forall fun N p x =>
      (norm_eq_zero.mpr (centered_one g slope N p _ x (.inr c))).le) t
  · rw [hi]
    exact plaq_only g slope hm (fun _ => i) t

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
