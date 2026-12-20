import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpectatorLimit

/-! # Simultaneous realization of the original mixed Wilson moments -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open scoped InnerProductSpace

structure Spectator (g : GaugeGroup) (slope : ℝ) (N p : ℕ) where
  n : ℕ
  y : Sites g slope N p n
  fit : Fits g slope N p y

namespace Spectator
variable {N p : ℕ}

instance : Nonempty (Spectator g slope N p) :=
  ⟨⟨0,Fin.elim0,fun i => Fin.elim0 i⟩⟩

def sizeSq (w : Spectator g slope N p) :=
  (moment g slope N p (join w.y w.y)).re

def response (w : Spectator g slope N p) (t : Times) :=
  (moment g slope N p (join (fun _ : Fin 1 =>
    tsite (ravelLattice g slope N p) (oddAddress N t.val)) w.y)).re

def direction (w : Spectator g slope N p) (t : Times) :=
  w.response t / Real.sqrt w.sizeSq

theorem directions (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ) (cut : HasEnergyCutoffs ρ)
    (w : ∀ j : ℕ × ℕ, Spectator g slope (m j.2) (o j.1)) :
    Controlled cut (fun j => (w j).direction) := by
  intro ι _ t v ε he
  filter_upwards [uniform_words hg hs L R cut (fun i => (t i).val) v
    (fun i => (t i).property) he] with j h
  obtain ⟨nn,b⟩ := h _ _ (w j).fit
  change 0 ≤ (w j).sizeSq at nn
  change (∑ i, v i * (w j).response (t i))^2 ≤ _ * (w j).sizeSq at b
  simp only [direction,← mul_div_assoc,← Finset.sum_div,div_pow,Real.sq_sqrt nn]
  rcases nn.eq_or_lt with z|pos
  · rw [← z,div_zero]
    positivity
  exact (div_le_iff₀ pos).mpr b

theorem recover (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ) (cut : HasEnergyCutoffs ρ)
    (t : Times) :
    ∀ᶠ j in nested, ∀ w : Spectator g slope (m j.2) (o j.1),
      w.response t = Real.sqrt w.sizeSq * w.direction t := by
  filter_upwards [uniform_words hg hs L R cut (fun _ : Fin 1 => t.val) (fun _ => 1)
    (fun _ => t.property) one_pos] with j h w
  obtain ⟨nn,b⟩ := h _ _ w.fit
  change 0 ≤ w.sizeSq at nn
  unfold direction
  rcases nn.eq_or_lt with z|pos
  · change (∑ _ : Fin 1, 1 * w.response t)^2 ≤ _ * w.sizeSq at b
    simp only [Fin.sum_univ_one,one_mul,← z,mul_zero] at b
    have e : w.response t = 0 := by nlinarith
    simp [e]
  exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr pos).ne').symm

theorem simultaneous (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ) (cut : HasEnergyCutoffs ρ)
    (S : Finset Times) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in nested, ∀ w : Spectator g slope (m j.2) (o j.1),
      ∃ u : TraceSpace ρ, ‖u‖ ≤ Real.sqrt w.sizeSq ∧
        ∀ t ∈ S, |w.response t - ⟪u,traceState cut t.property⟫_ℝ| ≤ ε * Real.sqrt w.sizeSq := by
  classical
  let ok {j : ℕ × ℕ} (w : Spectator g slope (m j.2) (o j.1)) :=
    ∃ u : TraceSpace ρ, ‖u‖ ≤ Real.sqrt w.sizeSq ∧
      ∀ t ∈ S, |w.response t - ⟪u,traceState cut t.property⟫_ℝ| ≤ ε * Real.sqrt w.sizeSq
  have pick (j : ℕ × ℕ) : ∃ w : Spectator g slope (m j.2) (o j.1),
      ok (j := j) w → ∀ v, ok (j := j) v := by
    by_cases h : ∀ v, ok (j := j) v
    · exact ⟨Classical.arbitrary _,fun _ => h⟩
    push Not at h
    obtain ⟨w,hw⟩ := h
    exact ⟨w,fun e => (hw e).elim⟩
  choose w hw using pick
  have all : ∀ᶠ j in nested, ∀ t ∈ S, ∀ v : Spectator g slope (m j.2) (o j.1),
      v.response t = Real.sqrt v.sizeSq * v.direction t :=
    (eventually_all_finset S).mpr (fun t _ => recover hg hs L R cut t)
  filter_upwards [(directions hg hs L R cut w).finite S he,all] with j approx eq
  apply hw j
  obtain ⟨u,un,e⟩ := approx
  refine ⟨Real.sqrt (w j).sizeSq • u,?_,fun t ht => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) un
  rw [eq t ht (w j),real_inner_smul_left,← mul_sub,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_comm ε]
  exact mul_le_mul_of_nonneg_left (e t ht).le (Real.sqrt_nonneg _)

end Spectator

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Spectator.simultaneous
