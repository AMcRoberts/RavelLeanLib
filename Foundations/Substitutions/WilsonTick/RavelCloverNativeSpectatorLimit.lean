import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpectatorDual

/-! # Simultaneous spectral realization of Wilson responses -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open scoped InnerProductSpace

def Controlled (cut : HasEnergyCutoffs ρ) (a : ℕ × ℕ → Times → ℝ) :=
  ∀ (ι : Type) [Fintype ι] (t : ι → Times) (v : ι → ℝ) (ε : ℝ), 0 < ε →
    ∀ᶠ j in nested, (∑ i, v i * a j (t i))^2 ≤
      ‖∑ i, (v i : ℂ) • traceState cut (t i).property‖^2 + ε

theorem Controlled.cluster {cut : HasEnergyCutoffs ρ} {a : ℕ × ℕ → Times → ℝ}
    (h : Controlled cut a) (U : Ultrafilter (ℕ × ℕ)) (hu : (U : Filter (ℕ × ℕ)) ≤ nested) :
    ∃ u : TraceSpace ρ, ‖u‖ ≤ 1 ∧ ∀ t : Times, Tendsto (fun j => a j t)
      (U : Filter (ℕ × ℕ)) (𝓝 ⟪u,traceState cut t.property⟫_ℝ) := by
  have each (t : Times) : ∃ z : ℝ,
      Tendsto (fun j => a j t) (U : Filter (ℕ × ℕ)) (𝓝 z) := by
    let M := ‖traceState cut t.property‖
    have bound : ∀ᶠ j in nested, |a j t| ≤ M+1 := by
      filter_upwards [h (Fin 1) (fun _ => t) (fun _ => 1) 1 one_pos] with j e
      simp only [Fin.sum_univ_one,one_mul,Complex.ofReal_one,one_smul] at e
      apply (sq_le_sq₀ (abs_nonneg _) (by unfold M; positivity)).mp
      rw [sq_abs]
      unfold M
      nlinarith [norm_nonneg (traceState cut t.property)]
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℝ) (M+1)).ultrafilter_le_nhds
      (U.map (fun j => a j t)) (by
        change Filter.map (fun j => a j t) (U : Filter _) ≤ 𝓟 (Metric.closedBall 0 (M+1))
        rw [le_principal_iff]
        exact eventually_map.mpr (hu (bound.mono fun j hj => by simpa using hj)))
    exact ⟨z,hz⟩
  choose b hb using each
  have bnd (ι : Type) [Fintype ι] (t : ι → Times) (v : ι → ℝ) :
      (∑ i, v i * b (t i))^2 ≤ ‖∑ i, (v i : ℂ) • traceState cut (t i).property‖^2 := by
    have tend := (tendsto_finsetSum Finset.univ fun i _ => (hb (t i)).const_mul (v i)).pow 2
    apply le_of_forall_pos_le_add
    intro ε he
    exact le_of_tendsto tend (hu (h ι t v ε he))
  obtain ⟨u,un,read⟩ := realize_response cut b bnd
  exact ⟨u,un,fun t => by rw [read]; exact hb t⟩

/-- The conclusion holds on the ordered mesh and volume filter itself. -/
theorem Controlled.finite {cut : HasEnergyCutoffs ρ} {a : ℕ × ℕ → Times → ℝ}
    (h : Controlled cut a) (S : Finset Times) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in nested, ∃ u : TraceSpace ρ, ‖u‖ ≤ 1 ∧
      ∀ t ∈ S, |a j t - ⟪u,traceState cut t.property⟫_ℝ| < ε := by
  by_contra bad
  let B := {j | ¬ ∃ u : TraceSpace ρ, ‖u‖ ≤ 1 ∧
      ∀ t ∈ S, |a j t - ⟪u,traceState cut t.property⟫_ℝ| < ε}
  have often : ∃ᶠ j in nested, j ∈ B := by
    simpa only [B,mem_ofPred_eq,Filter.Frequently,not_not] using bad
  have : NeBot (nested ⊓ 𝓟 B) := frequently_mem_iff_neBot.mp often
  let U := Ultrafilter.of (nested ⊓ 𝓟 B)
  have hu : (U : Filter _) ≤ nested ⊓ 𝓟 B := Ultrafilter.of_le _
  obtain ⟨u,un,e⟩ := h.cluster U (hu.trans inf_le_left)
  have all : ∀ᶠ j in (U : Filter _), ∀ t ∈ S,
      |a j t - ⟪u,traceState cut t.property⟫_ℝ| < ε := by
    rw [eventually_all_finset]
    intro t _
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (e t) ε he)
  obtain ⟨j,bj,ok⟩ := ((show ∀ᶠ j in (U : Filter _), j ∈ B from
    le_principal_iff.mp (hu.trans inf_le_right)).and all).exists
  exact bj ⟨u,un,ok⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative
