import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVOverlap

/-! # Comparing the two orders of refinement with no ultraviolet limit assumed -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {U : Ultrafilter ℝ} {ν τ : Measure ℝ}


variable {N p : ℕ → ℕ} {r : ℕ → ℝ}

def residual (g : GaugeGroup) (slope : ℝ) (N p A B : ℕ → ℕ) (r : ℕ → ℝ)
    (n i : ℕ) :=
  profile g slope N p r i ((n:ℝ)+1) - profile g slope A B r i ((n:ℝ)+1)

theorem compare (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (run : Run g slope N p r)
    (tan : Tangent g slope N p r ν) :
    ∃ u v : ℕ → ℕ, (∀ i, N i < m (u i) ∧ p i < o (v i)) ∧
      Finer g slope G r (m ∘ u) (o ∘ v) ∧
      ∃ μ, LimitMeasure G μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ n, Tendsto (residual g slope N p (m ∘ u) (o ∘ v) r n ∘ φ) atTop
          (𝓝 (energyRead ν ((n:ℝ)+1) - energyRead μ ((n:ℝ)+1)))) ∧
        (μ = ν ∨
          ∃ n, ∃ ε > (0:ℝ), ∀ᶠ i in atTop,
            ε < |residual g slope N p (m ∘ u) (o ∘ v) r n (φ i)|) := by
  obtain ⟨u,v,bigger,fine⟩ := finer hg hs L R run
  obtain ⟨μ,phys,φ,hφ,c⟩ := physical_seq hg hs L R run
  have paired (n : ℕ) : Tendsto (residual g slope N p (m ∘ u) (o ∘ v) r n ∘ φ) atTop
      (𝓝 (energyRead ν ((n:ℝ)+1) - energyRead μ ((n:ℝ)+1))) := by
    have e := ((fine_error run fine (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))).comp
      hφ.tendsto_atTop).add (c n)
    rw [zero_add] at e
    have coarse := (tan.moving ((n:ℝ)+1) (by positivity) _ tendsto_const_nhds).comp hφ.tendsto_atTop
    refine (coarse.sub e).congr fun i => ?_
    simp only [Function.comp_apply,sub_add_cancel,residual]
  refine ⟨u,v,bigger,fine,μ,phys,φ,hφ,paired,?_⟩
  by_cases eq : μ = ν
  · exact .inl eq
  right
  have no : ¬ ∀ n : ℕ, energyRead ν ((n:ℝ)+1) = energyRead μ ((n:ℝ)+1) := by
    obtain ⟨V,_,w⟩ := phys
    exact fun h => eq (CloverSplit.energy_ext tan.touch.cut w.2.2.1
      tan.touch.supported w.2.1 h).symm
  obtain ⟨n,ne⟩ := not_forall.mp no
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  exact ⟨n,_,half_pos pos,(paired n).abs.eventually (lt_mem_nhds (half_lt_self pos))⟩

set_option maxHeartbeats 600000 in
theorem zero_defect (run : Run g slope N p r) {A B : ℕ → ℕ}
    (fine : Finer g slope G r A B) (zero : UVRead G 0) :
    Tendsto (residual g slope N p A B r 0) atTop (𝓝 1) := by
  have z : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨run.small,Eventually.of_forall fun i => (run.domain i).1⟩
  have base : Tendsto (fun i => blowup G 1 (r i)) atTop (𝓝 0) := by
    unfold UVRead at zero
    exact (zero.comp z).congr fun i => by simp only [blowup,one_mul,Function.comp_apply]
  have l := (fine_error run fine (le_refl (1:ℝ))).add base
  rw [zero_add] at l
  have e : Tendsto (fun i => profile g slope A B r i 1) atTop (𝓝 0) :=
    l.congr fun i => sub_add_cancel _ _
  have q := run.peak.sub e
  rw [sub_zero] at q
  refine q.congr fun i => ?_
  simp only [residual,Nat.cast_zero,zero_add,profile,mul_one,atTime,signal]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.compare
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.zero_defect
