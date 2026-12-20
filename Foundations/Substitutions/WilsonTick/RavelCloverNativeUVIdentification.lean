import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVReconstruction

/-! # Uniqueness of the physical ultraviolet measure supplies the power law -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {U : Ultrafilter ℝ} {ν τ : Measure ℝ}


def LimitMeasure (G : ℝ → ℝ) (ν : Measure ℝ) :=
  ∃ V : Ultrafilter ℝ, (V : Filter ℝ) ≤ 𝓝[>] 0 ∧ Physical G V ν

theorem limit_exists (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) : ∃ ν, LimitMeasure G ν := by
  let V := Ultrafilter.of (𝓝[>] (0:ℝ))
  have fine : (V : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨μ,h⟩ := physical_measure hg hs L R fine
  exact ⟨μ,V,fine,h⟩

theorem unique_law (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    (∃! μ, LimitMeasure G μ) ↔ ∃ A, UVRead G A := by
  constructor
  · rintro ⟨μ,_,unique⟩
    refine ⟨energyRead μ 1,(tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
    intro V fine
    obtain ⟨τ,w⟩ := physical_measure hg hs L R fine
    have eq := unique τ ⟨V,fine,w⟩
    rw [← eq]
    exact (w.2.2.2.2 1 one_pos).congr fun r => by simp only [blowup,one_mul]
  rintro ⟨A,lim⟩
  obtain ⟨μ,mem⟩ := limit_exists hg hs L R
  refine ⟨μ,mem,?_⟩
  obtain ⟨V,fine,h⟩ := mem
  rintro τ ⟨W,below,w⟩
  have law := (universal_law hg hs L R).mp lim
  apply CloverSplit.energy_ext w.2.2.1 h.2.2.1 w.2.1 h.2.1
  intro n
  have np : 0 < (n:ℝ)+1 := by positivity
  exact (law W below τ w _ np).trans (law V fine μ h _ np).symm

theorem limit_nonzero (h : LimitMeasure G ν) :
    ν ≠ 0 ↔ 0 < energyRead ν 1 := by
  obtain ⟨_,_,w⟩ := h
  constructor
  · intro ne
    apply (integral_pos_iff_support_of_nonneg (fun E : ℝ => (Real.exp_pos (-1*E)).le)
      (energyRead_integrable w.2.2.1 one_pos)).mpr
    rw [show Function.support (fun E : ℝ => Real.exp (-1*E)) = univ from
      Set.eq_univ_of_forall (fun E => Real.exp_ne_zero _)]
    exact Measure.measure_univ_pos.mpr ne
  intro pos eq
  rw [eq,energyRead] at pos
  simp at pos

theorem positive_iff (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    (∃ A > (0:ℝ), UVRead G A) ↔
      (∃! μ, LimitMeasure G μ) ∧ ¬ LimitMeasure G 0 := by
  have u := unique_law hg hs L R
  constructor
  · rintro ⟨A,ap,h⟩
    refine ⟨u.mpr ⟨A,h⟩,?_⟩
    rintro ⟨V,fine,w⟩
    have e := (universal_law hg hs L R).mp h V fine 0 w 1 one_pos
    simp [energyRead] at e
    linarith
  rintro ⟨q,ne⟩
  obtain ⟨A,h⟩ := u.mp q
  obtain ⟨μ,mem⟩ := q.exists
  have pos := (limit_nonzero mem).mp (by rintro rfl; exact ne mem)
  obtain ⟨V,fine,w⟩ := mem
  have e := (universal_law hg hs L R).mp h V fine μ w 1 one_pos
  rw [e,one_pow,div_one] at pos
  exact ⟨A,pos,h⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
