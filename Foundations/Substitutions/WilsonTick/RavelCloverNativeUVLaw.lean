import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVPoint

import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVDirect

/-! # Exact interval criterion on the spectral measure constructed from Wilson readings -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

theorem trace_shape (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) : Shape G := by
  obtain ⟨cut,hn,_,_,read,_⟩ := R
  refine ⟨?_,fun _ hx _ _ le => (limit_order L hs hx le).2,
    fun _ ht => (limit_order L hs ht le_rfl).1,fun _ ht fit => limit_cap L ht fit hg hs⟩
  apply ContinuousOn.congr (f := energyRead ρ)
  · exact fun t ht => (energyRead_continuous hn cut ht).continuousWithinAt
  exact fun t ht => read t ht

theorem criterion (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (A : ℝ) :
    UVRead G A ↔ UVRead (charge G) (squareFraction * (A/8)) :=
  ⟨direct (trace_shape hg hs L R),recover (trace_shape hg hs L R)⟩

theorem calibrate (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {b : ℝ} (bp : 0 < b)
    (lim : UVRead (charge G) b) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ N in atTop, ∀ p n, (8*b/squareFraction)*axial g slope c N p n =
         target g * read g slope N p n) ∧ UVRead (fun t => c^2*G t) (target g) := by
  let A := 8*b/squareFraction
  have hp := squareFraction_pos
  have ap : 0 < A := by unfold A; positivity
  have q : UVRead G A := (criterion hg hs L R A).mpr (by
    rw [show squareFraction * (A/8) = b by unfold A; field_simp]
    exact lim)
  have tg : 0 < target g := Wick.amplitude_positive hg
  let c := Real.sqrt (target g/A)
  have cp : 0 < c := by unfold c; positivity
  have eq : c^2 * A = target g := by
    unfold c
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ ap.ne']
  refine ⟨c,cp,?_,?_⟩
  · filter_upwards [axial_eq hg hs] with N h p n
    rw [h,← eq]
    unfold A
    ring
  unfold UVRead at *
  have l := q.const_mul (c^2)
  rw [eq] at l
  exact l.congr fun t => mul_left_comm _ _ _

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.calibrate
