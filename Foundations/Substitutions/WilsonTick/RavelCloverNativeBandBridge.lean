import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandAssembly

/-! # Ordered convergence with the original lattice tests at all arities -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}

def ReadLimit (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Fin d → Token) (G : Points d → ℂ) (t : WilsonFamily.SeparatedTest d) :=
  Integrable (fun x => t x * G x) volume ∧
    (∀ᶠ a in atTop, (family g slope).suitable (o a) t) ∧
    ∃ row : ℕ → ℂ,
      (∀ p, (family g slope).suitable p t →
        Tendsto (fun j => full g slope v t (m j) p) atTop (𝓝 (row p))) ∧
      Tendsto (fun a => row (o a)) atTop (𝓝 (∫ x, t x * G x))

theorem shared_density (hs : 0 < slope) (ho : StrictMono o) (h : Resolved g slope m o r H)
    (v : Fin d → Token) :
    ∃ G : Points d → ℂ, Measurable G ∧ ∀ t : WilsonFamily.SeparatedTest d,
      ¬ Obstruction g slope m o v t →
        ReadLimit g slope m o v G t ∧
        Tendsto (fun K => ∫ x, t x * combine H v K x) atTop (𝓝 (∫ x, t x * G x)) := by
  let I := {t : WilsonFamily.SeparatedTest d // ¬ Obstruction g slope m o v t}
  choose A localH using fun t : I => quiet_read hs ho h v t.val t.property
  obtain ⟨G,meas,matchG⟩ := glue (fun t : I => t.val) A localH
  refine ⟨G,meas,fun t good => ?_⟩
  let i : I := ⟨t,good⟩
  have eq : (fun x => t x * G x) =ᵐ[volume] A i := matchG i
  have lim : Tendsto (fun K => ∫ x, t x * combine H v K x) atTop (𝓝 (∫ x, t x * G x)) := by
    rw [integral_congr_ae eq]
    exact (localH i).2
  have tail := quiet_tail hs good
  obtain ⟨fit,row,z,mesh,vol,last⟩ := recovery ho h tail
  have zz := tendsto_nhds_unique last lim
  rw [zz] at vol
  exact ⟨⟨(L1.integrable_coeFn (A i)).congr eq.symm,fit,row,fun p hp => (mesh p hp).1,vol⟩,lim⟩

abbrev Functions := ∀ d : ℕ, (Fin d → Token) → Points d → ℂ

def Converging (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (H : Densities) (D : Functions) :=
  ∀ d, ∀ v : Fin d → Token, Measurable (D d v) ∧ ∀ t : WilsonFamily.SeparatedTest d,
    ¬ Obstruction g slope m o v t →
      ReadLimit g slope m o v (D d v) t ∧
      Tendsto (fun K => ∫ x, t x * combine H v K x) atTop (𝓝 (∫ x, t x * D d v x))

theorem wilson_or_obstruction (hm : StrictMono m) {D : Functions}
    (h : Converging g slope m o H D) :
    (refineWilsonMesh (family g slope) m hm).Converges o (fun {n} v => D n v) ∨
    ∃ n, ∃ v : Fin n → Token, ∃ t : WilsonFamily.SeparatedTest n, Obstruction g slope m o v t := by
  classical
  by_cases b : ∃ n, ∃ v : Fin n → Token, ∃ t : WilsonFamily.SeparatedTest n, Obstruction g slope m o v t
  · exact .inr b
  left
  intro n v t
  exact ((h n v).2 t (fun c => b ⟨n,v,t,c⟩)).1.2

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.wilson_or_obstruction
