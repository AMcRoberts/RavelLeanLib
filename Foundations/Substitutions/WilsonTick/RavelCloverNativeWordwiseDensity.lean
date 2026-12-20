import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseRecover

/-! # Compatible densities for separately controlled coefficients -/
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

theorem density (ho : StrictMono o) (h : Recorded g slope m o r H)
    (v : Letters d) :
    ∃ G : Points d → ℂ, Measurable G ∧ ∀ t : WilsonFamily.SeparatedTest d,
      Quiet g slope m o v t → ReadLimit g slope m o (basis ∘ v) G t := by
  let I := {t : WilsonFamily.SeparatedTest d // Quiet g slope m o v t}
  choose A localH using fun t : I => local_quiet ho h v t.val t.property
  obtain ⟨G,meas,matchG⟩ := glue (fun t : I => t.val) A localH
  refine ⟨G,meas,fun t good => ?_⟩
  let i : I := ⟨t,good⟩
  have eq : (fun x => t x * G x) =ᵐ[volume] A i := matchG i
  apply remove_clip ho h good ((L1.integrable_coeFn (A i)).congr eq.symm)
  rw [integral_congr_ae eq]
  exact (localH i).2

abbrev Answers := ∀ n, Letters n → Points n → ℂ

def Recovering (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (D : Answers) :=
  ∀ n, ∀ a : Letters n, Measurable (D n a) ∧ ∀ t : WilsonFamily.SeparatedTest n,
    Quiet g slope m o a t → ReadLimit g slope m o (basis ∘ a) (D n a) t

def extend (D : Answers) (v : Fin d → Token) (x : Points d) :=
  ∑ a, weight v a * D d a x

theorem expand_full (hs : 0 < slope) (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    (N p : ℕ) :
    full g slope v t N p =
      ∑ a, weight v a * full g slope (basis ∘ a) t N p := by
  simp_rw [full_sum,expand_moment hs N p v,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring_nf; rfl

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
