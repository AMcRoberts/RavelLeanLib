import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseDensity

/-! # Only nonzero coefficients need to carry a Wilson tail -/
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

variable {D : Answers}

theorem weighted (h : Recovering g slope m o D) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (a : Letters d)
    (ok : weight v a ≠ 0 → Quiet g slope m o a t) :
    Integrable (fun x => t x * (weight v a * D d a x)) volume ∧
    ∃ row : ℕ → ℂ,
      (∀ p, (family g slope).suitable p t →
        Tendsto (fun j => weight v a * full g slope (basis ∘ a) t (m j) p) atTop (𝓝 (row p))) ∧
      Tendsto (fun l => row (o l)) atTop (𝓝 (∫ x, t x * (weight v a * D d a x))) := by
  by_cases e : weight v a = 0
  · refine ⟨by simp [e],fun _ => 0,fun _ _ => ?_,?_⟩ <;> simp [e]
  obtain ⟨i,_,row,mesh,vol⟩ := (h d a).2 t (ok e)
  simp_rw [mul_left_comm (t _) (weight v a),integral_const_mul]
  exact ⟨i.const_mul _,fun p => weight v a * row p,fun p hp =>
    (mesh p hp).const_mul _,vol.const_mul _⟩

theorem extend_read (hs : 0 < slope) (ho : StrictMono o) (h : Recovering g slope m o D)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    (ok : ∀ a, weight v a ≠ 0 → Quiet g slope m o a t) :
    ReadLimit g slope m o v (extend D v) t := by
  have all := fun a => weighted h v t a (ok a)
  choose row mesh vol using fun a => (all a).2
  have fit : ∀ᶠ j in atTop, (family g slope).suitable (o j) t :=
    (box_eventually (probe t) ho).mono fun _ hp => (box_iff _ _ _ _).mpr hp
  unfold ReadLimit extend
  simp_rw [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun a _ => (all a).1),fit,fun p => ∑ a, row a p,?_,?_⟩
  · intro p hp
    simp_rw [expand_full hs v]
    exact tendsto_finsetSum _ fun a _ => mesh a p hp
  rw [integral_finsetSum _ (fun a _ => (all a).1)]
  exact tendsto_finsetSum _ fun a _ => vol a

theorem all_or_basis (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (h : Recovering g slope m o D) :
    (refineWilsonMesh (family g slope) m hm).Converges o (fun v => extend D v) ∨
      ∃ n, ∃ a : Letters n, ∃ t : WilsonFamily.SeparatedTest n, ¬ Quiet g slope m o a t := by
  classical
  by_cases b : ∃ n, ∃ a : Letters n, ∃ t : WilsonFamily.SeparatedTest n, ¬ Quiet g slope m o a t
  · exact .inr b
  left
  intro n v t
  exact (extend_read hs ho h v t (fun a _ => not_not.mp fun e => b ⟨n,a,t,e⟩)).2

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
