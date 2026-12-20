import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandGlobal

/-! # Signed witnesses on the original Wilson lattice for loss of a common density -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}

def Shells (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ∃ K ≥ k, ∃ L ≥ k,
    ∃ u : Points d → ℂ, ∃ c : Continuous u, (∀ x, ‖u x‖ ≤ 1) ∧
      ∃ᶠ a in atTop, ∃ᶠ j in atTop,
        ε < ‖kernelSmear (retained g slope v K) (m j) (o a) (rotate t u c) -
          kernelSmear (retained g slope v L) (m j) (o a) (rotate t u c)‖

def Obstruction (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :=
  Concentration g slope m o t ∧ (Escape g slope m o v t ∨ Shells g slope m o v t)

theorem quiet_read (hs : 0 < slope) (ho : StrictMono o) (h : Resolved g slope m o r H)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    (good : ¬ Obstruction g slope m o v t) :
    ∃ u : Patch d, LocalRead (combine H v) t u := by
  by_cases b : Concentration g slope m o t
  · have q : ¬ Shells g slope m o v t := fun e => good ⟨b,.inr e⟩
    unfold Shells at q
    push Not at q
    apply read_of_cauchy h v t
    intro ε ep
    obtain ⟨k,quiet⟩ := q (ε/2) (half_pos ep)
    refine ⟨k,fun K hK L hL => lt_of_le_of_lt ?_ (half_lt_self ep)⟩
    have base (j : ℕ) : Integrable (fun x => t x * combine H v j x) volume :=
      ((h d v j).2 (probe t)).1
    apply continuous_phase_bound ((base K).sub (base L))
    intro u c hu
    let w := rotate t u c
    have lim (k : ℕ) := ((h d v k).2 w).2
    have eq : (fun x => u x * ((fun x => t x * combine H v K x) -
        (fun x => t x * combine H v L x)) x) =
        (fun x => w x * combine H v K x - w x * combine H v L x) := by
      funext x
      simp only [Pi.sub_apply,mul_sub,← mul_assoc]
      rfl
    rw [eq,integral_sub ((h d v K).2 w).1 ((h d v L).2 w).1]
    apply le_of_tendsto (((lim K).2.sub (lim L).2).norm)
    filter_upwards [quiet K hK L hL u c hu,box_eventually w ho] with a ha ok
    exact le_of_tendsto (((lim K).1 _ ok).sub ((lim L).1 _ ok)).norm ha
  · exact local_read hs ho h v t b

theorem quiet_tail (hs : 0 < slope) {v : Fin d → Token} {t : WilsonFamily.SeparatedTest d}
    (good : ¬ Obstruction g slope m o v t) : SmallTail g slope m o v t :=
  (tail_cases g slope m o v t).resolve_left (fun e => good ⟨escape_concentration hs e,.inl e⟩)

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
