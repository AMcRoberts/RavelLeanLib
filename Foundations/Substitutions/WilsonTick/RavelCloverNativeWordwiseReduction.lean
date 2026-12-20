import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwisePair

/-! # The remaining basis words after the normalized and bounded sectors -/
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

def Candidate {d : ℕ} (a : Letters d) (t : WilsonFamily.SeparatedTest d) :=
  2 ≤ d ∧ (∀ i, a i ≠ some none) ∧
    (∃ i, a i = none ∨ a i = traceLetter) ∧
    (d = 2 → ∃ i, a i ≠ none) ∧
    (∀ h : d = 2, (∀ i, a i = traceLetter) → ¬ apartTime (h ▸ t))

theorem reduce_failure (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    {a : Letters d} {t : WilsonFamily.SeparatedTest d} (bad : ¬ Tight g slope m o a t) :
    Candidate (promote ∘ a) t ∧ Visible g slope m o (promote ∘ a) t := by
  have fail : ¬ Tight g slope m o (promote ∘ a) t :=
    fun h => bad (tight_mono hm (compression hg hs a) h)
  have large : 2 ≤ d := by
    by_contra! small
    exact bad (low_order hg hs hm a t (by omega))
  have canon (i) : (promote ∘ a) i ≠ some none := by
    rw [Function.comp_apply]
    rcases a i with _|(_|x) <;> simp [promote]
  refine ⟨⟨large,canon,?_,?_,?_⟩,(lose_iff hm (by omega)).mp fail⟩
  · by_contra! pure
    have ex (i) : ∃ u, (promote ∘ a) i = plaq u := by
      have p := pure i
      have c := canon i
      generalize (promote ∘ a) i = l at *
      rcases l with _|(_|(_|u))
      · exact (p.1 rfl).elim
      · exact (c rfl).elim
      · exact (p.2 rfl).elim
      · exact ⟨u,rfl⟩
    choose f hf using ex
    have eq : promote ∘ a = plaq ∘ f := funext hf
    rw [eq] at fail
    exact fail (plaq_only g slope hm f t)
  · intro h
    subst d
    by_contra! all
    rw [funext all] at fail
    exact fail (clover_two hg hs hm ho t)
  · intro h all ht
    subst d
    rw [funext all] at fail
    exact fail (trace_two hg hs hm ho t ht)

theorem coefficient_loss (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) {D : Answers} (h : Recovering g slope m o D)
    {v : Fin d → Token} {t : WilsonFamily.SeparatedTest d}
    (miss : ¬ ReadLimit g slope m o v (extend D v) t) :
    ∃ a : Letters d, weight v a ≠ 0 ∧ ¬ Quiet g slope m o a t ∧ Visible g slope m o a t ∧
      Candidate (promote ∘ a) t ∧ Visible g slope m o (promote ∘ a) t := by
  have no : ¬ ∀ a, weight v a ≠ 0 → Quiet g slope m o a t :=
    fun u => miss (extend_read hs ho h v t u)
  push Not at no
  obtain ⟨a,nonzero,noise⟩ := no
  have fail : ¬ Tight g slope m o a t := fun h => noise (tight_quiet h)
  have z := reduce_failure hg hs hm ho fail
  exact ⟨a,nonzero,noise,(lose_iff hm (lt_of_lt_of_le (by decide : 0 < 2) z.1.1)).mp fail,z⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
