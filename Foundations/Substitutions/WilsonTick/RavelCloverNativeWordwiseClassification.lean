import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseExtract

/-! # A common word and a common test across all relative-position scales -/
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

variable {n : ℕ} {a : Letters (n+1)} {t : WilsonFamily.SeparatedTest (n+1)}

def OrbitLoss (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Letters (n+1)) (t : WilsonFamily.SeparatedTest (n+1)) :=
  ∃ ε : ℝ, 0 < ε ∧
    ((∃ p, (family g slope).suitable p t ∧ ∀ δ : ℝ, 0 < δ → ∀ K : ℕ,
      ∃ᶠ j in atTop, OrbitBite g slope v t ε δ K (m j) p) ∨
    (∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ᶠ i in atTop, ∃ᶠ j in atTop,
      OrbitBite g slope v t ε δ K (m j) (o i)))

theorem relative_loss (hs : 0 < slope) (hm : StrictMono m) (hn : 0 < n)
    (h : ¬ Tight g slope m o a t) : OrbitLoss g slope m o a t := by
  have detect {ε δ : ℝ} (ep : 0 < ε) (dp : 0 < δ) (k : ℕ) :
      ∀ᶠ K : ℕ in atTop, ∀ p, ∀ᶠ j in atTop,
        ε < tailMass g slope a t K (m j) p → OrbitBite g slope a t (ε/4) δ k (m j) p := by
    filter_upwards [eventually_ge_atTop k,tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*ε/δ)]
      with K hk high p
    filter_upwards [hm.tendsto_atTop.eventually (orbit_atoms g slope hn t dp p)] with j tiny
    exact extract_orbit hs ep dp hk tiny high
  unfold Tight at h
  rw [not_and_or] at h
  rcases h with h|h
  · push Not at h
    obtain ⟨p,fit,ε,ep,fail⟩ := h
    refine ⟨ε/4,by positivity,.inl ⟨p,fit,fun δ dp k => ?_⟩⟩
    obtain ⟨K,bad,q⟩ := (fail.and_eventually (detect ep dp k)).exists
    exact bad.mp (q p)
  · push Not at h
    obtain ⟨ε,ep,fail⟩ := h
    refine ⟨ε/4,by positivity,.inr fun δ dp k => ?_⟩
    obtain ⟨K,bad,q⟩ := (fail.and_eventually (detect ep dp k)).exists
    exact bad.mono fun i b => b.mp (q (o i))

theorem word_alternative (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) {D : Answers} (h : Recovering g slope m o D) :
    (refineWilsonMesh (family g slope) m hm).Converges o (fun v => extend D v) ∨
      ∃ n : ℕ, 0 < n ∧ ∃ v : Letters (n+1), ∃ t : WilsonFamily.SeparatedTest (n+1),
        ¬ Quiet g slope m o v t ∧ Visible g slope m o v t ∧ OrbitLoss g slope m o v t ∧
        Candidate (promote ∘ v) t ∧ Visible g slope m o (promote ∘ v) t ∧
        OrbitLoss g slope m o (promote ∘ v) t := by
  rcases all_or_basis hs hm ho h with good|⟨d,v,t,bad⟩
  · exact .inl good
  have fail : ¬ Tight g slope m o v t := fun h => bad (tight_quiet h)
  obtain ⟨can,vis⟩ := reduce_failure hg hs hm ho fail
  have big := can.1
  cases d with
  | zero => omega
  | succ n =>
    exact .inr ⟨n,by omega,v,t,bad,(lose_iff hm (by omega)).mp fail,
      relative_loss hs hm (by omega) fail,can,vis,
      relative_loss hs hm (by omega) ((lose_iff hm (by omega)).mpr vis)⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.word_alternative
