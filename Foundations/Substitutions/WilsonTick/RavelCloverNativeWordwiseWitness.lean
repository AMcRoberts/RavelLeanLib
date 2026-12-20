import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseSparse

/-! # Characterization by arbitrarily light signed subsets at the original volumes -/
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

variable {v : Letters d} {t : WilsonFamily.SeparatedTest d}

def Visible (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (a : Letters d) (t : WilsonFamily.SeparatedTest d) :=
  ∃ ε : ℝ, 0 < ε ∧
    ((∃ p, (family g slope).suitable p t ∧ ∀ δ : ℝ, 0 < δ → ∀ K : ℕ,
      ∃ᶠ j in atTop, Bite g slope a t ε δ K (m j) p) ∨
    (∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ᶠ i in atTop, ∃ᶠ j in atTop,
      Bite g slope a t ε δ K (m j) (o i)))

theorem lose_iff (hm : StrictMono m) (hd : 0 < d) :
    ¬ Tight g slope m o v t ↔ Visible g slope m o v t := by
  have detect {ε δ : ℝ} (ep : 0 < ε) (dp : 0 < δ) (k : ℕ) :
      ∀ᶠ K : ℕ in atTop, ∀ᶠ j in atTop, ∀ p,
        ε < tailMass g slope v t K (m j) p → Bite g slope v t (ε/4) δ k (m j) p := by
    filter_upwards [eventually_ge_atTop k,tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*ε/δ)]
      with K hk high
    filter_upwards [hm.tendsto_atTop.eventually (atoms g slope hd t dp)] with j tiny p bad
    obtain ⟨S,h,w,pay⟩ := extract ep dp (tiny p) high bad
    exact ⟨S,fun x hx => ⟨lt_of_le_of_lt (Nat.cast_le.mpr hk) (h x hx).1,(h x hx).2⟩,w,pay⟩
  constructor
  · intro h
    unfold Tight at h
    rw [not_and_or] at h
    rcases h with h|h
    · push Not at h
      obtain ⟨p,fit,ε,ep,fail⟩ := h
      refine ⟨ε/4,by positivity,.inl ⟨p,fit,fun δ dp k => ?_⟩⟩
      obtain ⟨K,bad,q⟩ := (fail.and_eventually (detect ep dp k)).exists
      exact (bad.and_eventually q).mono (fun j h => h.2 p h.1)
    · push Not at h
      obtain ⟨ε,ep,fail⟩ := h
      refine ⟨ε/4,by positivity,.inr fun δ dp k => ?_⟩
      obtain ⟨K,bad,q⟩ := (fail.and_eventually (detect ep dp k)).exists
      exact bad.mono fun i b => (b.and_eventually q).mono fun j h => h.2 (o i) h.1
  rintro ⟨ε,ep,bad⟩ good
  have step (K : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ N p, tailMass g slope v t K N p ≤ ε/2 →
      ¬ Bite g slope v t ε δ 0 N p := by
    let δ := ε/2 / ((K:ℝ)+1)
    have dp : 0 < δ := by unfold δ; positivity
    refine ⟨δ,dp,?_⟩
    rintro N p bd ⟨S,_,light,pay⟩
    have h := pay.trans_le (subset_bound g slope v t K N p S)
    have e : ((K:ℝ)+1)*δ = ε/2 := by unfold δ; field_simp
    linarith only [h,bd,e,dp,mul_le_mul_of_nonneg_left light (Nat.cast_nonneg (α := ℝ) K)]
  rcases bad with ⟨p,fit,fail⟩|fail
  · obtain ⟨K,b⟩ := (good.1 p fit (ε/2) (half_pos ep)).exists
    obtain ⟨δ,dp,h⟩ := step K
    obtain ⟨j,bad,ok⟩ := ((fail δ dp 0).and_eventually b).exists
    exact h _ _ ok bad
  obtain ⟨K,b⟩ := (good.2 (ε/2) (half_pos ep)).exists
  obtain ⟨δ,dp,h⟩ := step K
  obtain ⟨i,f,ok⟩ := ((fail δ dp 0).and_eventually b).exists
  obtain ⟨j,bad,calm⟩ := (f.and_eventually ok).exists
  exact h _ _ calm bad

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
