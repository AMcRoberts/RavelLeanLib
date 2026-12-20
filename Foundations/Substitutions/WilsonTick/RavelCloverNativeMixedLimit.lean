import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedSupport

/-! # Tightness of every temporally separated pair on the uncut Wilson law -/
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

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


theorem support_tight (hm : StrictMono m) {d : ℕ} (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (P : ℕ → ℝ → Prop)
    (fixed : ∀ p, (family g slope).suitable p t → ∃ r, 0 < r ∧ r ≤ traceRadius ∧ P p r)
    (outer : ∃ r, 0 < r ∧ r ≤ traceRadius ∧ ∀ᶠ i in atTop, P (o i) r)
    (bound : ∀ r, 0 < r → r ≤ traceRadius →
      ∃ B : ℝ, ∀ᶠ N in atTop, ∀ p, P p r → ∀ z : Sites g slope N p d,
        Recut.testWeights g slope t N p z ≠ 0 → ‖entry g slope v N p z‖ ≤ B) :
    Tight g slope m o v t := by
  have vanish (r) (rp : 0 < r) (fit : r ≤ traceRadius) :
      ∀ᶠ K : ℕ in atTop, ∀ᶠ j in atTop, ∀ p, P p r → tailMass g slope v t K (m j) p = 0 := by
    obtain ⟨B,b⟩ := bound r rp fit
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with K large
    filter_upwards [hm.tendsto_atTop.eventually b] with j h p hp
    apply Finset.sum_eq_zero
    intro z _
    by_cases e : Recut.testWeights g slope t (m j) p z = 0
    · simp [contribution,e]
    exact if_neg (not_lt_of_ge ((h p hp z e).trans large))
  constructor
  · intro p hp ε ep
    obtain ⟨r,rp,fit,h⟩ := fixed p hp
    exact (vanish r rp fit).mono fun _ e => e.mono fun _ l => (l p h).trans_le ep.le
  intro ε ep
  obtain ⟨r,rp,fit,good⟩ := outer
  exact (vanish r rp fit).mono fun _ e => good.mono fun i h =>
    e.mono fun _ l => (l (o i) h).trans_le ep.le

theorem time_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (v : Letters 2) (t : WilsonFamily.SeparatedTest 2) (ht : apartTime t) :
    Tight g slope m o v t := by
  by_contra bad
  obtain ⟨can,_⟩ := reduce_failure hg hs hm ho bad
  have scaled : ∃ i, Scaled ((promote ∘ v) i) := can.2.2.1
  apply bad
  apply tight_mono hm (compression hg hs v)
  apply support_tight hm _ t (fun p r => ∀ x ∈ tsupport t, r ≤ clockRadius p x)
    (fun _ h => fixed_floor ht h) (outer_floor ht ho)
  intro r rp fit
  obtain ⟨B,b⟩ := mixed_cap hg hs _ can.2.1 scaled rp fit
  exact ⟨B,b.mono fun N h p hp z nz => h p z (support_gap hp nz)⟩

theorem time_limit (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    {D : Answers} (h : Recovering g slope m o D)
    (v : Fin 2 → Token) (t : WilsonFamily.SeparatedTest 2) (ht : apartTime t) :
    ReadLimit g slope m o v (extend D v) t :=
  extend_read hs ho h v t fun a _ => tight_quiet (time_tight hg hs hm ho a t ht)

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.time_limit
