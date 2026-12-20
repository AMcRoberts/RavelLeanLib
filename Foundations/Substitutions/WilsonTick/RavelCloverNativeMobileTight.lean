import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileThin

/-! # Removing the long-span exclusion whenever the spectators fit on a semicircle -/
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


variable {i : Fin d} {v : Letters d} {t : WilsonFamily.SeparatedTest d}


def WithinHalf (i : Fin d) (p : ℕ) (t : WilsonFamily.SeparatedTest d) :=
  ∀ x ∈ tsupport t, ∀ j ≠ i, ∀ k ≠ i,
    |x j timeAxis - x k timeAxis| ≤ (p:ℝ)+1

theorem offset_difference (edge : EndSupport i t) {x : Points d} (mem : x ∈ tsupport t)
    {j k : Fin d} (hj : j ≠ i) (hk : k ≠ i) :
    offset i p x j - offset i p x k = x j timeAxis - x k timeAxis := by
  have h : turn i j x = turn i k x := by
    unfold turn deltaTime
    rcases edge x mem with e|e
    · rw [if_neg (not_lt_of_ge (sub_pos.mpr (e j hj)).le),
        if_neg (not_lt_of_ge (sub_pos.mpr (e k hk)).le)]
    rw [if_pos (sub_neg.mpr (e j hj)),if_pos (sub_neg.mpr (e k hk))]
  unfold offset deltaTime
  rw [h]
  ring

theorem span_iff (edge : EndSupport i t) : SafeSpan i p t ↔ WithinHalf i p t := by
  constructor
  · intro safe x mem j hj k hk
    rw [← offset_difference (p := p) edge mem hj hk]
    exact abs_le.mpr ⟨by linarith [safe x mem k hk j hj],by linarith [safe x mem j hj k hk]⟩
  intro widths x mem j hj k hk
  have w := (abs_le.mp (widths x mem j hj k hk)).2
  linarith [offset_difference (p := p) edge mem hj hk]

theorem outer_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (single : SingleScale (promote ∘ v) i) (edge : EndSupport i t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ᶠ l in atTop, ∀ᶠ j in atTop,
      tailMass g slope v t K (m j) (o l) ≤ ε := by
  obtain ⟨r,rp,rs,h⟩ := end_outer edge ho
  intro ε ep
  filter_upwards [exclude_arc hg hs single rp rs] with K ev
  filter_upwards [h] with l good
  filter_upwards [hm.tendsto_atTop.eventually ev] with j ban
  apply le_trans _ ep.le
  apply le_of_eq
  refine Finset.sum_eq_zero fun z _ => ?_
  split
  · next high =>
    have e : Recut.testWeights g slope t (m j) (o l) z = 0 := by
      by_contra nz
      apply ban (o l) z high
      apply good
      apply subset_tsupport
      intro zero
      exact nz (mul_eq_zero_of_right _ zero)
    rw [contribution,e,zero_mul,norm_zero]
  · rfl

theorem mobile_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (single : SingleScale (promote ∘ v) i) (edge : EndSupport i t)
    (width : ∀ p, (family g slope).suitable p t → WithinHalf i p t) :
    Tight g slope m o v t :=
  ⟨fun p hp => fixed_tight hg hs hm single hp (clear_end edge) ((span_iff edge).mpr (width p hp)),
    outer_tight hg hs hm ho single edge⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.mobile_tight
