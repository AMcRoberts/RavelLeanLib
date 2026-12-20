import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileRaw

/-! # A fourth-power estimate on the entire omitted boundary at fixed volume -/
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


theorem tilted_sum {A B : ℝ} (ap : 0 < A) (bp : 0 < B)
    (raw : ∀ z : Sites g slope N p d, ‖entry g slope v N p z‖ ≤ A*((N:ℝ)+2)^4)
    (flat : ∀ z : Sites g slope N p d, (K:ℝ) < ‖entry g slope v N p z‖ →
      ‖t (locate (family g slope) N p z)‖ ≤ B/((N:ℝ)+2)^8) :
    tailMass g slope v t K N p ≤ (2*((p:ℝ)+1))^(4*d)*(A*B)/((N:ℝ)+2)^4 := by
  let D := (N:ℝ)+2
  let M := ‖((family g slope).mesh N:ℂ)^(4*d)‖
  have dp : 0 < D := by unfold D; positivity
  have mp : 0 ≤ M := norm_nonneg _
  refine le_trans (b := ∑ _ : Sites g slope N p d, M * (A*B/D^4)) ?_ ?_
  · refine Finset.sum_le_sum fun z _ => ?_
    split
    · next high =>
      rw [contribution,norm_mul,Recut.testWeights,norm_mul,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ mp
      refine (mul_le_mul (flat z high) (raw z) (norm_nonneg _) (by positivity)).trans_eq ?_
      change B / D^8 * (A*D^4) = _
      field_simp
    positivity
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,show (Fintype.card (Sites g slope N p d):ℝ) * M = _ from rectangle_cost g slope p N d,
    ← mul_div_assoc]

theorem mobile_cost (hg : g.IsSimple) (hs : 0 < slope) (single : SingleScale (promote ∘ v) i)
    (fit : (family g slope).suitable p t) (clear : ClearSlot i t) (safe : SafeSpan i p t) :
    ∃ C > (0:ℝ), ∀ᶠ K in atTop, ∀ᶠ N in atTop,
      tailMass g slope v t K N p ≤ C/((N:ℝ)+2)^4 := by
  obtain ⟨r,rp,rs,B,bp,h⟩ := mobile_flat fit clear safe
  obtain ⟨A,ap,raw⟩ := single_cap hg hs single
  obtain ⟨E,cap⟩ := mobile_bound hg hs single rp rs
  refine ⟨(2*((p:ℝ)+1))^(4*d)*(A*B),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop E] with K hi
  filter_upwards [raw,cap,h,compression hg hs v] with N cost cover flat cmp
  apply tilted_sum ap bp (fun z => (cmp p z).trans (cost p z))
  exact fun z high => flat _ (fun q => high.not_ge ((cmp p z).trans ((cover p z q).trans hi)))

theorem fixed_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (single : SingleScale (promote ∘ v) i) (fit : (family g slope).suitable p t)
    (clear : ClearSlot i t) (safe : SafeSpan i p t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ᶠ j in atTop,
      tailMass g slope v t K (m j) p ≤ ε := by
  obtain ⟨C,_,h⟩ := mobile_cost hg hs single fit clear safe
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun N : ℕ => C / ((N:ℝ)+2)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp far)
  intro ε ep
  filter_upwards [h] with K hK
  filter_upwards [hm.tendsto_atTop.eventually hK,hm.tendsto_atTop.eventually
    (lim.eventually (gt_mem_nhds ep))] with j small high
  exact small.trans high.le

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.fixed_tight
