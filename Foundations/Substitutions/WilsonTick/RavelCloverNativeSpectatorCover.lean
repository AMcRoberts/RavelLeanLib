import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpectatorControl

/-! # Endpoint words can lose mass only in a fixed box with a long time span -/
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

def LongBox (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (i : Fin d) (v : Letters d)
    (t : WilsonFamily.SeparatedTest d) :=
  ∃ p, (family g slope).suitable p t ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ᶠ j in atTop,
      Bite g slope v t ε δ K (m j) p ∧
      ∃ z : Sites g slope (m j) p d,
        let y := locate (family g slope) (m j) p z
        t y ≠ 0 ∧ (K:ℝ) < ‖entry g slope v (m j) p z‖ ∧
          ∃ l ≠ i, (p:ℝ)+1 < |y l timeAxis - y i timeAxis|

theorem bite_site {ε δ : ℝ} (ep : 0 < ε)
    (h : Bite g slope v t ε δ K N p) :
    ∃ z : Sites g slope N p d, t (locate (family g slope) N p z) ≠ 0 ∧
      (K:ℝ) < ‖entry g slope v N p z‖ := by
  obtain ⟨S,hS,_,high⟩ := h
  obtain ⟨z,hz,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (norm_pos_iff.mp (ep.trans high))
  exact ⟨z,fun e => (hS z hz).2 (mul_eq_zero_of_right _ e),(hS z hz).1⟩

theorem long_required (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (visible : Visible g slope m o v t) (single : SingleScale (promote ∘ v) i)
    (edge : EndSupport i t) : LongBox g slope m i v t := by
  obtain ⟨ε,ep,fixed|outer⟩ := visible
  · obtain ⟨p,fit,fail⟩ := fixed
    obtain ⟨r,rp,small,gap⟩ := end_margin edge
    refine ⟨p,fit,ε,ep,fun δ dp K => ?_⟩
    obtain ⟨k,hk,ban⟩ := ((eventually_ge_atTop K).and
      (exclude_arc hg hs single rp small)).exists
    apply (fail δ dp k).mp
    filter_upwards [hm.tendsto_atTop.eventually ban] with j cut bite
    have sub (x : ℝ) (h : (k:ℝ) < x) : (K:ℝ) < x :=
      lt_of_le_of_lt (Nat.cast_le.mpr hk) h
    obtain ⟨z,nz,high⟩ := bite_site ep bite
    obtain ⟨S,hS,size,amp⟩ := bite
    refine ⟨⟨S,fun x hx => ⟨sub _ (hS x hx).1,(hS x hx).2⟩,size,amp⟩,
      z,nz,sub _ high,?_⟩
    let y := locate (family g slope) (m j) p z
    have mem : y ∈ tsupport t := subset_tsupport _ nz
    by_contra! short
    apply cut p z high
    apply end_arc small le_rfl
    rcases edge y mem with e|e
    · left
      intro l ne
      have lo := gap y mem l ne
      have hi : |y l timeAxis - y i timeAxis| ≤ (p:ℝ)+1 := short l ne
      rw [abs_of_pos (sub_pos.mpr (e l ne))] at lo hi
      exact ⟨lo,hi⟩
    · right
      intro l ne
      have lo := gap y mem l ne
      have hi : |y l timeAxis - y i timeAxis| ≤ (p:ℝ)+1 := short l ne
      rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (e l ne))] at lo hi
      exact ⟨lo,hi⟩
  obtain ⟨r,rp,small,cover⟩ := end_outer edge ho
  obtain ⟨k,ban⟩ := (exclude_arc hg hs single rp small).exists
  obtain ⟨l,bad,good⟩ := ((outer 1 one_pos k).and_eventually cover).exists
  obtain ⟨j,bite,no⟩ := (bad.and_eventually (hm.tendsto_atTop.eventually ban)).exists
  obtain ⟨z,nz,high⟩ := bite_site ep bite
  exact (no _ z high (good _ (subset_tsupport _ nz))).elim

theorem spectator_limit (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o) {D : Answers} (h : Recovering g slope m o D)
    (w : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    (cover : ∀ a, weight w a ≠ 0 → ∃ i, SingleScale (promote ∘ a) i ∧ EndSupport i t ∧
      ∀ p, (family g slope).suitable p t → ∀ x ∈ tsupport t, ∀ j ≠ i,
        |x j timeAxis - x i timeAxis| ≤ (p:ℝ)+1) :
    ReadLimit g slope m o w (extend D w) t := by
  apply extend_read hs ho h
  intro a nonzero
  obtain ⟨i,single,edge,short⟩ := cover a nonzero
  exact tight_quiet (tight_mono hm (compression hg hs a)
    (arc_tight hg hs hm single (end_cover edge ho short)))

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.spectator_limit
