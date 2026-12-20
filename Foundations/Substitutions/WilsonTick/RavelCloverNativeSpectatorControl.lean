import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpectatorArc

/-! # Only configurations outside every available half-box can carry high amplitudes -/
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

def EndSupport (i : Fin d) (t : WilsonFamily.SeparatedTest d) :=
  ∀ x ∈ tsupport t, (∀ j ≠ i, x i timeAxis < x j timeAxis) ∨
    (∀ j ≠ i, x j timeAxis < x i timeAxis)

theorem end_margin (edge : EndSupport i t) :
    ∃ r, 0 < r ∧ r ≤ traceRadius ∧ ∀ x ∈ tsupport t, ∀ j ≠ i,
      2*r ≤ |x j timeAxis - x i timeAxis| := by
  have small (j : Fin d) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ tsupport t, j ≠ i →
      2*r ≤ |x j timeAxis - x i timeAxis| := by
    by_cases ne : j = i
    · exact Eventually.of_forall fun _ _ _ k => (k ne).elim
    by_cases e : (tsupport t).Nonempty
    · have c : Continuous (fun x : Points d => |x j timeAxis - x i timeAxis|) := by fun_prop
      obtain ⟨y,hy,lo⟩ := t.hasCompactSupport.isCompact.exists_isMinOn e c.continuousOn
      have pos : 0 < |y j timeAxis - y i timeAxis| := by
        rcases edge y hy with h|h
        · exact abs_pos.mpr (sub_pos.mpr (h j ne)).ne'
        exact abs_pos.mpr (sub_neg.mpr (h j ne)).ne
      filter_upwards [Ioc_mem_nhdsGT (half_pos pos)] with r hr x hx _
      exact (show 2*r ≤ |y j timeAxis - y i timeAxis| by linarith [hr.2]).trans (lo hx)
    exact Eventually.of_forall fun _ _ hx _ => (e ⟨_,hx⟩).elim
  obtain ⟨r,h,all⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc 0 traceRadius from
    Ioc_mem_nhdsGT radius_pos).and (eventually_all.mpr small)).exists
  exact ⟨r,h.1,h.2,fun x hx j => all j x hx⟩

theorem end_fits (edge : EndSupport i t) {r : ℝ} (fit : r ≤ traceRadius)
    (gap : ∀ x ∈ tsupport t, ∀ j ≠ i, 2*r ≤ |x j timeAxis - x i timeAxis|)
    (short : ∀ x ∈ tsupport t, ∀ j ≠ i, |x j timeAxis - x i timeAxis| ≤ (p:ℝ)+1) :
    InArc i t p r := by
  intro x hx
  apply end_arc fit le_rfl
  rcases edge x hx with h|h
  · left
    intro j ne
    have a := gap x hx j ne
    have b := short x hx j ne
    rw [abs_of_pos (sub_pos.mpr (h j ne))] at a b
    exact ⟨a,b⟩
  · right
    intro j ne
    have a := gap x hx j ne
    have b := short x hx j ne
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (h j ne))] at a b
    exact ⟨a,b⟩

theorem end_outer (edge : EndSupport i t) (ho : StrictMono o) :
    ∃ r, 0 < r ∧ r ≤ traceRadius ∧ ∀ᶠ j in atTop, InArc i t (o j) r := by
  obtain ⟨r,rp,fit,gap⟩ := end_margin edge
  refine ⟨r,rp,fit,?_⟩
  have small (j : Fin d) : ∀ᶠ k in atTop, ∀ x ∈ tsupport t,
      |x j timeAxis - x i timeAxis| ≤ (o k:ℝ)+1 := by
    obtain ⟨B,b⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      (show Continuous (fun x : Points d => x j timeAxis - x i timeAxis) by fun_prop).continuousOn
    filter_upwards [(tendsto_natCast_atTop_atTop.comp ho.tendsto_atTop).eventually_ge_atTop B]
      with k hk x hx
    change B ≤ (o k:ℝ) at hk
    exact (b x hx).trans (by linarith)
  filter_upwards [eventually_all.mpr small] with k h
  exact end_fits edge fit gap (fun x hx j _ => h j x hx)

theorem end_cover (edge : EndSupport i t) (ho : StrictMono o)
    (short : ∀ p, (family g slope).suitable p t → ∀ x ∈ tsupport t, ∀ j ≠ i,
      |x j timeAxis - x i timeAxis| ≤ (p:ℝ)+1) :
    ArcCover g slope o i t := by
  obtain ⟨r,rp,fit,gap⟩ := end_margin edge
  exact ⟨fun p hp => ⟨r,rp,fit,end_fits edge fit gap (short p hp)⟩,end_outer edge ho⟩

theorem exclude_arc (hg : g.IsSimple) (hs : 0 < slope)
    (single : SingleScale (promote ∘ v) i) {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p d,
      (K:ℝ) < ‖entry g slope v N p z‖ →
        ¬ HalfArc i p r (locate (family g slope) N p z) := by
  obtain ⟨B,b⟩ := arc_bound hg hs single rp fit
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with K hi
  filter_upwards [b,compression hg hs v] with N cap cmp p z high place
  exact high.not_ge ((cmp p z).trans ((cap p z place).trans hi))

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
