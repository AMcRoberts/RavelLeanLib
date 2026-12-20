import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileCompact

/-! # A finite set of volumes for the all-axis and boundary estimates -/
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


def CheckBox (v : Letters d) (i : Fin d) (p : ℕ) (t : WilsonFamily.SeparatedTest d) :=
  (∀ x ∈ tsupport t, FitsCut v i p x) ∨ (ClearSlot i t ∧ SafeSpan i p t)

def CoveredBoxes (g : GaugeGroup) (slope : ℝ) (v : Letters d) (i : Fin d)
    (t : WilsonFamily.SeparatedTest d) :=
  ∃ P : ℕ, Roomy P t ∧ (∀ x ∈ tsupport t, FitsCut v i P x) ∧
    ∀ p < P, (family g slope).suitable p t → CheckBox v i p t

theorem finite_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (single : SingleScale (promote ∘ v) i) (covered : CoveredBoxes g slope (promote ∘ v) i t) :
    Tight g slope m o v t := by
  obtain ⟨P,roomy,big,earlier⟩ := covered
  let w := promote ∘ v
  have control (r : ℝ) (rp : 0 < r) (sm : r ≤ traceRadius) :
      ∀ᶠ K : ℕ in atTop, ∀ᶠ j in atTop, ∀ p,
        (∀ x ∈ tsupport t, AnyCut w i p r x) → tailMass g slope v t K (m j) p = 0 := by
    obtain ⟨A,cap⟩ := any_bound hg hs single rp sm
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop A] with K hi
    filter_upwards [hm.tendsto_atTop.eventually cap,hm.tendsto_atTop.eventually
      (compression hg hs v)] with j f cmp p ok
    refine Finset.sum_eq_zero fun z _ => ?_
    split
    · next high =>
      have e : Recut.testWeights g slope t (m j) p z = 0 := by
        by_contra nz
        have y : t (locate (family g slope) (m j) p z) ≠ 0 :=
          fun h => nz (mul_eq_zero_of_right _ h)
        exact high.not_ge ((cmp p z).trans ((f p z (ok _ (subset_tsupport _ y))).trans hi))
      rw [contribution,e,zero_mul,norm_zero]
    rfl
  obtain ⟨r,rp,sm,good⟩ := compact_cut big
  have more (p) (hp : P ≤ p) : ∀ x ∈ tsupport t, AnyCut w i p r x :=
    fun x hx => grow_cut rp sm roomy hx (good x hx) hp
  constructor
  · intro p fit ε ep
    rcases lt_or_ge p P with lt|ge
    · rcases earlier p lt fit with all|⟨clear,safe⟩
      · obtain ⟨a,ap,small,q⟩ := compact_cut all
        exact (control a ap small).mono fun _ h => h.mono fun _ z => (z p q).trans_le ep.le
      exact fixed_tight hg hs hm single fit clear safe ε ep
    exact (control r rp sm).mono fun _ h => h.mono fun _ z => (z p (more p ge)).trans_le ep.le
  intro ε ep
  filter_upwards [control r rp sm] with K h
  filter_upwards [ho.tendsto_atTop.eventually_ge_atTop P] with l hl
  exact h.mono fun _ z => (z _ (more _ hl)).trans_le ep.le

theorem end_boxes (g : GaugeGroup) (slope : ℝ) (v : Letters d) (edge : EndSupport i t)
    (width : ∀ p, (family g slope).suitable p t → WithinHalf i p t) :
    CoveredBoxes g slope v i t := by
  obtain ⟨P,h⟩ := roomy_exists t
  refine ⟨P,h,?_,fun p _ fit => .inr ⟨clear_end edge,(span_iff edge).mpr (width p fit)⟩⟩
  obtain ⟨r,rp,small,gap⟩ := end_margin edge
  have short (x) (hx : x ∈ tsupport t) (j) (_ : j ≠ i) :
      |x j timeAxis - x i timeAxis| ≤ (P:ℝ)+1 := by
    have a := abs_le.mp (h x hx j timeAxis)
    have b := abs_le.mp (h x hx i timeAxis)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) P],
      by linarith [Nat.cast_nonneg (α := ℝ) P]⟩
  intro x hx
  exact ⟨r,rp,timeAxis,.inl rfl,by rw [along_self]; exact end_fits edge small gap short x hx⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.finite_tight
