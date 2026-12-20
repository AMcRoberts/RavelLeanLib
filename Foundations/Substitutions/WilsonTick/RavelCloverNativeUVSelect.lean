import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVMeasure

/-! # One ordinary subsequence works for all moving positive times -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {N p : ℕ → ℕ} {r : ℕ → ℝ}


theorem rational_times {U : Filter ℕ} [U.NeBot] (fine : U ≤ atTop)
    (lim : ∀ t : ℝ, 0 < t → Tendsto (fun i => profile g slope N p r i t) U (𝓝 (G t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ q : ℚ, 0 < (q:ℝ) →
      Tendsto (fun i => profile g slope N p r (φ i) q) atTop (𝓝 (G q)) := by
  let seq (i : ℕ) (q : ℚ) := if 0 < (q:ℝ) then profile g slope N p r i q else 0
  let point (q : ℚ) := if 0 < (q:ℝ) then G q else 0
  have hseq : Tendsto seq U (𝓝 point) := tendsto_pi_nhds.mpr fun q => by
    by_cases hq : 0 < (q:ℝ)
    · simpa only [seq,point,if_pos hq] using lim q hq
    simp only [seq,point,if_neg hq]
    exact tendsto_const_nhds
  have hne : NeBot (𝓝 point ⊓ Filter.map seq atTop) :=
    Filter.neBot_of_le (le_inf hseq (Filter.map_mono fine))
  obtain ⟨φ,hφ,l⟩ := Filter.subseq_tendsto_of_neBot hne
  refine ⟨φ,hφ,fun q hq => ?_⟩
  simpa only [Function.comp_apply,seq,point,if_pos hq] using tendsto_pi_nhds.mp l q

theorem between (hs : 0 < slope) (h : Run g slope N p r)
    {x y : ℝ} (xp : 0 < x) (yp : 0 < y) :
    ∀ᶠ i in atTop, ∀ u ∈ Icc x y, profile g slope N p r i y ≤ profile g slope N p r i u ∧
      profile g slope N p r i u ≤ profile g slope N p r i x := by
  filter_upwards [valid h xp,valid h yp] with i l b u hu
  have rp := (h.domain i).1
  have mono {a c : ℝ} (e : a ≤ c) : idx N r i a ≤ idx N r i c :=
    Nat.floor_le_floor (by gcongr)
  have a := mono hu.1
  have c := mono hu.2
  have nn : 0 ≤ zoomWeight (r i) := by unfold zoomWeight; positivity
  exact ⟨mul_le_mul_of_nonneg_left
      (read_order hs.le _ _ (l.1.trans a) c (by omega)).2 nn,
    mul_le_mul_of_nonneg_left (read_order hs.le _ _ l.1 a (by omega)).2 nn⟩

theorem moving_times (hs : 0 < slope) (h : Run g slope N p r) {φ : ℕ → ℕ}
    (mono : StrictMono φ)
    (qLim : ∀ q : ℚ, 0 < (q:ℝ) →
      Tendsto (fun i => profile g slope N p r (φ i) q) atTop (𝓝 (G q)))
    {t : ℝ} (tp : 0 < t) (c : ContinuousAt G t)
    (u : ℕ → ℝ) (ut : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun i => profile g slope N p r (φ i) (u i)) atTop (𝓝 (G t)) := by
  apply tendsto_order.mpr
  constructor
  · intro b low
    obtain ⟨y,ty,ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((c.eventually (lt_mem_nhds low)).filter_mono (nhdsWithin_le_nhds (s := Ioi t)))
    obtain ⟨q,tq,qy⟩ := exists_rat_btwn (show t < y from ty)
    have qp := tp.trans tq
    have high : b < G q := ok (show (q:ℝ) ∈ Ioo t y from ⟨tq,qy⟩)
    filter_upwards [(qLim q qp).eventually (lt_mem_nhds high),
      ut.eventually (Icc_mem_nhds (half_lt_self tp) tq),
      mono.tendsto_atTop.eventually (between hs h (half_pos tp) qp)] with i e fit ord
    exact e.trans_le (ord _ fit).1
  intro b high
  obtain ⟨x,xt,ok⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((c.eventually (gt_mem_nhds high)).filter_mono (nhdsWithin_le_nhds (s := Iio t)))
  obtain ⟨q,l,qt⟩ := exists_rat_btwn (max_lt (show x < t from xt) tp)
  have qp := (max_lt_iff.mp l).2
  have low : G q < b := ok (show (q:ℝ) ∈ Ioo x t from ⟨(max_lt_iff.mp l).1,qt⟩)
  filter_upwards [(qLim q qp).eventually (gt_mem_nhds low),
    ut.eventually (Icc_mem_nhds qt (lt_add_one t)),
    mono.tendsto_atTop.eventually (between hs h qp (show 0 < t+1 by positivity))]
      with i e fit ord
  exact (ord _ fit).2.trans_lt e

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
