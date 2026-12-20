import Foundations.Substitutions.WilsonTick.RavelNestedBand

/-! # Crossing squares in the original mesh, volume and distance order -/
namespace Foundations.Substitutions.WilsonTick.CloverSplit
open MeasureTheory Filter Set Topology YangMills
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : Bool → ℕ → ℝ → ℝ} {G : Bool → ℝ → ℝ} {ρ τ : Measure ℝ}

theorem square_support (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    {r : ℝ} (hr : 0 < r) (hi : r < 1) :
    0 < spectralSquare ρ r ↔ 0 < ρ (Ioi 0) := by
  let f := fun E : ℝ => Real.exp (-r*E) * (1-Real.exp (-r*E))^2
  have nn : 0 ≤ f := fun E => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have pos : ∀ᵐ E ∂ρ, 0 ≤ E := by
    rw [ae_iff]
    simpa only [not_le] using! hn
  have fi : Integrable f ρ := by
    apply (energyRead_integrable cut hr).mono' (by unfold f; fun_prop)
    filter_upwards [pos] with E hE
    rw [Real.norm_eq_abs,abs_of_nonneg (nn E)]
    have h : Real.exp (-r*E) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hE)
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (pow_le_one₀ (sub_nonneg.mpr h) (sub_le_self _ (Real.exp_pos _).le))
  have supp : Function.support f =ᵐ[ρ] Ioi 0 := by
    filter_upwards [pos] with E hE
    apply propext
    rcases hE.eq_or_lt with e|lt
    · subst E
      change f 0 ≠ 0 ↔ (0:ℝ) < 0
      simp [f]
    · have h : 0 < 1-Real.exp (-r*E) := sub_pos.mpr
        (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) lt))
      exact iff_of_true (show f E ≠ 0 from (mul_pos (Real.exp_pos _) (sq_pos_of_pos h)).ne') lt
  rw [spectralSquare,mul_pos_iff_of_pos_left (zoomWeight_pos hr hi),
    integral_pos_iff_support_of_nonneg nn fi,measure_congr supp]

theorem fixed_band_square (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (hr : Represents (G true) ρ) (ht : Represents (G false) τ)
    {r : ℝ} (h : 0 < r) (hi : r < 1) :
    FixedBand g hs m o ↔ ∃ c > 0, ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      c ≤ meshSquare g slope (m j) (o i) r := by
  obtain ⟨cut,zero,_⟩ := split_total hg hs L hr ht
  rw [fixed_band_iff hg hs L hr ht,← square_support cut zero h hi]
  have lim := nested_square hg hs L hr ht h
  constructor
  · intro hp
    exact ⟨_,half_pos hp,((lim.eventually (lt_mem_nhds (half_lt_self hp))).mono
      fun _ hx => hx.le : ∀ᶠ x in nested, spectralSquare (ρ+τ) r / 2 ≤
        meshSquare g slope (m x.2) (o x.1) r)⟩
  · rintro ⟨c,hc,hb⟩
    exact hc.trans_le (ge_of_tendsto lim hb)

private theorem iterated {α : Type} {l : Filter α} {f : α → ℕ × ℕ → ℝ} {y : α → ℝ}
    (conv : ∀ᶠ x in l, Tendsto (f x) nested (𝓝 (y x))) (b : ℝ) :
    Tendsto (fun z : α × (ℕ × ℕ) => f z.1 z.2) (l.curry nested) (𝓝 b) ↔
      Tendsto y l (𝓝 b) := by
  simp only [Metric.tendsto_nhds,eventually_curry_iff]
  constructor
  · intro h ε he
    filter_upwards [conv,h _ (half_pos he)] with x hx e
    have bound : ∀ᶠ i in nested, dist (f x i) b ≤ ε/2 :=
      (show ∀ᶠ i in nested, dist (f x i) b < ε/2 from e).mono fun _ h => h.le
    exact (le_of_tendsto (hx.dist tendsto_const_nhds) bound).trans_lt (half_lt_self he)
  · intro h ε he
    filter_upwards [conv,h _ (half_pos he)] with x hx e
    change ∀ᶠ i in nested, dist (f x i) b < ε
    filter_upwards [Metric.tendsto_nhds.mp hx _ (half_pos he)] with i hi
    exact (dist_triangle _ (y x) _).trans_lt ((add_lt_add hi e).trans_eq (add_halves ε))

/-- The finite test contains only actual, normalized Wilson insertions. -/
theorem ordered_uv_iff (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (hr : Represents (G true) ρ) (ht : Represents (G false) τ)
    (A : ℝ) :
    UVRead (energyRead (ρ+τ)) A ↔
      Tendsto (fun z : ℝ × (ℕ × ℕ) => meshSquare g slope (m z.2.2) (o z.2.1) z.1)
        ((𝓝[>] (0:ℝ)).curry nested) (𝓝 (squareFraction * A)) := by
  obtain ⟨cut,_,_,_,cap,_⟩ := split_total hg hs L hr ht
  rw [spectralSquare_law cut cap]
  exact (iterated (f := fun r x => meshSquare g slope (m x.2) (o x.1) r)
    (y := spectralSquare (ρ+τ)) ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).mono fun _ h =>
      nested_square hg hs L hr ht h) _).symm

end
end Foundations.Substitutions.WilsonTick.CloverSplit
#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.ordered_uv_iff
#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.fixed_band_square
