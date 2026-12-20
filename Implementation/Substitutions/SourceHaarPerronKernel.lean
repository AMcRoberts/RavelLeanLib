import Implementation.Substitutions.SourceIncomingContactEnumerator
import Foundations.Substitutions.PerronPositiveRay

/-! Identify incoming Haar weights with ORIGINAL Perron-vector ratios.
This discharges the normalization link needed for exact Q(beta) execution;
no fractal volume is guessed and no separate spectral assertion is assumed. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open MeasureTheory Foundations.Substitutions Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem wordSteps_parent_weight {A : Type*} [DecidableEq A]
    (a b : A) (f : A → ℝ) (pre w : List A) :
    ((wordSteps a pre w).map (fun e => if e.letter = b then f e.parent else 0)).sum =
      (w.count b : ℝ)*f a := by
  induction w generalizing pre with
  | nil => simp
  | cons c w ih =>
    rw [wordSteps_cons, List.map_cons, List.sum_cons, ih]
    by_cases hc : c = b <;> simp [hc, List.count_cons] <;> ring

theorem source_incoming_sum_eq_counts (p : SourceData) (b : Fin p.N) (f : Fin p.N → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b), f (pparent p i)) =
      ∑ a, ((p.sigma a).count b : ℝ)*f a := by
  classical
  have hf (as : List (Fin p.N)) :
      ((substitutionSteps as p.sigma).map (fun e => if e.letter = b then f e.parent else 0)).sum =
        (as.map (fun a => ((p.sigma a).count b : ℝ)*f a)).sum := by
    induction as with
    | nil => simp [substitutionSteps]
    | cons a as ih =>
      simp only [substitutionSteps, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons] at *
      rw [wordSteps_parent_weight, ih]
  rw [Finset.sum_filter]
  change (∑ i : Fin (pL p).length,
    (if ((pL p).get i).letter = b then f ((pL p).get i).parent else 0)) = _
  rw [sum_fin_get (pL p) (fun e => if e.letter = b then f e.parent else 0)]
  change ((substitutionSteps (List.finRange p.N) p.sigma).map
    (fun e => if e.letter = b then f e.parent else 0)).sum = _
  rw [hf]
  simp [List.finRange, List.map_ofFn, List.sum_ofFn]

theorem source_haar_mass_original_eigen (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (b : Fin p.N) :
    (∑ a, ((p.sigma a).count b : ℝ)*(μ (ptile p a)).toReal) =
      p.domain.β * (μ (ptile p b)).toReal := by
  have ht : μ (ptile p b) =
      ∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
        ENNReal.ofReal p.domain.β⁻¹ * μ (ptile p (pparent p i)) := by
    simpa only [sourceTiling, p.lam_eq] using (sourceTiling p).measure_tile_refinement μ b
  have hr := congrArg ENNReal.toReal ht
  have hβ : 0 < p.domain.β := lt_trans zero_lt_one p.domain.one_lt
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ptile_compact p (pparent p i)).measure_lt_top.ne)] at hr
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hβ.le)] at hr
  rw [← Finset.mul_sum,
    source_incoming_sum_eq_counts p b (fun a => (μ (ptile p a)).toReal)] at hr
  calc
    _ = p.domain.β * (p.domain.β⁻¹ *
        (∑ a, ((p.sigma a).count b : ℝ)*(μ (ptile p a)).toReal)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
    _ = _ := by rw [← hr]

theorem source_haar_mass_parallel (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (v : Fin p.N → ℝ) (vpos : ∀ a, 0 < v a)
    (veigen : ∀ b, ∑ a, ((p.sigma a).count b : ℝ)*v a = p.domain.β*v b) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, (μ (ptile p a)).toReal = c*v a := by
  letI : Nonempty (Fin p.N) := ⟨⟨0,p.N_pos⟩⟩
  obtain ⟨c,hc⟩ := right_eigen_parallel_of_primitive p.sigma primitive p.domain.β v vpos veigen
    (fun a => (μ (ptile p a)).toReal) (source_haar_mass_original_eigen p μ)
  have hp := ENNReal.toReal_pos (SourcePairReturn.source_tile_haar_positive p μ primitive
    ⟨0,p.N_pos⟩).ne' (ptile_compact p ⟨0,p.N_pos⟩).measure_lt_top.ne
  have he := hc ⟨0,p.N_pos⟩
  have hcp : 0 < c := by
    by_contra hn
    have hn' := le_of_not_gt hn
    have hv := vpos ⟨0,p.N_pos⟩
    nlinarith
  exact ⟨c,hcp,hc⟩

/-- Any checked positive ORIGINAL beta-eigenvector gives the exact incoming
Haar row. Thus a rational power-basis eigenvector can be used by the machine. -/
theorem sourceAddressProbability_from_original_eigen (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (v : Fin p.N → ℝ) (vpos : ∀ a, 0 < v a)
    (veigen : ∀ b, ∑ a, ((p.sigma a).count b : ℝ)*v a = p.domain.β*v b) (i : pE p) :
    (sourceAddressProbability p μ i).toReal =
      p.domain.β⁻¹ * v (pparent p i) / v (pletter p i) := by
  obtain ⟨c,hc,hMass⟩ := source_haar_mass_parallel p μ primitive v vpos veigen
  simp only [sourceAddressProbability, SelfReplicatingTiling.addressProbability,
    sourceTiling, p.lam_eq]
  rw [ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one p.domain.one_lt))),
    hMass, hMass]
  field_simp [hc.ne', (vpos (pletter p i)).ne',
    (lt_trans zero_lt_one p.domain.one_lt).ne']

theorem sourceAddressProbability_same_letters (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (v : Fin p.N → ℝ) (vpos : ∀ a, 0 < v a)
    (veigen : ∀ b, ∑ a, ((p.sigma a).count b : ℝ)*v a = p.domain.β*v b)
    (i j : pE p) (parent : pparent p i = pparent p j) (letter : pletter p i = pletter p j) :
    (sourceAddressProbability p μ i).toReal = (sourceAddressProbability p μ j).toReal := by
  rw [sourceAddressProbability_from_original_eigen p μ primitive v vpos veigen i,
    sourceAddressProbability_from_original_eigen p μ primitive v vpos veigen j, parent, letter]

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
