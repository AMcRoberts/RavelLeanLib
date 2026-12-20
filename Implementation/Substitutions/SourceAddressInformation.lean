import Implementation.Substitutions.SourceHaarPerronKernel

/-!
# Information revealed by original incoming addresses

Finite Haar volume is not a finite address-information budget. These identities
use the ACTUAL source Haar kernel. The stationary letter law is derived from
the original left/right Perron data; no independence of successive addresses,
external entropy theorem, or coincidence conclusion is assumed.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open MeasureTheory Foundations.Substitutions Foundations.WordSubstitution
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sourceStationaryLetter (p : SourceData) (b : Fin p.N) : ℝ :=
  p.perronData.omega b * p.perronData.omega_dual b

theorem sourceStationaryLetter_pos (p : SourceData) (b : Fin p.N) :
    0 < sourceStationaryLetter p b :=
  mul_pos (p.perronData.omega_pos b) (p.perronData.omega_dual_pos b)

theorem sourceStationaryLetter_sum (p : SourceData) :
    (∑ b, sourceStationaryLetter p b) = 1 := p.perronData.pairing_one

private theorem source_omega_eigen (p : SourceData) (b : Fin p.N) :
    (∑ a, ((p.sigma a).count b : ℝ) * p.perronData.omega a) =
      p.domain.β * p.perronData.omega b := by
  simpa only [Foundations.WordSubstitution.incidenceMatrix_apply, p.lam_eq] using p.perronData.eigen_omega b

theorem sourceAddressProbability_perron (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (i : pE p) :
    (sourceAddressProbability p μ i).toReal =
      p.domain.β⁻¹ * p.perronData.omega (pparent p i) / p.perronData.omega (pletter p i) :=
  sourceAddressProbability_from_original_eigen p μ primitive p.perronData.omega
    p.perronData.omega_pos (source_omega_eigen p) i

/-- This is the invariant letter law of the actual incoming process. It is
not the unweighted uniform distribution on letters or overlap states. -/
theorem sourceAddress_stationary (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (f : Fin p.N → ℝ) :
    (∑ b, sourceStationaryLetter p b *
      (∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
        (sourceAddressProbability p μ i).toReal * f (pparent p i))) =
      ∑ b, sourceStationaryLetter p b * f b := by
  classical
  have hβ : p.domain.β ≠ 0 := (lt_trans zero_lt_one p.domain.one_lt).ne'
  have hrow (b : Fin p.N) :
      sourceStationaryLetter p b *
        (∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
          (sourceAddressProbability p μ i).toReal * f (pparent p i)) =
        p.domain.β⁻¹ * p.perronData.omega_dual b *
          ∑ a, ((p.sigma a).count b : ℝ) * (p.perronData.omega a * f a) := by
    rw [Finset.mul_sum, ← source_incoming_sum_eq_counts p b
      (fun a => p.perronData.omega a * f a), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hl := (Finset.mem_filter.mp hi).2
    rw [sourceAddressProbability_perron p μ primitive i, hl]
    unfold sourceStationaryLetter
    field_simp [(p.perronData.omega_pos b).ne']
  simp_rw [hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have he := p.perronData.eigen_omega_dual a
  simp only [Foundations.WordSubstitution.incidenceMatrix_apply, p.lam_eq] at he
  calc
    (∑ b, p.domain.β⁻¹ * p.perronData.omega_dual b *
        (((p.sigma a).count b : ℝ) * (p.perronData.omega a * f a))) =
        (p.domain.β⁻¹ * (p.perronData.omega a * f a)) *
          ∑ b, ((p.sigma a).count b : ℝ) * p.perronData.omega_dual b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = sourceStationaryLetter p a * f a := by
      rw [he]
      unfold sourceStationaryLetter
      field_simp

/-- Per-edge information is a constant expansion term plus an endpoint
correction. Logs are natural logs; divide by log 2 to express bits. -/
theorem sourceAddress_information_edge (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (i : pE p) :
    -Real.log (sourceAddressProbability p μ i).toReal = Real.log p.domain.β +
      Real.log (p.perronData.omega (pletter p i)) -
        Real.log (p.perronData.omega (pparent p i)) := by
  rw [sourceAddressProbability_perron p μ primitive i,
    Real.log_div (mul_ne_zero (inv_ne_zero
      (lt_trans zero_lt_one p.domain.one_lt).ne') (p.perronData.omega_pos _).ne')
      (p.perronData.omega_pos _).ne',
    Real.log_mul (inv_ne_zero (lt_trans zero_lt_one p.domain.one_lt).ne')
      (p.perronData.omega_pos _).ne', Real.log_inv]
  ring

/-- Exact information per substitution level, averaged in the derived
stationary letter law. Positive even though the substitution is deterministic.
It is information revealed about phase, not newly generated randomness. -/
theorem sourceAddress_information_mean (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a) :
    (∑ b, sourceStationaryLetter p b *
      (∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
        (sourceAddressProbability p μ i).toReal *
          (-Real.log (sourceAddressProbability p μ i).toReal))) = Real.log p.domain.β := by
  classical
  have hrow (b : Fin p.N) :
      (∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
        (sourceAddressProbability p μ i).toReal *
          (-Real.log (sourceAddressProbability p μ i).toReal)) =
      Real.log p.domain.β + Real.log (p.perronData.omega b) -
        ∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
          (sourceAddressProbability p μ i).toReal *
            Real.log (p.perronData.omega (pparent p i)) := by
    have hs := (sourceTiling p).addressProbability_real_sum μ
      (SourcePairReturn.source_tile_haar_positive p μ primitive) b
    change (∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
      (sourceAddressProbability p μ i).toReal) = 1 at hs
    have he (i : pE p) (hi : i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b)) :
        (sourceAddressProbability p μ i).toReal * (-Real.log (sourceAddressProbability p μ i).toReal) =
        (sourceAddressProbability p μ i).toReal * (Real.log p.domain.β +
          Real.log (p.perronData.omega b)) -
        (sourceAddressProbability p μ i).toReal * Real.log (p.perronData.omega (pparent p i)) := by
      rw [sourceAddress_information_edge p μ primitive i, (Finset.mem_filter.mp hi).2]
      ring
    rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  simp_rw [hrow, mul_sub, mul_add]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    sourceStationaryLetter_sum, one_mul,
    sourceAddress_stationary p μ primitive (fun b => Real.log (p.perronData.omega b))]
  ring

/-- Exact probability of ANY explicitly supplied legal indexed incoming
path. The transitions are conditional; independence is not assumed. -/
theorem sourceAddress_path_probability (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (b : ℕ → Fin p.N) (e : ℕ → pE p) (n : ℕ)
    (letters : ∀ k < n, pletter p (e k) = b k)
    (parents : ∀ k < n, pparent p (e k) = b (k+1)) :
    (∏ k ∈ Finset.range n, (sourceAddressProbability p μ (e k)).toReal) =
      (p.domain.β⁻¹)^n * p.perronData.omega (b n) / p.perronData.omega (b 0) := by
  induction n with
  | zero => simp [(p.perronData.omega_pos (b 0)).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun k hk => letters k (by omega))
      (fun k hk => parents k (by omega)), sourceAddressProbability_perron p μ primitive,
      letters n (by omega), parents n (by omega), pow_succ]
    field_simp [(p.perronData.omega_pos (b 0)).ne', (p.perronData.omega_pos (b n)).ne']

/-- Along a particular legal address, revealed information grows by
n*log(beta), up to an endpoint term from the FINITE original alphabet. -/
theorem sourceAddress_path_information (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (b : ℕ → Fin p.N) (e : ℕ → pE p) (n : ℕ)
    (letters : ∀ k < n, pletter p (e k) = b k)
    (parents : ∀ k < n, pparent p (e k) = b (k+1)) :
    (∑ k ∈ Finset.range n, -Real.log (sourceAddressProbability p μ (e k)).toReal) =
      n * Real.log p.domain.β + Real.log (p.perronData.omega (b 0)) -
        Real.log (p.perronData.omega (b n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun k hk => letters k (by omega))
      (fun k hk => parents k (by omega)), sourceAddress_information_edge p μ primitive,
      letters n (by omega), parents n (by omega)]
    push_cast
    ring

/-- A uniform finite correction bound, independent of the address and its
depth. This rules out interpreting finite phase volume as a finite total
budget for observing successive address digits. -/
theorem sourceAddress_path_information_bound (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (b : ℕ → Fin p.N) (e : ℕ → pE p) (n : ℕ)
    (letters : ∀ k < n, pletter p (e k) = b k)
    (parents : ∀ k < n, pparent p (e k) = b (k+1)) :
    |(∑ k ∈ Finset.range n, -Real.log (sourceAddressProbability p μ (e k)).toReal) -
      n * Real.log p.domain.β| ≤
        2 * ∑ a, |Real.log (p.perronData.omega a)| := by
  rw [sourceAddress_path_information p μ primitive b e n letters parents]
  have hs (a : Fin p.N) : |Real.log (p.perronData.omega a)| ≤
      ∑ c, |Real.log (p.perronData.omega c)| :=
    Finset.single_le_sum (f := fun c => |Real.log (p.perronData.omega c)|)
      (fun c _ => abs_nonneg _) (Finset.mem_univ a)
  have he : n * Real.log p.domain.β + Real.log (p.perronData.omega (b 0)) -
      Real.log (p.perronData.omega (b n)) - n * Real.log p.domain.β =
      Real.log (p.perronData.omega (b 0)) - Real.log (p.perronData.omega (b n)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hs (b 0), hs (b n)])

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
