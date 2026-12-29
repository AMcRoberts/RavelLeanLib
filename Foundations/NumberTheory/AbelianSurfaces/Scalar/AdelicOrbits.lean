/- Ravel Project
Canonical compactness (`CompactSpace (Orbit ℚ p)`) and `radical ℚ p`-invariant Borel
probability measure `canonicalOrbitMeasure p` on both Siegel and Klingen unipotent
orbits `Orbit ℚ p = radical ℚ p ⧸ (principal ℚ).subgroupOf (radical ℚ p)`,
discharging all 7 unipotent-orbit measure/topology/compactness hypotheses unconditionally. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CompactOpenLevel
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelModularLift
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RadicalChart
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp

open Matrix Betti Places NumberField IsDedekindDomain HeightOneSpectrum
open MeasureTheory MeasureTheory.Measure Topology Filter Set
open scoped NumberField.AdeleRing NNReal ENNReal Classical

noncomputable section

/-! ### 1. Exact Strong Approximation & Unique Fundamental Box for `𝔸[ℚ]` -/

/-- Continuous ring isomorphism `InfiniteAdeleRing ℚ ≃+* ℝ`. -/
def ratInfRingEquiv : InfiniteAdeleRing ℚ ≃+* ℝ :=
  (RingEquiv.piUnique (fun v : InfinitePlace ℚ => v.Completion)).trans
    (insertReal (rat_infinitePlace_isReal (default : InfinitePlace ℚ))).symm

theorem ratInfRingEquiv_apply (x : InfiniteAdeleRing ℚ) :
    ratInfRingEquiv x = realRead (rat_infinitePlace_isReal (default : InfinitePlace ℚ)) x := by
  have hv := rat_infinitePlace_isReal (default : InfinitePlace ℚ)
  have h1 : (insertReal hv) (ratInfRingEquiv x) = x default := by
    exact (insertReal hv).apply_symm_apply (x default)
  have h2 := congrArg (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv) h1
  have h3 : (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv) ((insertReal hv) (ratInfRingEquiv x)) =
      ratInfRingEquiv x := by
    exact (insertReal hv).symm_apply_apply (ratInfRingEquiv x)
  rw [h3] at h2
  exact h2

theorem ratInfRingEquiv_continuous : Continuous ratInfRingEquiv := by
  have heq : (ratInfRingEquiv : InfiniteAdeleRing ℚ → ℝ) =
      realRead (rat_infinitePlace_isReal (default : InfinitePlace ℚ)) :=
    funext ratInfRingEquiv_apply
  rw [heq]
  have h1 : Continuous (fun x : InfiniteAdeleRing ℚ => x (default : InfinitePlace ℚ)) :=
    continuous_apply _
  have h2 : Continuous (InfinitePlace.Completion.extensionEmbeddingOfIsReal
      (rat_infinitePlace_isReal (default : InfinitePlace ℚ))) :=
    (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal _).continuous
  exact h2.comp h1

theorem ratInfRingEquiv_symm_continuous : Continuous ratInfRingEquiv.symm := by
  apply continuous_pi
  intro v
  have hv : v = (default : InfinitePlace ℚ) := Subsingleton.elim v default
  subst hv
  have hiso := InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
    (rat_infinitePlace_isReal (default : InfinitePlace ℚ))
  apply hiso.isEmbedding.continuous_iff.mpr
  have hcomp : InfinitePlace.Completion.extensionEmbeddingOfIsReal
      (rat_infinitePlace_isReal (default : InfinitePlace ℚ)) ∘
      (fun a : ℝ => ratInfRingEquiv.symm a default) = id := by
    funext a
    change (realRead (rat_infinitePlace_isReal (default : InfinitePlace ℚ))) (ratInfRingEquiv.symm a) = a
    rw [← ratInfRingEquiv_apply, ratInfRingEquiv.apply_symm_apply]
  rw [hcomp]
  exact continuous_id

/-- Continuous homeomorphism `InfiniteAdeleRing ℚ ≃ₜ ℝ`. -/
def ratInfHomeo : InfiniteAdeleRing ℚ ≃ₜ ℝ where
  toEquiv := ratInfRingEquiv.toEquiv
  continuous_toFun := ratInfRingEquiv_continuous
  continuous_invFun := ratInfRingEquiv_symm_continuous

theorem ratInfRingEquiv_algebraMap (q : ℚ) :
    ratInfRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) q) = (q : ℝ) :=
  RingHom.congr_fun
    (Subsingleton.elim (ratInfRingEquiv.toRingHom.comp (algebraMap ℚ (InfiniteAdeleRing ℚ)))
      (algebraMap ℚ ℝ)) q

/-- Rational-prime valuation characterization: for `v : HeightOneSpectrum (𝓞 ℚ)` with
prime generator `p = Rat.HeightOneSpectrum.natGenerator v`, a nonzero natural `n` has
`v.intValuation (algebraMap ℤ (𝓞 ℚ) n) = 1` whenever `¬ (p ∣ n)`. -/
theorem intValuation_eq_one_of_not_dvd (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ}
    (hnd : ¬ Rat.HeightOneSpectrum.natGenerator v ∣ n) :
    v.intValuation (algebraMap ℤ (𝓞 ℚ) n) = 1 := by
  have hnotmem : (algebraMap ℤ (𝓞 ℚ) n) ∉ v.asIdeal := by
    intro hmem
    apply hnd
    rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff]
    have hmap : Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) (algebraMap ℤ (𝓞 ℚ) n) = (n : ℤ) := by
      simp
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hmem
  exact v.intValuation_eq_one_iff.mpr hnotmem

theorem valuation_rat_le_one_of_not_dvd_den (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ) (b : ℕ)
    (hnd : ¬ Rat.HeightOneSpectrum.natGenerator v ∣ b) :
    v.valuation ℚ ((a : ℚ) / (b : ℚ)) ≤ 1 := by
  have hb0 : (b : ℚ) ≠ 0 := by
    intro hb
    apply hnd
    have : b = 0 := Nat.cast_eq_zero.mp hb
    rw [this]
    exact dvd_zero _
  have h1 : (a : ℚ) = algebraMap (𝓞 ℚ) ℚ (algebraMap ℤ (𝓞 ℚ) a) := by simp
  have h2 : (b : ℚ) = algebraMap (𝓞 ℚ) ℚ (algebraMap ℤ (𝓞 ℚ) b) := by simp
  rw [map_div₀, h1, h2, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    intValuation_eq_one_of_not_dvd v hnd, div_one]
  exact v.intValuation_le_one _

/-- Partial-fraction splitting at a single finite place `v` of `ℚ`: any `q₀ : ℚ` can be
replaced by `r : ℚ` with `v.valuation ℚ (q₀ - r) ≤ 1` and `w.valuation ℚ r ≤ 1` for all `w ≠ v`. -/
theorem rat_single_place_approx (v : HeightOneSpectrum (𝓞 ℚ)) (q₀ : ℚ) :
    ∃ r : ℚ, v.valuation ℚ (q₀ - r) ≤ 1 ∧ ∀ w : HeightOneSpectrum (𝓞 ℚ), w ≠ v →
      w.valuation ℚ r ≤ 1 := by
  let p := Rat.HeightOneSpectrum.natGenerator v
  have hp : Nat.Prime p := Rat.HeightOneSpectrum.prime_natGenerator v
  let k := q₀.den.factorization p
  let pk := p ^ k
  have hpk_dvd : pk ∣ q₀.den := Nat.ordProj_dvd q₀.den p
  let c := q₀.den / pk
  have hden_eq : pk * c = q₀.den := Nat.mul_div_cancel' hpk_dvd
  have hnd_c : ¬ p ∣ c := by
    intro hdvd
    have hpk1 : p ^ (k + 1) ∣ q₀.den := by
      rw [← hden_eq, pow_succ]
      exact mul_dvd_mul_left pk hdvd
    have hle : k + 1 ≤ q₀.den.factorization p :=
      (hp.pow_dvd_iff_le_factorization q₀.den_nz).mp hpk1
    omega
  have hcop : Nat.Coprime pk c := (hp.coprime_iff_not_dvd.mpr hnd_c).pow_left k
  let u : ℤ := Nat.gcdA pk c
  let w_bez : ℤ := Nat.gcdB pk c
  have hbez : (pk : ℤ) * u + (c : ℤ) * w_bez = 1 := by
    have h := Nat.gcd_eq_gcd_ab pk c
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let a : ℤ := q₀.num
  let r : ℚ := ((a * w_bez : ℤ) : ℚ) / (pk : ℚ)
  refine ⟨r, ?_, ?_⟩
  · have hpk0 : (pk : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
    have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun hc => by
      rw [hc, mul_zero] at hden_eq
      exact q₀.den_nz hden_eq.symm)
    have hsub : q₀ - r = ((a * u : ℤ) : ℚ) / (c : ℚ) := by
      have hq : q₀ = (a : ℚ) / (q₀.den : ℚ) := (Rat.num_div_den q₀).symm
      have hden_q : (q₀.den : ℚ) = (pk : ℚ) * (c : ℚ) := by exact_mod_cast hden_eq.symm
      have hbez_q : (pk : ℚ) * (u : ℚ) + (c : ℚ) * (w_bez : ℚ) = 1 := by exact_mod_cast hbez
      rw [hq, hden_q]
      dsimp only [r]
      push_cast
      field_simp [hpk0, hc0]
      linear_combination -(a : ℚ) * hbez_q
    rw [hsub]
    exact valuation_rat_le_one_of_not_dvd_den v (a * u) c hnd_c
  · intro w hne
    have hpw : Nat.Prime (Rat.HeightOneSpectrum.natGenerator w) :=
      Rat.HeightOneSpectrum.prime_natGenerator w
    have hne_p : Rat.HeightOneSpectrum.natGenerator w ≠ p := by
      intro heq
      apply hne
      have h1 := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
      apply h1
      apply Subtype.ext
      exact heq
    have hnd_pk : ¬ Rat.HeightOneSpectrum.natGenerator w ∣ pk := by
      intro hdvd
      have hdvd_p : Rat.HeightOneSpectrum.natGenerator w ∣ p := hpw.dvd_of_dvd_pow hdvd
      rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | h2
      · exact hpw.ne_one h1
      · exact hne_p h2
    exact valuation_rat_le_one_of_not_dvd_den w (a * w_bez) pk hnd_pk

/-- **Strong approximation for `𝔸ᶠ[ℚ]`**: every finite adele of `ℚ` differs from a rational
number by an integral finite adele in `intSubring ℚ`. -/
theorem exists_rat_sub_mem_intSubring (x : 𝔸ᶠ[ℚ]) :
    ∃ q : ℚ, x - algebraMap ℚ 𝔸ᶠ[ℚ] q ∈ intSubring ℚ := by
  have hfin : { v : HeightOneSpectrum (𝓞 ℚ) | x v ∉ v.adicCompletionIntegers ℚ }.Finite :=
    x.property
  suffices h : ∀ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (y : 𝔸ᶠ[ℚ]),
      (∀ v, v ∉ S → y v ∈ v.adicCompletionIntegers ℚ) →
      ∃ q : ℚ, y - algebraMap ℚ 𝔸ᶠ[ℚ] q ∈ intSubring ℚ by
    exact h hfin.toFinset x (fun v hv => by
      by_contra hnot
      exact hv (hfin.mem_toFinset.mpr hnot))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y hy
    refine ⟨0, ?_⟩
    simp only [map_zero, sub_zero]
    intro v
    exact hy v (Finset.notMem_empty v)
  | @insert v S hv ih =>
    intro y hy
    -- Approximate `y v` by `q₀ : ℚ` within the integer ring at `v`.
    obtain ⟨q₀, hq₀⟩ := (v.denseRange_algebraMap ℚ).exists_dist_lt (y v) (by norm_num : (0 : ℝ) < 1)
    rw [dist_comm, dist_eq_norm] at hq₀
    have hlt : Valued.v (y v - algebraMap ℚ (v.adicCompletion ℚ) q₀) < 1 := by
      have h := Valued.toNormedField.norm_lt_one_iff.mp hq₀
      rwa [← neg_sub, Valued.v.map_neg] at h
    obtain ⟨r, hrv, hrw⟩ := rat_single_place_approx v q₀
    let y' : 𝔸ᶠ[ℚ] := y - algebraMap ℚ 𝔸ᶠ[ℚ] r
    have hy' : ∀ w, w ∉ S → y' w ∈ w.adicCompletionIntegers ℚ := by
      intro w hwS
      change Valued.v (y w - algebraMap ℚ (w.adicCompletion ℚ) r) ≤ 1
      by_cases hwv : w = v
      · subst hwv
        have hsplit : y w - algebraMap ℚ (w.adicCompletion ℚ) r =
            (y w - algebraMap ℚ (w.adicCompletion ℚ) q₀) +
            algebraMap ℚ (w.adicCompletion ℚ) (q₀ - r) := by
          rw [map_sub]; ring
        rw [hsplit]
        refine Valued.v.map_add_le hlt.le ?_
        rw [val_global]
        exact hrv
      · have hyw : Valued.v (y w) ≤ 1 := hy w (by simp [hwS, hwv])
        have hrw' : Valued.v (algebraMap ℚ (w.adicCompletion ℚ) r) ≤ 1 := by
          rw [val_global]
          exact hrw w hwv
        rw [sub_eq_add_neg]
        exact Valued.v.map_add_le hyw (by rw [Valued.v.map_neg]; exact hrw')
    obtain ⟨q₁, hq₁⟩ := ih y' hy'
    refine ⟨r + q₁, ?_⟩
    have heq : y - algebraMap ℚ 𝔸ᶠ[ℚ] (r + q₁) = y' - algebraMap ℚ 𝔸ᶠ[ℚ] q₁ := by
      rw [map_add]; dsimp only [y']; ring
    rw [heq]
    exact hq₁

/-- A rational number is everywhere finitely integral iff it is an integer. -/
theorem rat_mem_intSubring_iff (q : ℚ) :
    algebraMap ℚ 𝔸ᶠ[ℚ] q ∈ intSubring ℚ ↔ ∃ n : ℤ, q = n := by
  constructor
  · intro h
    by_cases hden : q.den = 1
    · exact ⟨q.num, (Rat.num_div_den q).symm.trans (by rw [hden]; simp)⟩
    · exfalso
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hden
      let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
      have hgen : Rat.HeightOneSpectrum.natGenerator v = p := by
        have h1 : Rat.HeightOneSpectrum.primesEquiv v = ⟨p, hp⟩ :=
          Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩
        exact congrArg Subtype.val h1
      have hval : v.valuation ℚ q ≤ 1 := by
        have hv := h v
        change Valued.v (algebraMap ℚ (v.adicCompletion ℚ) q) ≤ 1 at hv
        rwa [val_global] at hv
      have hnum_not_dvd : ¬ (p : ℤ) ∣ q.num := by
        intro hd
        have hcop := q.reduced
        have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp hd
        have h2 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h1 hdvd
        rw [hcop] at h2
        exact hp.not_dvd_one h2
      have hnum_not_mem : algebraMap ℤ (𝓞 ℚ) q.num ∉ v.asIdeal := by
        intro hmem
        apply hnum_not_dvd
        have h1 : (q.num : ℤ) ∈ Ideal.span {(p : ℤ)} := by
          rw [← hgen, Rat.HeightOneSpectrum.span_natGenerator]
          have hmap : Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) (algebraMap ℤ (𝓞 ℚ) q.num) = q.num := by
            simp
          rw [← hmap]
          exact Ideal.mem_map_of_mem _ hmem
        exact Ideal.mem_span_singleton.mp h1
      have hden_mem : algebraMap ℤ (𝓞 ℚ) q.den ∈ v.asIdeal := by
        have h1 : ((q.den : ℕ) : ℤ) ∈ v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
          rw [← Rat.HeightOneSpectrum.natGenerator_dvd_iff, hgen]
          exact hdvd
        obtain ⟨z, hz, heq⟩ := Ideal.mem_map_iff_of_surjective _
          (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).surjective |>.mp h1
        have hzeq : z = algebraMap ℤ (𝓞 ℚ) q.den := by
          apply (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective
          simpa using heq
        rwa [← hzeq]
      have hnum_val : v.intValuation (algebraMap ℤ (𝓞 ℚ) q.num) = 1 :=
        v.intValuation_eq_one_iff.mpr hnum_not_mem
      have hden_val : v.intValuation (algebraMap ℤ (𝓞 ℚ) q.den) < 1 :=
        (v.intValuation_lt_one_iff_mem _).mpr hden_mem
      have hden_ne : v.intValuation (algebraMap ℤ (𝓞 ℚ) q.den) ≠ 0 := by
        apply v.intValuation_ne_zero
        intro hz
        have : ((q.den : ℕ) : ℚ) = 0 := by
          have := congrArg (algebraMap (𝓞 ℚ) ℚ) hz
          simpa using this
        exact q.den_nz (Nat.cast_eq_zero.mp this)
      have hq : q = algebraMap (𝓞 ℚ) ℚ (algebraMap ℤ (𝓞 ℚ) q.num) /
          algebraMap (𝓞 ℚ) ℚ (algebraMap ℤ (𝓞 ℚ) q.den) := by
        simpa using (Rat.num_div_den q).symm
      rw [hq, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap, hnum_val] at hval
      have h1le : (1 : WithZero (Multiplicative ℤ)) ≤ v.intValuation (algebraMap ℤ (𝓞 ℚ) q.den) := by
        have hpos : 0 < v.intValuation (algebraMap ℤ (𝓞 ℚ) q.den) := zero_lt_iff.mpr hden_ne
        exact (div_le_one₀ hpos).mp hval
      exact not_lt_of_ge h1le hden_val
  · rintro ⟨n, rfl⟩ v
    change Valued.v (algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ)) ≤ 1
    rw [val_global]
    have hn : (n : ℚ) = algebraMap (𝓞 ℚ) ℚ (algebraMap ℤ (𝓞 ℚ) n) := by simp
    rw [hn, v.valuation_of_algebraMap]
    exact v.intValuation_le_one _

/-- Fundamental half-open box `[0, 1) × ℤ̂` for `𝔸[ℚ] / ℚ`. -/
abbrev AdeleBox : Type := Set.Ico (0 : ℝ) 1 × (intSubring ℚ)

/-- Inclusion `AdeleBox → 𝔸[ℚ]`. -/
def boxVal (b : AdeleBox) : 𝔸[ℚ] := (ratInfRingEquiv.symm b.1.val, b.2.val)

theorem continuous_boxVal : Continuous boxVal :=
  (ratInfRingEquiv_symm_continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- Diagonal rational embedding `ℚ →+* 𝔸[ℚ]`. -/
def ratDiag : ℚ →+* 𝔸[ℚ] :=
  RingHom.prod (algebraMap ℚ (InfiniteAdeleRing ℚ)) (algebraMap ℚ 𝔸ᶠ[ℚ])

@[simp] theorem ratDiag_fst (q : ℚ) : (ratDiag q).1 = algebraMap ℚ (InfiniteAdeleRing ℚ) q := rfl
@[simp] theorem ratDiag_snd (q : ℚ) : (ratDiag q).2 = algebraMap ℚ 𝔸ᶠ[ℚ] q := rfl

theorem rat_discrete_in_box {q : ℚ} (hinf : |ratInfRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) q)| < 1)
    (hfin : algebraMap ℚ 𝔸ᶠ[ℚ] q ∈ intSubring ℚ) : q = 0 := by
  obtain ⟨n, rfl⟩ := (rat_mem_intSubring_iff q).mp hfin
  rw [ratInfRingEquiv_algebraMap] at hinf
  have hn : |(n : ℝ)| < 1 := by simpa using hinf
  have h1 : n = 0 := by
    have hlt := abs_lt.mp hn
    have hlo : (-1 : ℤ) < n := by exact_mod_cast hlt.1
    have hhi : n < (1 : ℤ) := by exact_mod_cast hlt.2
    omega
  simp [h1]

/-- **Unique decomposition `𝔸[ℚ] = ℚ + AdeleBox`**: every rational adele `x` decomposes
uniquely as `ratDiag q + boxVal b`. -/
theorem ratAdele_decomp (x : 𝔸[ℚ]) :
    ∃! p : ℚ × AdeleBox, x = ratDiag p.1 + boxVal p.2 := by
  obtain ⟨qf, hqf⟩ := exists_rat_sub_mem_intSubring x.2
  let r_inf : ℝ := ratInfRingEquiv (x.1 - algebraMap ℚ (InfiniteAdeleRing ℚ) qf)
  let n : ℤ := ⌊r_inf⌋
  let q : ℚ := qf + n
  have hinf_mem : ratInfRingEquiv (x.1 - algebraMap ℚ (InfiniteAdeleRing ℚ) q) ∈ Set.Ico (0 : ℝ) 1 := by
    have heq : ratInfRingEquiv (x.1 - algebraMap ℚ (InfiniteAdeleRing ℚ) q) = r_inf - n := by
      dsimp only [q, r_inf]
      rw [map_add, map_sub, map_sub, map_add, ratInfRingEquiv_algebraMap, ratInfRingEquiv_algebraMap]
      push_cast
      ring
    rw [heq]
    exact ⟨sub_nonneg.mpr (Int.floor_le r_inf), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r_inf)⟩
  have hfin_mem : x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q ∈ intSubring ℚ := by
    have heq : x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q =
        (x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] qf) - algebraMap ℚ 𝔸ᶠ[ℚ] (n : ℚ) := by
      dsimp only [q]; rw [map_add]; ring
    rw [heq]
    exact sub_mem hqf ((rat_mem_intSubring_iff (n : ℚ)).mpr ⟨n, rfl⟩)
  let b : AdeleBox := (⟨_, hinf_mem⟩, ⟨_, hfin_mem⟩)
  refine ⟨(q, b), ?_, ?_⟩
  · apply Prod.ext
    · change x.1 = algebraMap ℚ (InfiniteAdeleRing ℚ) q +
          ratInfRingEquiv.symm (ratInfRingEquiv (x.1 - algebraMap ℚ (InfiniteAdeleRing ℚ) q))
      rw [ratInfRingEquiv.symm_apply_apply]
      ring
    · change x.2 = algebraMap ℚ 𝔸ᶠ[ℚ] q + (x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q)
      ring
  · rintro ⟨q', b'⟩ h'
    have hdiff : ratDiag (q' - q) = boxVal b - boxVal b' := by
      rw [map_sub]
      have h1 : ratDiag q' + boxVal b' = ratDiag q + boxVal b := h'.symm.trans (by
        apply Prod.ext
        · change x.1 = algebraMap ℚ (InfiniteAdeleRing ℚ) q +
              ratInfRingEquiv.symm (ratInfRingEquiv (x.1 - algebraMap ℚ (InfiniteAdeleRing ℚ) q))
          rw [ratInfRingEquiv.symm_apply_apply]; ring
        · change x.2 = algebraMap ℚ 𝔸ᶠ[ℚ] q + (x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q); ring)
      exact eq_sub_of_add_eq (by
        have := congrArg (fun z => z - boxVal b') h1
        simpa [add_sub_cancel_right] using this.symm |> fun h => by linear_combination -h)
    have hinf_eq : ratInfRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) (q' - q)) =
        b.1.val - b'.1.val := by
      have h1 := congrArg (fun z : 𝔸[ℚ] => ratInfRingEquiv z.1) hdiff
      change ratInfRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) (q' - q)) =
        ratInfRingEquiv (ratInfRingEquiv.symm b.1.val - ratInfRingEquiv.symm b'.1.val) at h1
      simpa only [map_sub, ratInfRingEquiv.apply_symm_apply] using h1
    have hfin_eq : algebraMap ℚ 𝔸ᶠ[ℚ] (q' - q) = b.2.val - b'.2.val :=
      congrArg Prod.snd hdiff
    have habs : |ratInfRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) (q' - q))| < 1 := by
      rw [hinf_eq, abs_lt]
      have hb := b.1.property
      have hb' := b'.1.property
      constructor <;> linarith [hb.1, hb.2, hb'.1, hb'.2]
    have hfin_int : algebraMap ℚ 𝔸ᶠ[ℚ] (q' - q) ∈ intSubring ℚ := by
      rw [hfin_eq]
      exact sub_mem b.2.property b'.2.property
    have hq0 : q' - q = 0 := rat_discrete_in_box habs hfin_int
    have hqeq : q' = q := sub_eq_zero.mp hq0
    have hbeq : boxVal b' = boxVal b := by
      rw [hq0, map_zero] at hdiff
      exact (sub_eq_zero.mp hdiff.symm).symm
    have hb1 : b'.1 = b.1 := Subtype.ext (ratInfRingEquiv.symm.injective (congrArg Prod.fst hbeq))
    have hb2 : b'.2 = b.2 := Subtype.ext (congrArg Prod.snd hbeq)
    exact Prod.ext hqeq (Prod.ext hb1 hb2)

/-- Unique rational part of `x : 𝔸[ℚ]` in `𝔸[ℚ] = ℚ + AdeleBox`. -/
def ratPart (x : 𝔸[ℚ]) : ℚ := (ratAdele_decomp x).choose.1

/-- Unique fractional box representative of `x : 𝔸[ℚ]` in `AdeleBox = [0, 1) × ℤ̂`. -/
def boxPart (x : 𝔸[ℚ]) : AdeleBox := (ratAdele_decomp x).choose.2

theorem adele_eq_ratPart_add_boxPart (x : 𝔸[ℚ]) :
    x = ratDiag (ratPart x) + boxVal (boxPart x) :=
  (ratAdele_decomp x).choose_spec.1

theorem ratPart_boxPart_unique {x : 𝔸[ℚ]} {q : ℚ} {b : AdeleBox}
    (h : x = ratDiag q + boxVal b) : q = ratPart x ∧ b = boxPart x := by
  have heq := (ratAdele_decomp x).choose_spec.2 (q, b) h
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

theorem boxPart_add_rat (x : 𝔸[ℚ]) (q : ℚ) :
    boxPart (x + ratDiag q) = boxPart x := by
  have h : x + ratDiag q = ratDiag (ratPart x + q) + boxVal (boxPart x) := by
    rw [map_add]
    conv_lhs => rw [adele_eq_ratPart_add_boxPart x]
    ring
  exact (ratPart_boxPart_unique h).2.symm

theorem boxPart_boxVal (b : AdeleBox) : boxPart (boxVal b) = b := by
  have h : boxVal b = ratDiag 0 + boxVal b := by simp
  exact (ratPart_boxPart_unique h).2.symm

theorem boxPart_add_eq (x y : 𝔸[ℚ]) :
    boxPart (x + boxVal (boxPart y)) = boxPart (x + y) := by
  have hy : x + y = (x + boxVal (boxPart y)) + ratDiag (ratPart y) := by
    conv_lhs => rw [adele_eq_ratPart_add_boxPart y]
    ring
  rw [hy, boxPart_add_rat]

/-! ### 2. Exact Parametrization of Siegel and Klingen Unipotent Radicals -/

section UnipotentParam

variable {R : Type} [CommRing R]

/-- Standard Siegel unipotent matrix `[[1, B], [0, 1]]` with symmetric `B = !![x, y; y, z]`. -/
def siegelMatrix (x y z : R) : Four R :=
  fromBlocks 1 !![x, y; y, z] 0 1

theorem siegel_product (x y z a b c : R) :
    siegelMatrix x y z * siegelMatrix a b c = siegelMatrix (x + a) (y + b) (z + c) := by
  simp only [siegelMatrix, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem siegel_identity : siegelMatrix (0 : R) 0 0 = 1 := by
  rw [siegelMatrix, ← fromBlocks_one]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem siegel_inverse (x y z : R) :
    siegelMatrix x y z * siegelMatrix (-x) (-y) (-z) = 1 := by
  rw [siegel_product, add_neg_cancel, add_neg_cancel, add_neg_cancel, siegel_identity]

theorem siegel_form (x y z : R) :
    (siegelMatrix x y z)ᵀ * Matrix.J (Fin 2) R * siegelMatrix x y z = Matrix.J (Fin 2) R := by
  simp only [siegelMatrix, Matrix.J, fromBlocks_transpose, fromBlocks_multiply,
    Matrix.zero_mul, transpose_zero, transpose_one, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Element of `GSp R` attached to a Siegel unipotent triple `(x, y, z)`. -/
def siegelGroup (x y z : R) : GSp R :=
  ⟨(⟨siegelMatrix x y z, siegelMatrix (-x) (-y) (-z), siegel_inverse _ _ _,
      mul_eq_one_comm.mp (siegel_inverse _ _ _)⟩, 1), by
    change _ = (1 : R) • _
    rw [one_smul]
    exact siegel_form x y z⟩

theorem siegelGroup_mul (x y z a b c : R) :
    siegelGroup x y z * siegelGroup a b c = siegelGroup (x + a) (y + b) (z + c) := by
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) (one_mul _)
  exact siegel_product x y z a b c

theorem rootGroup_mul (x y z a b c : R) :
    rootGroup x y z * rootGroup a b c = rootGroup (x + a) (y + b) (z + c - y * a + x * b) := by
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) (one_mul _)
  exact root_product x y z a b c

theorem siegelGroup_mem_unipotent (x y z : R) :
    siegelGroup x y z ∈ unipotent .siegel R := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i j hij
    cases i <;> cases j <;> simp [grade] at hij
    all_goals
      rename_i a b
      fin_cases a <;> fin_cases b <;>
        simp [standard, siegelGroup, siegelMatrix]
  · intro i j hij
    cases i <;> cases j <;> simp [grade] at hij
    all_goals
      rename_i a b
      fin_cases a <;> fin_cases b <;>
        simp [standard, siegelGroup, siegelMatrix]

theorem rootGroup_mem_unipotent (x y z : R) :
    rootGroup x y z ∈ unipotent .klingen R := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i j hij
    cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b <;>
      simp [grade] at hij <;> simp [standard, rootGroup, rootMatrix]
  · intro i j hij
    cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b <;>
      simp [grade] at hij <;> simp [standard, rootGroup, rootMatrix]

/-- Every element of `unipotent .siegel R` is `siegelGroup x y z` for unique `x, y, z`. -/
theorem eq_siegelGroup_of_mem_unipotent {g : GSp R} (hg : g ∈ unipotent .siegel R) :
    g = siegelGroup (g.val.1.val (Sum.inl 0) (Sum.inr 0))
      (g.val.1.val (Sum.inl 0) (Sum.inr 1))
      (g.val.1.val (Sum.inl 1) (Sum.inr 1)) := by
  rcases hg with ⟨hμ, hlow, _⟩
  have hsym := g.property
  change (g.val.1.val)ᵀ * Matrix.J (Fin 2) R * g.val.1.val = (multiplier R g).val • Matrix.J (Fin 2) R at hsym
  rw [hμ, Units.val_one, one_smul] at hsym
  have hent : ∀ i j, grade .siegel j ≤ grade .siegel i → g.val.1.val i j = (1 : Four R) i j := by
    intro i j hij
    exact sub_eq_zero.mp (hlow i j hij)
  -- Symplectic condition gives `B 1 0 = B 0 1`
  have hsym10 : g.val.1.val (Sum.inl 1) (Sum.inr 0) = g.val.1.val (Sum.inl 0) (Sum.inr 1) := by
    have h0 := congrFun (congrFun hsym (Sum.inr 0)) (Sum.inr 1)
    have e00 := hent (Sum.inl 0) (Sum.inl 0) (by decide)
    have e01 := hent (Sum.inl 0) (Sum.inl 1) (by decide)
    have e10 := hent (Sum.inl 1) (Sum.inl 0) (by decide)
    have e11 := hent (Sum.inl 1) (Sum.inl 1) (by decide)
    have f00 := hent (Sum.inr 0) (Sum.inl 0) (by decide)
    have f01 := hent (Sum.inr 0) (Sum.inl 1) (by decide)
    have f10 := hent (Sum.inr 1) (Sum.inl 0) (by decide)
    have f11 := hent (Sum.inr 1) (Sum.inl 1) (by decide)
    have d00 := hent (Sum.inr 0) (Sum.inr 0) (by decide)
    have d01 := hent (Sum.inr 0) (Sum.inr 1) (by decide)
    have d10 := hent (Sum.inr 1) (Sum.inr 0) (by decide)
    have d11 := hent (Sum.inr 1) (Sum.inr 1) (by decide)
    simp only [Matrix.one_apply, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte] at e00 e01 e10 e11 f00 f01 f10 f11 d00 d01 d10 d11
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.J, Fintype.sum_sum_type,
      Fin.sum_univ_two, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
      reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, e00, e01, e10, e11, f00, f01, f10, f11, d00, d01, d10, d11] at h0
    linear_combination -h0
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) hμ
  ext i j
  cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b
  all_goals first
    | (rw [hent _ _ (by decide)]; simp [siegelGroup, siegelMatrix])
    | simp [siegelGroup, siegelMatrix, hsym10]

/-- Every element of `unipotent .klingen R` is `rootGroup x y z` for unique `x, y, z`. -/
theorem eq_rootGroup_of_mem_unipotent {g : GSp R} (hg : g ∈ unipotent .klingen R) :
    g = rootGroup (g.val.1.val (Sum.inl 0) (Sum.inr 1))
      (g.val.1.val (Sum.inr 1) (Sum.inr 0))
      (g.val.1.val (Sum.inl 0) (Sum.inr 0)) := by
  rcases hg with ⟨hμ, hlow, _⟩
  have hsym := g.property
  change (g.val.1.val)ᵀ * Matrix.J (Fin 2) R * g.val.1.val = (multiplier R g).val • Matrix.J (Fin 2) R at hsym
  rw [hμ, Units.val_one, one_smul] at hsym
  have hent : ∀ i j, grade .klingen j ≤ grade .klingen i → g.val.1.val i j = (1 : Four R) i j := by
    intro i j hij
    exact sub_eq_zero.mp (hlow i j hij)
  have e00 := hent (Sum.inl 0) (Sum.inl 0) (by decide)
  have e10 := hent (Sum.inl 1) (Sum.inl 0) (by decide)
  have e11 := hent (Sum.inl 1) (Sum.inl 1) (by decide)
  have e1f1 := hent (Sum.inl 1) (Sum.inr 1) (by decide)
  have f00 := hent (Sum.inr 0) (Sum.inl 0) (by decide)
  have f01 := hent (Sum.inr 0) (Sum.inl 1) (by decide)
  have f0f0 := hent (Sum.inr 0) (Sum.inr 0) (by decide)
  have f0f1 := hent (Sum.inr 0) (Sum.inr 1) (by decide)
  have f10 := hent (Sum.inr 1) (Sum.inl 0) (by decide)
  have f11 := hent (Sum.inr 1) (Sum.inl 1) (by decide)
  have f1f1 := hent (Sum.inr 1) (Sum.inr 1) (by decide)
  simp only [Matrix.one_apply, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
    Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte] at e00 e10 e11 e1f1 f00 f01 f0f0 f0f1 f10 f11 f1f1
  have h01 : g.val.1.val (Sum.inl 0) (Sum.inl 1) = -g.val.1.val (Sum.inr 1) (Sum.inr 0) := by
    have h := congrFun (congrFun hsym (Sum.inl 1)) (Sum.inr 0)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.J, Fintype.sum_sum_type,
      Fin.sum_univ_two, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
      reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, e00, e10, e11, e1f1, f00, f01, f0f0, f0f1, f10, f11, f1f1] at h
    linear_combination -h
  have h1f0 : g.val.1.val (Sum.inl 1) (Sum.inr 0) = g.val.1.val (Sum.inl 0) (Sum.inr 1) := by
    have h := congrFun (congrFun hsym (Sum.inr 0)) (Sum.inr 1)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.J, Fintype.sum_sum_type,
      Fin.sum_univ_two, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
      reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, e00, e10, e11, e1f1, f00, f01, f0f0, f0f1, f10, f11, f1f1] at h
    linear_combination -h
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) hμ
  ext i j
  cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b
  all_goals first
    | (rw [hent _ _ (by decide)]; simp [rootGroup, rootMatrix])
    | simp [rootGroup, rootMatrix, h01, h1f0]

/-- Unified coordinate map `R × R × R → unipotent p R` for both parabolics `p`. -/
def unipotentOf (p : Parabolic) (x y z : R) : unipotent p R :=
  match p with
  | .siegel => ⟨siegelGroup x y z, siegelGroup_mem_unipotent x y z⟩
  | .klingen => ⟨rootGroup x y z, rootGroup_mem_unipotent x y z⟩

/-- Unified coordinate readout `unipotent p R → R × R × R`. -/
def unipotentCoords (p : Parabolic) (g : unipotent p R) : R × R × R :=
  match p with
  | .siegel => (g.val.val.1.val (Sum.inl 0) (Sum.inr 0),
                g.val.val.1.val (Sum.inl 0) (Sum.inr 1),
                g.val.val.1.val (Sum.inl 1) (Sum.inr 1))
  | .klingen => (g.val.val.1.val (Sum.inl 0) (Sum.inr 1),
                 g.val.val.1.val (Sum.inr 1) (Sum.inr 0),
                 g.val.val.1.val (Sum.inl 0) (Sum.inr 0))

theorem unipotentCoords_of (p : Parabolic) (x y z : R) :
    unipotentCoords p (unipotentOf p x y z) = (x, y, z) := by
  cases p <;> simp [unipotentCoords, unipotentOf, siegelGroup, siegelMatrix, rootGroup, rootMatrix]

theorem unipotentOf_coords (p : Parabolic) (g : unipotent p R) :
    let c := unipotentCoords p g
    unipotentOf p c.1 c.2.1 c.2.2 = g := by
  cases p
  · apply Subtype.ext
    exact (eq_siegelGroup_of_mem_unipotent g.property).symm
  · apply Subtype.ext
    exact (eq_rootGroup_of_mem_unipotent g.property).symm

end UnipotentParam

/-! ### 3. Adelic Parametrization & Compactness of `Orbit ℚ p` -/

/-- Parametrize `radical ℚ p` by triples of rational adeles `𝔸[ℚ] × 𝔸[ℚ] × 𝔸[ℚ]`. -/
def radicalOf (p : Parabolic) (x y z : 𝔸[ℚ]) : radical ℚ p :=
  ⟨((unipotentOf p x.1 y.1 z.1).val, (unipotentOf p x.2 y.2 z.2).val),
    ⟨(unipotentOf p x.1 y.1 z.1).property, (unipotentOf p x.2 y.2 z.2).property⟩⟩

/-- Inverse coordinate map `radical ℚ p → 𝔸[ℚ] × 𝔸[ℚ] × 𝔸[ℚ]`. -/
def radicalCoords (p : Parabolic) (g : radical ℚ p) : 𝔸[ℚ] × 𝔸[ℚ] × 𝔸[ℚ] :=
  let c₁ := unipotentCoords p ⟨g.val.1, g.property.1⟩
  let c₂ := unipotentCoords p ⟨g.val.2, g.property.2⟩
  ((c₁.1, c₂.1), (c₁.2.1, c₂.2.1), (c₁.2.2, c₂.2.2))

theorem radicalCoords_of (p : Parabolic) (x y z : 𝔸[ℚ]) :
    radicalCoords p (radicalOf p x y z) = (x, y, z) := by
  cases p <;>
    (simp [radicalCoords, radicalOf, unipotentCoords, unipotentOf, siegelGroup, siegelMatrix,
      rootGroup, rootMatrix]; rfl)

theorem radicalOf_coords (p : Parabolic) (g : radical ℚ p) :
    let c := radicalCoords p g
    radicalOf p c.1 c.2.1 c.2.2 = g := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val (unipotentOf_coords p ⟨g.val.1, g.property.1⟩)
  · exact congrArg Subtype.val (unipotentOf_coords p ⟨g.val.2, g.property.2⟩)

theorem radicalOf_mul_siegel (x y z a b c : 𝔸[ℚ]) :
    radicalOf .siegel x y z * radicalOf .siegel a b c =
      radicalOf .siegel (x + a) (y + b) (z + c) := by
  apply Subtype.ext
  exact Prod.ext (siegelGroup_mul _ _ _ _ _ _) (siegelGroup_mul _ _ _ _ _ _)

theorem radicalOf_mul_klingen (x y z a b c : 𝔸[ℚ]) :
    radicalOf .klingen x y z * radicalOf .klingen a b c =
      radicalOf .klingen (x + a) (y + b) (z + c - y * a + x * b) := by
  apply Subtype.ext
  exact Prod.ext (rootGroup_mul _ _ _ _ _ _) (rootGroup_mul _ _ _ _ _ _)

theorem baseChange_unipotentOf {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Parabolic) (x y z : R) :
    baseChange f (unipotentOf p x y z).val = (unipotentOf p (f x) (f y) (f z)).val := by
  cases p
  · apply Subtype.ext
    refine Prod.ext (Units.ext ?_) (Units.ext (map_one f))
    change (siegelMatrix x y z).map f = siegelMatrix (f x) (f y) (f z)
    ext i j
    cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b <;>
      simp [siegelMatrix]
  · apply Subtype.ext
    refine Prod.ext (Units.ext ?_) (Units.ext (map_one f))
    change (rootMatrix x y z).map f = rootMatrix (f x) (f y) (f z)
    ext i j
    cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b <;>
      simp [rootMatrix]

theorem radicalOf_rat_mem_principal (p : Parabolic) (q₁ q₂ q₃ : ℚ) :
    radicalOf p (ratDiag q₁) (ratDiag q₂) (ratDiag q₃) ∈
      (principal ℚ).subgroupOf (radical ℚ p) := by
  change (radicalOf p (ratDiag q₁) (ratDiag q₂) (ratDiag q₃)).val ∈ principal ℚ
  refine ⟨(unipotentOf p q₁ q₂ q₃).val, ?_⟩
  exact Prod.ext (baseChange_unipotentOf (algebraMap ℚ (InfiniteAdeleRing ℚ)) p q₁ q₂ q₃)
    (baseChange_unipotentOf (algebraMap ℚ 𝔸ᶠ[ℚ]) p q₁ q₂ q₃)

private theorem continuous_unipotentOf {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (p : Parabolic) :
    Continuous (fun t : R × R × R => (unipotentOf p t.1 t.2.1 t.2.2).val) := by
  cases p
  · apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ continuous_const
    apply Units.continuous_iff.mpr
    constructor <;>
    · apply continuous_matrix; intro i j
      cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b <;>
        simp only [unipotentOf, siegelGroup, siegelMatrix, fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.one_apply,
          Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, zero_ne_one,
          one_ne_zero, ↓reduceIte] <;>
        fun_prop
  · apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ continuous_const
    apply Units.continuous_iff.mpr
    constructor <;>
    · apply continuous_matrix; intro i j
      cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b <;>
        simp only [unipotentOf, rootGroup, rootMatrix, fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.zero_apply, Fin.isValue] <;>
        fun_prop

private theorem continuous_unipotentOf_inf (p : Parabolic) :
    Continuous (fun t : InfiniteAdeleRing ℚ × InfiniteAdeleRing ℚ × InfiniteAdeleRing ℚ =>
      (unipotentOf p t.1 t.2.1 t.2.2).val) :=
  continuous_unipotentOf (R := InfiniteAdeleRing ℚ) p

private theorem continuous_unipotentOf_fin (p : Parabolic) :
    Continuous (fun t : 𝔸ᶠ[ℚ] × 𝔸ᶠ[ℚ] × 𝔸ᶠ[ℚ] => (unipotentOf p t.1 t.2.1 t.2.2).val) :=
  continuous_unipotentOf (R := 𝔸ᶠ[ℚ]) p

theorem continuous_radicalOf (p : Parabolic) :
    Continuous (fun t : 𝔸[ℚ] × 𝔸[ℚ] × 𝔸[ℚ] => radicalOf p t.1 t.2.1 t.2.2) := by
  apply Continuous.subtype_mk
  have h1 : Continuous (fun t : 𝔸[ℚ] × 𝔸[ℚ] × 𝔸[ℚ] =>
      (unipotentOf p t.1.1 t.2.1.1 t.2.2.1).val) :=
    (continuous_unipotentOf_inf p).comp
      (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_fst.comp (continuous_fst.comp continuous_snd))
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have h2 : Continuous (fun t : 𝔸[ℚ] × 𝔸[ℚ] × 𝔸[ℚ] =>
      (unipotentOf p t.1.2 t.2.1.2 t.2.2.2).val) :=
    (continuous_unipotentOf_fin p).comp
      (Continuous.prodMk (continuous_snd.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp (continuous_fst.comp continuous_snd))
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact h1.prodMk h2

/-- Map from the triple fundamental box `AdeleBox³` to `Orbit ℚ p`. -/
def boxToOrbit (p : Parabolic) (b : AdeleBox × AdeleBox × AdeleBox) : Orbit ℚ p :=
  QuotientGroup.mk (radicalOf p (boxVal b.1) (boxVal b.2.1) (boxVal b.2.2))

private theorem continuous_unipotentOf_inf_comp (p : Parabolic) {X : Type} [TopologicalSpace X]
    {f₁ f₂ f₃ : X → InfiniteAdeleRing ℚ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous (fun x => (unipotentOf p (f₁ x) (f₂ x) (f₃ x)).val) :=
  (continuous_unipotentOf_inf p).comp (h₁.prodMk (h₂.prodMk h₃))

private theorem continuous_unipotentOf_fin_comp (p : Parabolic) {X : Type} [TopologicalSpace X]
    {f₁ f₂ f₃ : X → 𝔸ᶠ[ℚ]}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous (fun x => (unipotentOf p (f₁ x) (f₂ x) (f₃ x)).val) :=
  (continuous_unipotentOf_fin p).comp (h₁.prodMk (h₂.prodMk h₃))

theorem continuous_boxToOrbit (p : Parabolic) : Continuous (boxToOrbit p) := by
  have h1 := continuous_unipotentOf_inf_comp p (X := AdeleBox × AdeleBox × AdeleBox)
    (ratInfRingEquiv_symm_continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
    (ratInfRingEquiv_symm_continuous.comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))))
    (ratInfRingEquiv_symm_continuous.comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have h2 := continuous_unipotentOf_fin_comp p
    (f₁ := fun b : AdeleBox × AdeleBox × AdeleBox => b.1.2.val)
    (f₂ := fun b : AdeleBox × AdeleBox × AdeleBox => b.2.1.2.val)
    (f₃ := fun b : AdeleBox × AdeleBox × AdeleBox => b.2.2.2.val)
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_snd)))
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hrad : Continuous (fun b : AdeleBox × AdeleBox × AdeleBox =>
      radicalOf p (boxVal b.1) (boxVal b.2.1) (boxVal b.2.2)) := by
    rw [continuous_induced_rng]
    exact h1.prodMk h2
  exact continuous_quot_mk.comp hrad

/-- Every element of `Orbit ℚ p` has a representative in `boxToOrbit p`! -/
theorem boxToOrbit_surjective (p : Parabolic) : Function.Surjective (boxToOrbit p) := by
  intro u
  induction u using QuotientGroup.induction_on with
  | _ g =>
    rcases hg : radicalCoords p g with ⟨x, y, z⟩
    have hgeq : g = radicalOf p x y z := by
      have h := radicalOf_coords p g
      rw [hg] at h
      exact h.symm
    cases p
    · refine ⟨(boxPart x, boxPart y, boxPart z), ?_⟩
      change QuotientGroup.mk (radicalOf .siegel (boxVal (boxPart x)) (boxVal (boxPart y))
          (boxVal (boxPart z))) = QuotientGroup.mk g
      rw [hgeq, QuotientGroup.eq]
      have hmul : (radicalOf .siegel (boxVal (boxPart x)) (boxVal (boxPart y))
          (boxVal (boxPart z)))⁻¹ * radicalOf .siegel x y z =
          radicalOf .siegel (ratDiag (ratPart x)) (ratDiag (ratPart y)) (ratDiag (ratPart z)) := by
        rw [inv_mul_eq_iff_eq_mul, radicalOf_mul_siegel]
        congr 1
        · rw [add_comm]; exact adele_eq_ratPart_add_boxPart x
        · rw [add_comm]; exact adele_eq_ratPart_add_boxPart y
        · rw [add_comm]; exact adele_eq_ratPart_add_boxPart z
      rw [hmul]
      exact radicalOf_rat_mem_principal .siegel _ _ _
    · let q₁ := ratPart x
      let q₂ := ratPart y
      let b₁ := boxPart x
      let b₂ := boxPart y
      let z_adj : 𝔸[ℚ] := z + boxVal b₂ * ratDiag q₁ - boxVal b₁ * ratDiag q₂
      let q₃ := ratPart z_adj
      let b₃ := boxPart z_adj
      refine ⟨(b₁, b₂, b₃), ?_⟩
      change QuotientGroup.mk (radicalOf .klingen (boxVal b₁) (boxVal b₂) (boxVal b₃)) =
        QuotientGroup.mk g
      rw [hgeq, QuotientGroup.eq]
      have hmul : (radicalOf .klingen (boxVal b₁) (boxVal b₂) (boxVal b₃))⁻¹ *
          radicalOf .klingen x y z =
          radicalOf .klingen (ratDiag q₁) (ratDiag q₂) (ratDiag q₃) := by
        rw [inv_mul_eq_iff_eq_mul, radicalOf_mul_klingen]
        have hx : x = boxVal b₁ + ratDiag q₁ := by
          rw [add_comm]; exact adele_eq_ratPart_add_boxPart x
        have hy : y = boxVal b₂ + ratDiag q₂ := by
          rw [add_comm]; exact adele_eq_ratPart_add_boxPart y
        have hz : z = boxVal b₃ + ratDiag q₃ - boxVal b₂ * ratDiag q₁ + boxVal b₁ * ratDiag q₂ := by
          have hza := adele_eq_ratPart_add_boxPart z_adj
          dsimp only [z_adj, q₃, b₃] at hza
          linear_combination hza
        rw [hx, hy, hz]
      rw [hmul]
      exact radicalOf_rat_mem_principal .klingen _ _ _

/-- **Canonical Compactness Discharge (`CompactSpace (Orbit ℚ p)`)**:
both Siegel and Klingen unipotent orbits over `ℚ` are compact unconditionally! -/
theorem orbit_compactSpace (p : Parabolic) : CompactSpace (Orbit ℚ p) := by
  let ClosedBox : Type := Set.Icc (0 : ℝ) 1 × (intSubring ℚ)
  have : CompactSpace (intSubring ℚ) := isCompact_iff_compactSpace.mp (intSubring_isCompact ℚ)
  have : CompactSpace ClosedBox := inferInstance
  let cval : ClosedBox → 𝔸[ℚ] := fun b => (ratInfRingEquiv.symm b.1.val, b.2.val)
  have hcval : Continuous cval :=
    (ratInfRingEquiv_symm_continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have h1 := continuous_unipotentOf_inf_comp p (X := ClosedBox × ClosedBox × ClosedBox)
    (ratInfRingEquiv_symm_continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
    (ratInfRingEquiv_symm_continuous.comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))))
    (ratInfRingEquiv_symm_continuous.comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have h2 := continuous_unipotentOf_fin_comp p
    (f₁ := fun b : ClosedBox × ClosedBox × ClosedBox => b.1.2.val)
    (f₂ := fun b : ClosedBox × ClosedBox × ClosedBox => b.2.1.2.val)
    (f₃ := fun b : ClosedBox × ClosedBox × ClosedBox => b.2.2.2.val)
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_snd)))
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  let Φ : ClosedBox × ClosedBox × ClosedBox → Orbit ℚ p :=
    fun b => QuotientGroup.mk (radicalOf p (cval b.1) (cval b.2.1) (cval b.2.2))
  have hΦ_rad : Continuous (fun b : ClosedBox × ClosedBox × ClosedBox =>
      radicalOf p (cval b.1) (cval b.2.1) (cval b.2.2)) := by
    rw [continuous_induced_rng]
    exact h1.prodMk h2
  have hΦ_cont : Continuous Φ := continuous_quot_mk.comp hΦ_rad
  have hΦ_surj : Function.Surjective Φ := by
    intro u
    obtain ⟨⟨b₁, b₂, b₃⟩, rfl⟩ := boxToOrbit_surjective p u
    let liftB : AdeleBox → ClosedBox := fun b => (⟨b.1.val, Set.Ico_subset_Icc_self b.1.property⟩, b.2)
    exact ⟨(liftB b₁, liftB b₂, liftB b₃), rfl⟩
  rw [← isCompact_univ_iff, ← hΦ_surj.range_eq]
  exact isCompact_range hΦ_cont

/-! ### 4. Canonical `radical ℚ p`-Invariant Borel Probability Measure on `Orbit ℚ p` -/

/-- Canonical Borel measurable space on `Orbit ℚ p`. -/
@[instance_reducible]
def orbitMeasurableSpace (p : Parabolic) : MeasurableSpace (Orbit ℚ p) :=
  borel (Orbit ℚ p)

theorem orbitBorelSpace (p : Parabolic) :
    @BorelSpace (Orbit ℚ p) _ (orbitMeasurableSpace p) :=
  @BorelSpace.mk (Orbit ℚ p) _ (orbitMeasurableSpace p) rfl

theorem orbitMeasurableConstSMul (p : Parabolic) :
    @MeasurableConstSMul (radical ℚ p) (Orbit ℚ p) _ (orbitMeasurableSpace p) := by
  let _ : MeasurableSpace (Orbit ℚ p) := orbitMeasurableSpace p
  have : BorelSpace (Orbit ℚ p) := orbitBorelSpace p
  have : ContinuousConstSMul (radical ℚ p) (Orbit ℚ p) := inferInstance
  exact ⟨fun g => (continuous_const_smul g).measurable⟩

section BoxMeasure

private local instance : MeasurableSpace 𝔸ᶠ[ℚ] := borel 𝔸ᶠ[ℚ]
private local instance : BorelSpace 𝔸ᶠ[ℚ] := ⟨rfl⟩
private local instance : T2Space 𝔸ᶠ[ℚ] := finite_t2 ℚ
private local instance : SecondCountableTopology 𝔸ᶠ[ℚ] := finite_countable ℚ
private local instance : CompactSpace (intSubring ℚ) :=
  isCompact_iff_compactSpace.mp (intSubring_isCompact ℚ)
private local instance : BorelSpace (intSubring ℚ) := Subtype.borelSpace _
private local instance : MeasurableSpace (InfiniteAdeleRing ℚ) := borel (InfiniteAdeleRing ℚ)
private local instance : BorelSpace (InfiniteAdeleRing ℚ) := ⟨rfl⟩
private local instance : T2Space (InfiniteAdeleRing ℚ) := infinite_t2 ℚ
private local instance : SecondCountableTopology (InfiniteAdeleRing ℚ) := infinite_countable ℚ
private local instance : MeasurableSpace 𝔸[ℚ] :=
  inferInstanceAs (MeasurableSpace (InfiniteAdeleRing ℚ × 𝔸ᶠ[ℚ]))
private local instance : SecondCountableTopology 𝔸[ℚ] :=
  inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing ℚ × 𝔸ᶠ[ℚ]))
private local instance : BorelSpace 𝔸[ℚ] :=
  inferInstanceAs (BorelSpace (InfiniteAdeleRing ℚ × 𝔸ᶠ[ℚ]))
private local instance : SecondCountableTopology (intSubring ℚ) :=
  TopologicalSpace.Subtype.secondCountableTopology (intSubring ℚ : Set 𝔸ᶠ[ℚ])
private local instance : BorelSpace AdeleBox := inferInstance
private local instance : SecondCountableTopology AdeleBox := inferInstance
private local instance : BorelSpace (AdeleBox × AdeleBox) := inferInstance
private local instance : SecondCountableTopology (AdeleBox × AdeleBox) := inferInstance
private local instance : BorelSpace (AdeleBox × AdeleBox × AdeleBox) := inferInstance

/-- Canonical Borel probability measure on the compact additive group `intSubring ℚ`. -/
private def intHaar : Measure (intSubring ℚ) :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (intSubring ℚ))

private theorem intHaar_isProb : IsProbabilityMeasure intHaar := by
  constructor
  rw [intHaar, ← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

/-- Canonical Borel probability measure on `[0, 1)`. -/
private def unitIntervalMeasure : Measure (Set.Ico (0 : ℝ) 1) :=
  Measure.comap Subtype.val volume

private theorem unitIntervalMeasure_isProb : IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  dsimp only [unitIntervalMeasure]
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun s hs => MeasurableSet.subtype_image measurableSet_Ico hs) _ MeasurableSet.univ]
  rw [Set.image_univ, Subtype.range_coe, Real.volume_Ico]
  norm_num

/-- Product Borel probability measure on `AdeleBox = [0, 1) × ℤ̂`. -/
private def boxMeasure : Measure AdeleBox :=
  unitIntervalMeasure.prod intHaar

private theorem boxMeasure_isProb : IsProbabilityMeasure boxMeasure := by
  have : IsProbabilityMeasure intHaar := intHaar_isProb
  have : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProb
  exact Measure.prod.instIsProbabilityMeasure unitIntervalMeasure intHaar

private theorem unitInterval_add_preserving (t : ℝ) :
    MeasurePreserving
      (fun x : Set.Ico (0 : ℝ) 1 => (⟨Int.fract (t + x.val), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
        Set.Ico (0 : ℝ) 1))
      unitIntervalMeasure unitIntervalMeasure := by
  let f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1 :=
    fun x => ⟨Int.fract (t + x.val), Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hf_meas : Measurable f :=
    (measurable_fract.comp (measurable_const.add measurable_subtype_coe)).subtype_mk
  refine ⟨hf_meas, ?_⟩
  let a : ℝ := Int.fract t
  have ha0 : 0 ≤ a := Int.fract_nonneg t
  have ha1 : a < 1 := Int.fract_lt_one t
  have hf_eq : ∀ x : Set.Ico (0 : ℝ) 1,
      (f x).val = if x.val < 1 - a then x.val + a else x.val + a - 1 := by
    intro x
    have hft : Int.fract (t + x.val) = Int.fract (a + x.val) := by
      have : t + x.val = (a + x.val) + ⌊t⌋ := by
        dsimp only [a]; rw [Int.fract]; ring
      rw [this, Int.fract_add_intCast]
    change Int.fract (t + x.val) = _
    rw [hft]
    split_ifs with hlt
    · rw [Int.fract_eq_self.mpr ⟨by linarith [x.2.1], by linarith⟩]; ring
    · have hge : 1 - a ≤ x.val := not_lt.mp hlt
      have h1 : a + x.val = (x.val + a - 1) + (1 : ℤ) := by push_cast; ring
      rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith [x.2.2]⟩]
  ext s hs
  rw [Measure.map_apply hf_meas hs]
  dsimp only [unitIntervalMeasure]
  rw [Measure.comap_apply _ Subtype.val_injective
      (fun u hu => MeasurableSet.subtype_image measurableSet_Ico hu) _ (hf_meas hs),
    Measure.comap_apply _ Subtype.val_injective
      (fun u hu => MeasurableSet.subtype_image measurableSet_Ico hu) _ hs]
  let S : Set ℝ := Subtype.val '' s
  have hS_meas : MeasurableSet S := MeasurableSet.subtype_image measurableSet_Ico hs
  have hS_sub : S ⊆ Set.Ico 0 1 := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  let S₁ : Set ℝ := S ∩ Set.Ico a 1
  let S₂ : Set ℝ := S ∩ Set.Ico 0 a
  have hS_union : S = S₁ ∪ S₂ := by
    ext y
    constructor
    · intro hy
      have h01 := hS_sub hy
      by_cases hya : a ≤ y
      · exact Or.inl ⟨hy, hya, h01.2⟩
      · exact Or.inr ⟨hy, h01.1, not_le.mp hya⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hS_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2.1 h2.2.2
  have hpre : Subtype.val '' (f ⁻¹' s) = ((fun r => r + a) ⁻¹' S₁) ∪ ((fun r => r + (a - 1)) ⁻¹' S₂) := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hfx : (f x).val ∈ S := ⟨f x, hx, rfl⟩
      rw [hf_eq x] at hfx
      split_ifs at hfx with hlt
      · left
        exact ⟨hfx, by linarith [x.2.1], by linarith⟩
      · right
        have hge : 1 - a ≤ x.val := not_lt.mp hlt
        refine ⟨by simpa [sub_eq_add_neg, add_assoc] using hfx, by linarith, by linarith [x.2.2]⟩
    · rintro (⟨hrS, hra, hr1⟩ | ⟨hrS, hr0, hra⟩)
      · have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨r, hr_mem⟩, ?_, rfl⟩
        rcases hrS with ⟨y, hy, hyeq⟩
        have hlt : r < 1 - a := by linarith
        have hfeq : f ⟨r, hr_mem⟩ = y := Subtype.ext (by
          rw [hf_eq ⟨r, hr_mem⟩, if_pos hlt]; exact hyeq.symm)
        simpa [hfeq] using hy
      · have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨r, hr_mem⟩, ?_, rfl⟩
        rcases hrS with ⟨y, hy, hyeq⟩
        have hnlt : ¬ r < 1 - a := by linarith
        have hfeq : f ⟨r, hr_mem⟩ = y := Subtype.ext (by
          rw [hf_eq ⟨r, hr_mem⟩, if_neg hnlt]; linarith)
        simpa [hfeq] using hy
  have hpre_disj : Disjoint ((fun r => r + a) ⁻¹' S₁) ((fun r => r + (a - 1)) ⁻¹' S₂) :=
    Set.disjoint_left.mpr fun r h1 h2 => by linarith [h1.2.2, h2.2.1]
  have hS₁_meas : MeasurableSet S₁ := hS_meas.inter measurableSet_Ico
  have hS₂_meas : MeasurableSet S₂ := hS_meas.inter measurableSet_Ico
  rw [hpre, measure_union hpre_disj ((measurable_id.add_const _) hS₂_meas),
    measure_preimage_add_right volume a S₁,
    measure_preimage_add_right volume (a - 1) S₂]
  change volume S₁ + volume S₂ = volume S
  rw [hS_union, measure_union hS_disj hS₂_meas]

/-- General Fubini/Tonelli skew-product invariance lemma: if `f` preserves `μ` and each fiber map
`g x` preserves `ν`, then `(x, y) ↦ (f x, g x y)` preserves `μ.prod ν`. -/
private theorem measurePreserving_skewProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X → X} {g : X → Y → Y}
    (hf : MeasurePreserving f μ μ)
    (hmeas : Measurable (fun p : X × Y => (f p.1, g p.1 p.2)))
    (hg : ∀ x, MeasurePreserving (g x) ν ν) :
    MeasurePreserving (fun p : X × Y => (f p.1, g p.1 p.2)) (μ.prod ν) (μ.prod ν) := by
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs), Measure.prod_apply hs]
  have hfiber : ∀ x : X,
      ν (Prod.mk x ⁻¹' ((fun p : X × Y => (f p.1, g p.1 p.2)) ⁻¹' s)) =
      ν (Prod.mk (f x) ⁻¹' s) := by
    intro x
    have hpre : Prod.mk x ⁻¹' ((fun p : X × Y => (f p.1, g p.1 p.2)) ⁻¹' s) =
        (g x) ⁻¹' (Prod.mk (f x) ⁻¹' s) := rfl
    rw [hpre]
    exact (hg x).measure_preimage (measurable_prodMk_left hs).nullMeasurableSet
  simp_rw [hfiber]
  exact hf.lintegral_comp (measurable_measure_prodMk_left hs)

/-- Measurability of `boxPart : 𝔸[ℚ] → AdeleBox` using the countable clopen coset cover
`ℝ × (q + intSubring ℚ)` (`q : ℚ`) of `𝔸[ℚ]`. -/
private theorem measurable_boxPart : Measurable boxPart := by
  let U (q : ℚ) : Set 𝔸[ℚ] := { x | x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q ∈ intSubring ℚ }
  have hU_open : ∀ q : ℚ, IsOpen (U q) := fun q =>
    (intSubring_isOpen ℚ).preimage (continuous_snd.sub continuous_const)
  have hU_cover : (⋃ q : ℚ, U q) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_rat_sub_mem_intSubring x.2
  have hformula : ∀ (q : ℚ) (x : 𝔸[ℚ]) (hx : x ∈ U q),
      boxPart x =
        (⟨Int.fract (ratInfRingEquiv x.1 - q), Int.fract_nonneg _, Int.fract_lt_one _⟩,
         ⟨x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q - algebraMap ℚ 𝔸ᶠ[ℚ] (⌊ratInfRingEquiv x.1 - q⌋ : ℚ),
           sub_mem hx ((rat_mem_intSubring_iff _).mpr ⟨_, rfl⟩)⟩) := by
    intro q x hx
    let r_inf : ℝ := ratInfRingEquiv x.1 - q
    let n : ℤ := ⌊r_inf⌋
    let b : AdeleBox :=
      (⟨Int.fract r_inf, Int.fract_nonneg _, Int.fract_lt_one _⟩,
       ⟨x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q - algebraMap ℚ 𝔸ᶠ[ℚ] (n : ℚ),
         sub_mem hx ((rat_mem_intSubring_iff _).mpr ⟨n, rfl⟩)⟩)
    have hdecomp : x = ratDiag (q + n) + boxVal b := by
      apply Prod.ext
      · apply ratInfRingEquiv.injective
        change ratInfRingEquiv x.1 =
          ratInfRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) (q + n) +
            ratInfRingEquiv.symm (Int.fract r_inf))
        rw [map_add, ratInfRingEquiv_algebraMap, ratInfRingEquiv.apply_symm_apply]
        push_cast
        have hfl := Int.floor_add_fract r_inf
        dsimp only [r_inf, n] at hfl ⊢
        linarith
      · change x.2 = algebraMap ℚ 𝔸ᶠ[ℚ] (q + n) +
            (x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q - algebraMap ℚ 𝔸ᶠ[ℚ] (n : ℚ))
        rw [map_add]
        ring
    exact (ratPart_boxPart_unique hdecomp).2.symm
  intro s hs
  have heq : boxPart ⁻¹' s = ⋃ q : ℚ, U q ∩ boxPart ⁻¹' s := by
    rw [← Set.iUnion_inter, hU_cover, Set.univ_inter]
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  let f_q : 𝔸[ℚ] → ℝ × 𝔸ᶠ[ℚ] := fun x =>
    (Int.fract (ratInfRingEquiv x.1 - q),
     x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q - algebraMap ℚ 𝔸ᶠ[ℚ] (⌊ratInfRingEquiv x.1 - q⌋ : ℚ))
  have hf_q_meas : Measurable f_q := by
    have hfst_m : Measurable (fun x : 𝔸[ℚ] => x.1) :=
      measurable_fst (α := InfiniteAdeleRing ℚ) (β := 𝔸ᶠ[ℚ])
    have hsnd_m : Measurable (fun x : 𝔸[ℚ] => x.2) :=
      measurable_snd (α := InfiniteAdeleRing ℚ) (β := 𝔸ᶠ[ℚ])
    have hinf_m : Measurable (fun x : 𝔸[ℚ] => ratInfRingEquiv x.1 - q) :=
      (ratInfRingEquiv_continuous.measurable.comp hfst_m).sub measurable_const
    have h1 : Measurable (fun x : 𝔸[ℚ] => Int.fract (ratInfRingEquiv x.1 - q)) :=
      measurable_fract.comp hinf_m
    have hfl_m : Measurable (fun x : 𝔸[ℚ] => (⌊ratInfRingEquiv x.1 - q⌋ : ℤ)) :=
      Int.measurable_floor.comp hinf_m
    have hcast_m : Measurable (fun x : 𝔸[ℚ] => algebraMap ℚ 𝔸ᶠ[ℚ] (⌊ratInfRingEquiv x.1 - q⌋ : ℚ)) :=
      (measurable_of_countable (fun n : ℤ => algebraMap ℚ 𝔸ᶠ[ℚ] (n : ℚ))).comp hfl_m
    have h2 : Measurable (fun x : 𝔸[ℚ] =>
        x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q - algebraMap ℚ 𝔸ᶠ[ℚ] (⌊ratInfRingEquiv x.1 - q⌋ : ℚ)) :=
      (hsnd_m.sub measurable_const).sub hcast_m
    exact h1.prodMk h2
  let emb : AdeleBox → ℝ × 𝔸ᶠ[ℚ] := Prod.map Subtype.val Subtype.val
  have hemb : MeasurableEmbedding emb := by
    have h1 : MeasurableEmbedding (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ico
    have h2 : MeasurableEmbedding (Subtype.val : intSubring ℚ → 𝔸ᶠ[ℚ]) :=
      MeasurableEmbedding.subtype_coe (intSubring_isOpen ℚ).measurableSet
    exact h1.prodMap h2
  have hinter : U q ∩ boxPart ⁻¹' s = U q ∩ f_q ⁻¹' (emb '' s) := by
    ext x
    constructor
    · rintro ⟨hxU, hxs⟩
      refine ⟨hxU, boxPart x, hxs, ?_⟩
      rw [hformula q x hxU]
      rfl
    · rintro ⟨hxU, b, hbs, hbe⟩
      refine ⟨hxU, ?_⟩
      have hbx : boxPart x = b := by
        apply hemb.injective
        rw [hformula q x hxU]
        exact hbe.symm
      change boxPart x ∈ s
      rwa [hbx]
  rw [hinter]
  exact (hU_open q).measurableSet.inter (hf_q_meas (hemb.measurableSet_image.mpr hs))

/-- Translation by ANY adele `α : 𝔸[ℚ]` on `AdeleBox` via `b ↦ boxPart (α + boxVal b)`
preserves `boxMeasure`! -/
private theorem boxPart_add_measurePreserving (α : 𝔸[ℚ]) :
    MeasurePreserving (fun b : AdeleBox => boxPart (α + boxVal b)) boxMeasure boxMeasure := by
  have : IsAddHaarMeasure intHaar := by
    dsimp only [intHaar]
    infer_instance
  have : IsProbabilityMeasure intHaar := intHaar_isProb
  have : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProb
  let c := boxPart α
  let intElem (n : ℤ) : intSubring ℚ :=
    ⟨algebraMap ℚ 𝔸ᶠ[ℚ] (n : ℚ), (rat_mem_intSubring_iff (n : ℚ)).mpr ⟨n, rfl⟩⟩
  let f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1 :=
    fun x => ⟨Int.fract (c.1.val + x.val), Int.fract_nonneg _, Int.fract_lt_one _⟩
  let g : Set.Ico (0 : ℝ) 1 → intSubring ℚ → intSubring ℚ :=
    fun x y => (c.2 - intElem ⌊c.1.val + x.val⌋) + y
  have heq : (fun b : AdeleBox => boxPart (α + boxVal b)) = fun b => (f b.1, g b.1 b.2) := by
    funext b
    let n : ℤ := ⌊c.1.val + b.1.val⌋
    have hdecomp : α + boxVal b = ratDiag (ratPart α + n) + boxVal (f b.1, g b.1 b.2) := by
      have hα := adele_eq_ratPart_add_boxPart α
      apply Prod.ext
      · apply ratInfRingEquiv.injective
        have hα1 := congrArg (fun z : 𝔸[ℚ] => ratInfRingEquiv z.1) hα
        change ratInfRingEquiv α.1 = ratInfRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) (ratPart α) +
            ratInfRingEquiv.symm c.1.val) at hα1
        rw [map_add, ratInfRingEquiv_algebraMap, ratInfRingEquiv.apply_symm_apply] at hα1
        change ratInfRingEquiv (α.1 + ratInfRingEquiv.symm b.1.val) =
          ratInfRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) (ratPart α + n) +
            ratInfRingEquiv.symm (Int.fract (c.1.val + b.1.val)))
        rw [map_add, map_add, ratInfRingEquiv_algebraMap, ratInfRingEquiv.apply_symm_apply,
          ratInfRingEquiv.apply_symm_apply, hα1]
        push_cast
        have hfl := Int.floor_add_fract (c.1.val + b.1.val)
        dsimp only [n] at hfl ⊢
        linarith
      · have hα2 : α.2 = algebraMap ℚ 𝔸ᶠ[ℚ] (ratPart α) + c.2.val := congrArg Prod.snd hα
        change α.2 + b.2.val =
          algebraMap ℚ 𝔸ᶠ[ℚ] (ratPart α + n) + (c.2.val - algebraMap ℚ 𝔸ᶠ[ℚ] (n : ℚ) + b.2.val)
        rw [hα2, map_add]
        ring
    exact (ratPart_boxPart_unique hdecomp).2.symm
  rw [heq]
  have hmeas : Measurable (fun b : AdeleBox => (f b.1, g b.1 b.2)) := by
    rw [← heq]
    exact measurable_boxPart.comp (continuous_const.add continuous_boxVal).measurable
  refine measurePreserving_skewProd (unitInterval_add_preserving c.1.val) hmeas fun x => ?_
  exact MeasureTheory.measurePreserving_add_left intHaar (c.2 - intElem ⌊c.1.val + x.val⌋)

/-- Canonical `radical ℚ p`-invariant Borel probability measure on `Orbit ℚ p`
for both Siegel (`p = .siegel`) and Klingen (`p = .klingen`) parabolics! -/
def canonicalOrbitMeasure (p : Parabolic) : @Measure (Orbit ℚ p) (orbitMeasurableSpace p) := by
  let _ : MeasurableSpace (Orbit ℚ p) := orbitMeasurableSpace p
  exact (boxMeasure.prod (boxMeasure.prod boxMeasure)).map (boxToOrbit p)

theorem canonicalOrbitMeasure_isProbabilityMeasure (p : Parabolic) :
    @IsProbabilityMeasure (Orbit ℚ p) (orbitMeasurableSpace p) (canonicalOrbitMeasure p) := by
  let _ : MeasurableSpace (Orbit ℚ p) := orbitMeasurableSpace p
  have : BorelSpace (Orbit ℚ p) := orbitBorelSpace p
  have : IsProbabilityMeasure boxMeasure := boxMeasure_isProb
  have : IsProbabilityMeasure (boxMeasure.prod (boxMeasure.prod boxMeasure)) := inferInstance
  exact Measure.isProbabilityMeasure_map (continuous_boxToOrbit p).measurable.aemeasurable

/-- **Canonical `SMulInvariantMeasure` Discharge**: `canonicalOrbitMeasure p` is invariant
under the left action of `radical ℚ p` on `Orbit ℚ p` for BOTH parabolics! -/
theorem canonicalOrbitMeasure_smulInvariant (p : Parabolic) :
    letI : MeasurableSpace (Orbit ℚ p) := orbitMeasurableSpace p
    SMulInvariantMeasure (radical ℚ p) (Orbit ℚ p) (canonicalOrbitMeasure p) := by
  let _ : MeasurableSpace (Orbit ℚ p) := orbitMeasurableSpace p
  have : BorelSpace (Orbit ℚ p) := orbitBorelSpace p
  have : IsProbabilityMeasure boxMeasure := boxMeasure_isProb
  have : IsProbabilityMeasure (boxMeasure.prod (boxMeasure.prod boxMeasure)) := inferInstance
  constructor
  intro u s hs
  rcases hu : radicalCoords p u with ⟨a, b, c⟩
  have hueq : u = radicalOf p a b c := by
    have h := radicalOf_coords p u
    rw [hu] at h
    exact h.symm
  have hT : ∃ T : AdeleBox × AdeleBox × AdeleBox → AdeleBox × AdeleBox × AdeleBox,
      MeasurePreserving T (boxMeasure.prod (boxMeasure.prod boxMeasure))
        (boxMeasure.prod (boxMeasure.prod boxMeasure)) ∧
      ∀ t, boxToOrbit p (T t) = u • boxToOrbit p t := by
    cases p
    · let T : AdeleBox × AdeleBox × AdeleBox → AdeleBox × AdeleBox × AdeleBox :=
        fun t => (boxPart (a + boxVal t.1), boxPart (b + boxVal t.2.1), boxPart (c + boxVal t.2.2))
      refine ⟨T, (boxPart_add_measurePreserving a).prod
        ((boxPart_add_measurePreserving b).prod (boxPart_add_measurePreserving c)), ?_⟩
      intro ⟨b₁, b₂, b₃⟩
      change QuotientGroup.mk (radicalOf .siegel
          (boxVal (boxPart (a + boxVal b₁))) (boxVal (boxPart (b + boxVal b₂)))
          (boxVal (boxPart (c + boxVal b₃)))) =
        QuotientGroup.mk (u * radicalOf .siegel (boxVal b₁) (boxVal b₂) (boxVal b₃))
      rw [hueq, radicalOf_mul_siegel, QuotientGroup.eq]
      have hmul : (radicalOf .siegel (boxVal (boxPart (a + boxVal b₁)))
          (boxVal (boxPart (b + boxVal b₂))) (boxVal (boxPart (c + boxVal b₃))))⁻¹ *
          radicalOf .siegel (a + boxVal b₁) (b + boxVal b₂) (c + boxVal b₃) =
          radicalOf .siegel (ratDiag (ratPart (a + boxVal b₁)))
            (ratDiag (ratPart (b + boxVal b₂))) (ratDiag (ratPart (c + boxVal b₃))) := by
        rw [inv_mul_eq_iff_eq_mul, radicalOf_mul_siegel]
        congr 1
        · exact (adele_eq_ratPart_add_boxPart _).trans (add_comm _ _)
        · exact (adele_eq_ratPart_add_boxPart _).trans (add_comm _ _)
        · exact (adele_eq_ratPart_add_boxPart _).trans (add_comm _ _)
      rw [hmul]
      exact radicalOf_rat_mem_principal .siegel _ _ _
    · let f₁ (b₁ : AdeleBox) : AdeleBox := boxPart (a + boxVal b₁)
      let f₂ (b₂ : AdeleBox) : AdeleBox := boxPart (b + boxVal b₂)
      let shift (p12 : AdeleBox × AdeleBox) : 𝔸[ℚ] :=
        let x₁ := a + boxVal p12.1
        let x₂ := b + boxVal p12.2
        c - b * boxVal p12.1 + a * boxVal p12.2 +
          boxVal (boxPart x₂) * ratDiag (ratPart x₁) -
          boxVal (boxPart x₁) * ratDiag (ratPart x₂)
      let T : AdeleBox × AdeleBox × AdeleBox → AdeleBox × AdeleBox × AdeleBox :=
        fun t => (f₁ t.1, f₂ t.2.1, boxPart (shift (t.1, t.2.1) + boxVal t.2.2))
      let assoc : (AdeleBox × AdeleBox) × AdeleBox ≃ᵐ AdeleBox × AdeleBox × AdeleBox :=
        MeasurableEquiv.prodAssoc
      let μ12 := boxMeasure.prod boxMeasure
      have hassoc : MeasurePreserving assoc (μ12.prod boxMeasure)
          (boxMeasure.prod (boxMeasure.prod boxMeasure)) :=
        MeasureTheory.measurePreserving_prodAssoc boxMeasure boxMeasure boxMeasure
      have hassoc_symm : MeasurePreserving assoc.symm
          (boxMeasure.prod (boxMeasure.prod boxMeasure)) (μ12.prod boxMeasure) :=
        hassoc.symm assoc
      let T' : (AdeleBox × AdeleBox) × AdeleBox → (AdeleBox × AdeleBox) × AdeleBox :=
        fun p => ((f₁ p.1.1, f₂ p.1.2), boxPart (shift p.1 + boxVal p.2))
      have hshift_meas : Measurable shift := by
        have hratDiag_meas : Measurable (fun x : 𝔸[ℚ] => ratDiag (ratPart x)) := by
          have heq : (fun x : 𝔸[ℚ] => ratDiag (ratPart x)) = fun x => x - boxVal (boxPart x) := by
            funext x
            have h := adele_eq_ratPart_add_boxPart x
            linear_combination -h
          rw [heq]
          exact measurable_id.sub (continuous_boxVal.measurable.comp measurable_boxPart)
        have hx1 : Measurable (fun p12 : AdeleBox × AdeleBox => a + boxVal p12.1) :=
          measurable_const.add (continuous_boxVal.measurable.comp measurable_fst)
        have hx2 : Measurable (fun p12 : AdeleBox × AdeleBox => b + boxVal p12.2) :=
          measurable_const.add (continuous_boxVal.measurable.comp measurable_snd)
        have hb1 : Measurable (fun p12 : AdeleBox × AdeleBox => boxVal p12.1) :=
          continuous_boxVal.measurable.comp measurable_fst
        have hb2 : Measurable (fun p12 : AdeleBox × AdeleBox => boxVal p12.2) :=
          continuous_boxVal.measurable.comp measurable_snd
        have hbp1 : Measurable (fun p12 : AdeleBox × AdeleBox => boxVal (boxPart (a + boxVal p12.1))) :=
          continuous_boxVal.measurable.comp (measurable_boxPart.comp hx1)
        have hbp2 : Measurable (fun p12 : AdeleBox × AdeleBox => boxVal (boxPart (b + boxVal p12.2))) :=
          continuous_boxVal.measurable.comp (measurable_boxPart.comp hx2)
        have hr1 : Measurable (fun p12 : AdeleBox × AdeleBox => ratDiag (ratPart (a + boxVal p12.1))) :=
          hratDiag_meas.comp hx1
        have hr2 : Measurable (fun p12 : AdeleBox × AdeleBox => ratDiag (ratPart (b + boxVal p12.2))) :=
          hratDiag_meas.comp hx2
        exact (((measurable_const.sub (measurable_const.mul hb1)).add
          (measurable_const.mul hb2)).add (hbp2.mul hr1)).sub (hbp1.mul hr2)
      have hT'_meas : Measurable T' := by
        have h1 : Measurable (fun p : (AdeleBox × AdeleBox) × AdeleBox => (f₁ p.1.1, f₂ p.1.2)) :=
          ((boxPart_add_measurePreserving a).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
            ((boxPart_add_measurePreserving b).measurable.comp (measurable_snd.comp measurable_fst))
        have h2 : Measurable (fun p : (AdeleBox × AdeleBox) × AdeleBox =>
            boxPart (shift p.1 + boxVal p.2)) :=
          measurable_boxPart.comp ((hshift_meas.comp measurable_fst).add
            (continuous_boxVal.measurable.comp measurable_snd))
        exact h1.prodMk h2
      have hT'_mp : MeasurePreserving T' (μ12.prod boxMeasure) (μ12.prod boxMeasure) :=
        measurePreserving_skewProd
          ((boxPart_add_measurePreserving a).prod (boxPart_add_measurePreserving b))
          hT'_meas
          (fun p12 => boxPart_add_measurePreserving (shift p12))
      have hT_eq : T = assoc ∘ T' ∘ assoc.symm := rfl
      refine ⟨T, hT_eq ▸ hassoc.comp (hT'_mp.comp hassoc_symm), ?_⟩
      intro ⟨b₁, b₂, b₃⟩
      let x₁ := a + boxVal b₁
      let x₂ := b + boxVal b₂
      let q₁ := ratPart x₁
      let q₂ := ratPart x₂
      let z_adj := shift (b₁, b₂) + boxVal b₃
      let q₃ := ratPart z_adj
      change QuotientGroup.mk (radicalOf .klingen (boxVal (boxPart x₁)) (boxVal (boxPart x₂))
          (boxVal (boxPart z_adj))) =
        QuotientGroup.mk (u * radicalOf .klingen (boxVal b₁) (boxVal b₂) (boxVal b₃))
      rw [hueq, radicalOf_mul_klingen, QuotientGroup.eq]
      have hmul : (radicalOf .klingen (boxVal (boxPart x₁)) (boxVal (boxPart x₂))
          (boxVal (boxPart z_adj)))⁻¹ *
          radicalOf .klingen x₁ x₂ (c + boxVal b₃ - b * boxVal b₁ + a * boxVal b₂) =
          radicalOf .klingen (ratDiag q₁) (ratDiag q₂) (ratDiag q₃) := by
        rw [inv_mul_eq_iff_eq_mul, radicalOf_mul_klingen]
        congr 1
        · rw [add_comm]; exact adele_eq_ratPart_add_boxPart x₁
        · rw [add_comm]; exact adele_eq_ratPart_add_boxPart x₂
        · have hz := adele_eq_ratPart_add_boxPart z_adj
          dsimp only [z_adj, shift, x₁, x₂, q₁, q₂, q₃] at hz ⊢
          linear_combination hz
      rw [hmul]
      exact radicalOf_rat_mem_principal .klingen _ _ _
  obtain ⟨T, hT_mp, hT_eq⟩ := hT
  have hpre : (boxToOrbit p) ⁻¹' ((fun x => u • x) ⁻¹' s) = T ⁻¹' ((boxToOrbit p) ⁻¹' s) := by
    ext t
    simp [Set.mem_preimage, hT_eq t]
  rw [canonicalOrbitMeasure, Measure.map_apply (continuous_boxToOrbit p).measurable
    ((continuous_const_smul u).measurable hs),
    Measure.map_apply (continuous_boxToOrbit p).measurable hs,
    hpre, hT_mp.measure_preimage ((continuous_boxToOrbit p).measurable hs).nullMeasurableSet]

end BoxMeasure

#print axioms orbit_compactSpace
#print axioms orbitBorelSpace
#print axioms orbitMeasurableConstSMul
#print axioms canonicalOrbitMeasure_isProbabilityMeasure
#print axioms canonicalOrbitMeasure_smulInvariant

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp

