import Mathlib

/-!
# Haar modulus and a lattice packing bound

Generic measure facts for the multiple-tiling theorem:

* `exists_haar_modulus`: a continuous additive automorphism of a proper normed additive group
  scales Haar measure by a constant `c ∈ (0,∞)`.
* `packing_bound`: if a countable group `Q` embeds in `T × ℝ` with a compact set `C` such that
  `C + Q` is everything, then every measurable set whose `Q`-translates are pairwise disjoint
  has Haar measure at most that of `C`.
* `modulus_mul_le_one`: if `Φ` and the scaling `x ↦ λx` of `ℝ` preserve such a discrete
  cocompact subgroup, then `c · λ ≤ 1` (the modulus of `Φ` cannot exceed `1/λ`).
-/

namespace Foundations.Substitutions.Geometry

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

section modulus

variable {T : Type*} [NormedAddCommGroup T] [ProperSpace T] [MeasurableSpace T] [BorelSpace T]

theorem exists_haar_modulus (μ : Measure T) [μ.IsAddHaarMeasure] (φ : T ≃+ T)
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ E : Set T, MeasurableSet E → μ (φ '' E) = (c : ℝ≥0∞) * μ E := by
  have hmeas : Measurable (φ.symm : T → T) := hφ'.measurable
  let ce : ContinuousAddEquiv T T := { φ.symm with continuous_toFun := hφ', continuous_invFun := hφ }
  haveI : (μ.map ce).IsAddHaarMeasure := ce.isAddHaarMeasure_map μ
  have hsm := Measure.isAddLeftInvariant_eq_smul (μ.map ce) μ
  have hmap : ∀ E : Set T, MeasurableSet E → (μ.map ce) E = μ (φ '' E) := by
    intro E hE
    have hcm : Measurable (ce : T → T) := hmeas
    rw [Measure.map_apply hcm hE]
    congr 1
    exact (φ.toEquiv.image_eq_preimage_symm E).symm
  refine ⟨Measure.addHaarScalarFactor (μ.map ce) μ, ?_, ?_⟩
  · intro h0
    have h1 : (μ.map ce) Set.univ = 0 := by
      have := congrArg (fun ν : Measure T => ν Set.univ) hsm
      rw [show (μ.map ce) Set.univ = _ from this, h0]; simp
    rw [hmap _ MeasurableSet.univ] at h1
    have h2 : μ (φ '' Set.univ) ≠ 0 := by
      rw [Set.image_univ_of_surjective φ.surjective]
      exact (isOpen_univ.measure_pos μ ⟨(0 : T), trivial⟩).ne'
    exact h2 h1
  · intro E hE
    rw [← hmap E hE]
    have := congrArg (fun ν : Measure T => ν E) hsm
    simp only [Measure.smul_apply] at this
    rw [this]
    simp [ENNReal.smul_def]

end modulus

section packing

variable {G Q : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [AddCommGroup Q] [Countable Q]

/-- **Packing bound.**  If `Q` embeds in `G` with a set `C` such that `C + g(Q) = G`, then a
measurable set `D` none of whose nonzero `g(Q)`-translates meets it has measure at most that
of `C`. -/
theorem packing_bound (ν : Measure G) [ν.IsAddLeftInvariant] (g : Q →+ G)
    (C D : Set G) (hCm : MeasurableSet C) (hD : MeasurableSet D)
    (hC : ∀ y : G, ∃ q, y - g q ∈ C)
    (hdisj : ∀ q : Q, q ≠ 0 → ∀ x ∈ D, x + g q ∉ D) : ν D ≤ ν C := by
  let S : Q → Set G := fun q => (fun y => y + g q) ⁻¹' D ∩ C
  have hS : ∀ q, MeasurableSet (S q) := fun q =>
    (measurable_add_const _ hD).inter hCm
  have hcover : D ⊆ ⋃ q, (fun y => y + g q) '' (S q) := by
    intro x hx
    obtain ⟨q, hq⟩ := hC x
    refine Set.mem_iUnion.2 ⟨q, x - g q, ⟨?_, hq⟩, by simp⟩
    simpa using hx
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    intro q q' hqq'
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨hx1, _⟩ ⟨hx2, _⟩
    by_cases h0 : q' - q = 0
    · exact hqq' (sub_eq_zero.1 h0).symm
    · have := hdisj (q' - q) h0 (x + g q) hx1
      apply this
      simpa [map_sub, add_assoc, add_comm, add_left_comm, sub_eq_add_neg] using hx2
  have hmeas : ∀ q, ν ((fun y => y + g q) '' (S q)) = ν (S q) := by
    intro q
    have : (fun y => y + g q) '' (S q) = (fun y => y + (-g q)) ⁻¹' (S q) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨x + -g q, hx, by simp⟩
    rw [this]
    exact measure_preimage_add_right ν (-g q) (S q)
  calc ν D ≤ ν (⋃ q, (fun y => y + g q) '' (S q)) := measure_mono hcover
    _ ≤ ∑' q, ν ((fun y => y + g q) '' (S q)) := measure_iUnion_le _
    _ = ∑' q, ν (S q) := by simp_rw [hmeas]
    _ = ν (⋃ q, S q) := (measure_iUnion hdis hS).symm
    _ ≤ ν C := measure_mono (Set.iUnion_subset fun q => Set.inter_subset_right)

end packing

section modulusBound

variable {T Q : Type*} [NormedAddCommGroup T] [ProperSpace T] [MeasurableSpace T] [BorelSpace T]
  [AddCommGroup Q] [Countable Q]

/-- **The modulus of an automorphism preserving a discrete cocompact subgroup of `T × ℝ`**
(together with the dilation `x ↦ λ x` of `ℝ`) satisfies `c · λ ≤ 1`. -/
theorem modulus_mul_le_one (μ : Measure T) [μ.IsAddHaarMeasure] (φ : T ≃+ T)
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) (c : ℝ≥0)
    (hc : ∀ E : Set T, MeasurableSet E → μ (φ '' E) = (c : ℝ≥0∞) * μ E)
    (lam : ℝ) (hlam : 0 < lam) (g : Q →+ T × ℝ) (A : Q ≃+ Q)
    (hA : ∀ q, g (A q) = (φ (g q).1, lam * (g q).2))
    (C : Set (T × ℝ)) (hCc : IsCompact C)
    (hC : ∀ y : T × ℝ, ∃ q, y - g q ∈ C) {r : ℝ} (hr : 0 < r)
    (hD0 : ∀ q : Q, q ≠ 0 → ∀ x ∈ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r,
      x + g q ∉ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r) :
    (c : ℝ) * lam ≤ 1 := by
  let F : T × ℝ → T × ℝ := fun x => (φ x.1, lam * x.2)
  have hFadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y; simp [F, map_add, mul_add]
  have hFinj : Function.Injective F := by
    intro x y h
    have h1 : φ x.1 = φ y.1 := congrArg Prod.fst h
    have h2 : lam * x.2 = lam * y.2 := congrArg Prod.snd h
    exact Prod.ext (φ.injective h1) (mul_left_cancel₀ hlam.ne' h2)
  have hFk : ∀ k : ℕ, ∀ x y, F^[k] (x + y) = F^[k] x + F^[k] y := by
    intro k; induction k with
    | zero => intro x y; rfl
    | succ k ih => intro x y; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_succ_apply, hFadd, ih]
  have hFkinj : ∀ k : ℕ, Function.Injective (F^[k]) := fun k => hFinj.iterate k
  have hgA : ∀ k : ℕ, ∀ q, g (A^[k] q) = F^[k] (g q) := by
    intro k; induction k with
    | zero => intro q; rfl
    | succ k ih => intro q; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hA]
  -- the sets `D_k = F^k D_0`
  set B : Set T := Metric.ball (0 : T) r with hB
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let ψ : T ≃ₜ T := ⟨φ.toEquiv, hφ, hφ'⟩
  have hopen : ∀ k : ℕ, IsOpen ((φ^[k]) '' B) := by
    intro k; induction k with
    | zero => rw [Function.iterate_zero, Set.image_id]; exact Metric.isOpen_ball
    | succ k ih =>
      rw [Function.iterate_succ', Set.image_comp]
      exact ψ.isOpenMap _ ih
  have hμk : ∀ k : ℕ, μ ((φ^[k]) '' B) = (c : ℝ≥0∞) ^ k * μ B := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', Set.image_comp, hc _ (hopen k).measurableSet, ih, pow_succ]
      ring
  have hFform : ∀ k : ℕ, ∀ x : T × ℝ, F^[k] x = (φ^[k] x.1, lam ^ k * x.2) := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply, ih]
      simp [F, Function.iterate_succ_apply, pow_succ, mul_assoc]
  -- the packing sets
  set D0 : Set (T × ℝ) := B ×ˢ Set.Ioo (-r) r with hD0def
  set Dk : ℕ → Set (T × ℝ) := fun k =>
    ((φ^[k]) '' B) ×ˢ Set.Ioo (-(lam ^ k * r)) (lam ^ k * r) with hDk
  have hDk_eq : ∀ k, F^[k] '' D0 = Dk k := by
    intro k
    have hk := pow_pos hlam k
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hxe⟩
      rw [hFform] at hxe
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxe
      simp only at h1 h2
      subst h1; subst h2
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      simp only [Set.mem_Ioo] at hb ⊢
      exact ⟨by linear_combination mul_lt_mul_of_pos_left hb.1 hk, mul_lt_mul_of_pos_left hb.2 hk⟩
    · rintro ⟨⟨a, ha, rfl⟩, h⟩
      simp only [Set.mem_Ioo] at h
      refine ⟨(a, t / lam ^ k), ⟨ha, ?_⟩, ?_⟩
      · simp only [Set.mem_Ioo]
        constructor
        · rw [lt_div_iff₀ hk]; linear_combination h.1
        · rw [div_lt_iff₀ hk]; linear_combination h.2
      · rw [hFform]
        simp only
        congr 1
        field_simp
  have hDkm : ∀ k, MeasurableSet (Dk k) := fun k =>
    (hopen k).measurableSet.prod measurableSet_Ioo
  have hdisj : ∀ k, ∀ q : Q, q ≠ 0 → ∀ x ∈ Dk k, x + g q ∉ Dk k := by
    intro k q hq x hx hxq
    rw [← hDk_eq] at hx hxq
    obtain ⟨x0, hx0, rfl⟩ := hx
    obtain ⟨x1, hx1, hx1e⟩ := hxq
    let q'' : Q := (A.symm)^[k] q
    have hq''A : A^[k] q'' = q := by
      have : Function.LeftInverse (A^[k]) ((A.symm)^[k]) :=
        Function.LeftInverse.iterate (fun y => A.apply_symm_apply y) k
      exact this q
    have hA0 : ∀ j : ℕ, A^[j] 0 = 0 := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply, map_zero]; exact ih
    have hq''0 : q'' ≠ 0 := by
      intro h0
      apply hq
      rw [← hq''A, h0, hA0]
    have hgq : g q = F^[k] (g q'') := by rw [← hgA, hq''A]
    have h2 : F^[k] x1 = F^[k] (x0 + g q'') := by
      rw [hFk, ← hgq]; exact hx1e
    have h3 := hFkinj k h2
    exact hD0 q'' hq''0 x0 hx0 (h3 ▸ hx1)
  have hpack : ∀ k, (μ.prod volume) (Dk k) ≤ (μ.prod volume) C := fun k =>
    packing_bound (μ.prod volume) g C (Dk k) hCc.measurableSet (hDkm k) hC (hdisj k)
  -- measures
  have hBpos : 0 < μ B := Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self hr⟩
  have hBfin : μ B < ∞ := Metric.isBounded_ball.measure_lt_top
  have hCfin : (μ.prod volume) C < ∞ := hCc.measure_lt_top
  have hmeasDk : ∀ k, (μ.prod volume) (Dk k) =
      (c : ℝ≥0∞) ^ k * μ B * ENNReal.ofReal (2 * (lam ^ k * r)) := by
    intro k
    rw [hDk, Measure.prod_prod, hμk, Real.volume_Ioo]
    congr 2
    ring
  by_contra hcon
  push Not at hcon
  set m : ℝ := (μ B).toReal with hm
  have hmpos : 0 < m := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  set M : ℝ := ((μ.prod volume) C).toReal with hM
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / (2 * r * m)) hcon
  have h1 := hpack k
  rw [hmeasDk] at h1
  have h2 := ENNReal.toReal_mono hCfin.ne h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (by positivity)] at h2
  have hcR : ((c : ℝ≥0∞)).toReal = (c : ℝ) := by simp
  rw [hcR] at h2
  have h3 : ((c : ℝ) * lam) ^ k * (2 * r * m) ≤ M := by
    have : (c : ℝ) ^ k * m * (2 * (lam ^ k * r)) = ((c : ℝ) * lam) ^ k * (2 * r * m) := by ring
    rw [← this]; exact h2
  rw [div_lt_iff₀ (by positivity)] at hk
  linarith

end modulusBound

section exactModulus

variable {T Q : Type*} [NormedAddCommGroup T] [ProperSpace T] [MeasurableSpace T] [BorelSpace T]
  [AddCommGroup Q] [Countable Q]

/-- The inverse scaling law is derived from the forward law, including sets
of infinite measure. No inverse-modulus fact is supplied separately. -/
theorem haar_modulus_inverse (μ : Measure T) (φ : T ≃+ T)
    (hφ : Continuous φ) (c : ℝ≥0) (hc0 : c ≠ 0)
    (hc : ∀ E : Set T, MeasurableSet E → μ (φ '' E) = (c : ℝ≥0∞) * μ E)
    (E : Set T) (hE : MeasurableSet E) :
    μ (φ.symm '' E) = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * μ E := by
  have hm : MeasurableSet (φ.symm '' E) := by
    have he : φ.symm '' E = φ ⁻¹' E := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨φ x, hx, φ.symm_apply_apply x⟩
    rw [he]
    exact hφ.measurable hE
  have hi := hc (φ.symm '' E) hm
  have he : φ '' (φ.symm '' E) = E := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨φ.symm x, ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩
  rw [he] at hi
  have hce : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc0
  calc
    μ (φ.symm '' E) = (c : ℝ≥0∞)⁻¹ * μ E := by
      rw [hi, ENNReal.inv_mul_cancel_left hce ENNReal.coe_ne_top]
    _ = _ := by rw [ENNReal.coe_inv hc0]

/-- Exact Haar balance for a discrete cocompact return carrier. Applying the
packing bound to BOTH directions forces equality. This uses no coincidence
or covering-multiplicity-one assumption, and treats every internal factor
uniformly. -/
theorem modulus_mul_eq_one (μ : Measure T) [μ.IsAddHaarMeasure] (φ : T ≃+ T)
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) (c : ℝ≥0) (hc0 : c ≠ 0)
    (hc : ∀ E : Set T, MeasurableSet E → μ (φ '' E) = (c : ℝ≥0∞) * μ E)
    (lam : ℝ) (hlam : 0 < lam) (g : Q →+ T × ℝ) (A : Q ≃+ Q)
    (hA : ∀ q, g (A q) = (φ (g q).1, lam * (g q).2))
    (C : Set (T × ℝ)) (hCc : IsCompact C)
    (hC : ∀ y : T × ℝ, ∃ q, y - g q ∈ C) {r : ℝ} (hr : 0 < r)
    (hD0 : ∀ q : Q, q ≠ 0 → ∀ x ∈ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r,
      x + g q ∉ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r) :
    (c : ℝ) * lam = 1 := by
  have forward := modulus_mul_le_one μ φ hφ hφ' c hc lam hlam g A hA C hCc hC hr hD0
  have hAi (q : Q) : g (A.symm q) = (φ.symm (g q).1, lam⁻¹ * (g q).2) := by
    have he := hA (A.symm q)
    rw [A.apply_symm_apply] at he
    apply Prod.ext
    · have hf := congrArg Prod.fst he
      change (g q).1 = φ (g (A.symm q)).1 at hf
      rw [hf, φ.symm_apply_apply]
    · have hs := congrArg Prod.snd he
      change (g q).2 = lam * (g (A.symm q)).2 at hs
      rw [hs, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
  have backward := modulus_mul_le_one μ φ.symm hφ' hφ c⁻¹
    (haar_modulus_inverse μ φ hφ c hc0 hc) lam⁻¹ (inv_pos.mpr hlam)
    g A.symm hAi C hCc hC hr hD0
  have hcp : 0 < (c : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hc0)
  have hinv : ((c : ℝ) * lam)⁻¹ ≤ 1 := by
    simpa only [NNReal.coe_inv, mul_inv_rev, mul_comm] using backward
  exact le_antisymm forward ((inv_le_one₀ (mul_pos hcp hlam)).mp hinv)

end exactModulus

end Foundations.Substitutions.Geometry
