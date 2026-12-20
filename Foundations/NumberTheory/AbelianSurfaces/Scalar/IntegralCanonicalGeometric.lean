/- Ravel Project, various models
**Power series with geometric denominators.**

For a subring `O` of a field `K`:
* `intSeries O`: power series with coefficients in `O`; `rescale_mem_intSeries`,
  `rescale_mem_intSeries_of_mul`, `inv_rescale_mem_intSeries` move denominators into the variables.
* `intSeries_of_root`: a root `w`, `w(0) = 0`, of `∑ β_k w^k` with integral `β_k`, `β_0(0) = 0`,
  `β_1(0) = 1`, is integral (induction on `w ≡ i mod (X)^m`).
* `geomSeries O`: the subring of series `φ` with `N φ(M X)` integral for some `N, M ≠ 0`;
  `exists_common_geomBound` for finitely many.
* With every `x ∈ K` having an integer multiple in `O`: `C_mem_geomSeries`, `inv_mem_geomSeries`
  (units), and `geom_of_root` (Eisenstein: simple roots of polynomials with geometric
  coefficients have geometric denominators).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalPowerSeries
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section

open MvPowerSeries

section IntSeries
variable {σ K : Type*} [Field K] (O : Subring K)

/-- Power series all of whose coefficients lie in the subring `O`. -/
def intSeries : Subring (MvPowerSeries σ K) where
  carrier := {φ | ∀ n, coeff n φ ∈ O}
  mul_mem' {a b} ha hb n := by
    classical
    rw [coeff_mul]; exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (ha _) (hb _)
  one_mem' n := by
    classical
    rw [coeff_one]; split_ifs
    · exact O.one_mem
    · exact O.zero_mem
  add_mem' {a b} ha hb n := by rw [map_add]; exact O.add_mem (ha n) (hb n)
  zero_mem' n := by rw [map_zero]; exact O.zero_mem
  neg_mem' {a} ha n := by rw [map_neg]; exact O.neg_mem (ha n)

theorem mem_intSeries {φ : MvPowerSeries σ K} : φ ∈ intSeries O ↔ ∀ n, coeff n φ ∈ O := Iff.rfl

theorem coeff_rescale_const (a : K) (φ : MvPowerSeries σ K) (n : σ →₀ ℕ) :
    coeff n (rescale (fun _ => a) φ) = a ^ n.degree * coeff n φ := by
  rw [coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

theorem C_mem_intSeries {c : K} (hc : c ∈ O) : (C c : MvPowerSeries σ K) ∈ intSeries O := by
  intro n
  classical
  rw [coeff_C]; split_ifs
  · exact hc
  · exact O.zero_mem

/-- Rescaling by an element of `O` preserves integral coefficients. -/
theorem rescale_mem_intSeries {a : K} (ha : a ∈ O) {φ : MvPowerSeries σ K}
    (hφ : φ ∈ intSeries O) : rescale (fun _ => a) φ ∈ intSeries O := fun n => by
  rw [coeff_rescale_const]; exact O.mul_mem (O.pow_mem ha _) (hφ n)

/-- **Absorbing a denominator into the variables**: if `N ψ` is integral and `ψ(0) ∈ O`, then
`ψ(N X)` is integral. -/
theorem rescale_mem_intSeries_of_mul (N : ℕ) {ψ : MvPowerSeries σ K}
    (hψ : C (N : K) * ψ ∈ intSeries O) (h0 : constantCoeff ψ ∈ O) :
    rescale (fun _ => (N : K)) ψ ∈ intSeries O := fun n => by
  rw [coeff_rescale_const]
  rcases Nat.eq_zero_or_pos n.degree with hn | hn
  · rw [hn, pow_zero, one_mul]
    rw [Finsupp.degree_eq_zero_iff] at hn
    rw [hn, coeff_zero_eq_constantCoeff_apply]; exact h0
  · have h := hψ n
    rw [coeff_C_mul] at h
    rw [show n.degree = (n.degree - 1) + 1 by omega, pow_succ, mul_assoc]
    exact O.mul_mem (O.pow_mem (natCast_mem O N) _) h

/-- If `χ` is integral with `χ(0) = 0`, then `N⁻¹ χ(N X)` is integral. -/
theorem inv_rescale_mem_intSeries (N : ℕ) {χ : MvPowerSeries σ K} (hχ : χ ∈ intSeries O)
    (h0 : constantCoeff χ = 0) :
    C ((N : K)⁻¹) * rescale (fun _ => (N : K)) χ ∈ intSeries O := fun n => by
  rw [coeff_C_mul, coeff_rescale_const]
  rcases Nat.eq_zero_or_pos n.degree with hn | hn
  · rw [Finsupp.degree_eq_zero_iff] at hn
    rw [hn, coeff_zero_eq_constantCoeff_apply, h0, mul_zero, mul_zero]; exact O.zero_mem
  · rcases eq_or_ne (N : K) 0 with hN | hN
    · rw [hN, inv_zero, zero_mul]; exact O.zero_mem
    · rw [show n.degree = (n.degree - 1) + 1 by omega, pow_succ,
        show (N : K)⁻¹ * ((N : K) ^ (n.degree - 1) * N * coeff n χ) =
          (N : K) ^ (n.degree - 1) * coeff n χ by field_simp]
      exact O.mul_mem (O.pow_mem (natCast_mem O N) _) (hχ n)

theorem constantCoeff_geom_sum₂ {x y : MvPowerSeries σ K} (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) (k : ℕ) :
    constantCoeff (∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j)) = if k = 1 then 1 else 0 := by
  rw [map_sum]
  simp only [map_mul, map_pow, hx, hy]
  rw [geom_sum₂_self]
  rcases k with _ | _ | k <;> simp

/-- **Integral simple roots.** If `β_k` are integral, `β_0(0) = 0`, `β_1(0) = 1`, and `w` with
`w(0) = 0` solves `∑ β_k w^k = 0`, then `w` is integral. -/
theorem intSeries_of_root {β : ℕ → MvPowerSeries σ K} {n : ℕ} (hβ : ∀ k, β k ∈ intSeries O)
    (h0 : constantCoeff (β 0) = 0) (h1 : constantCoeff (β 1) = 1) (hn : 1 < n)
    {w : MvPowerSeries σ K} (hw0 : constantCoeff w = 0)
    (hw : ∑ k ∈ Finset.range n, β k * w ^ k = 0) : w ∈ intSeries O := by
  set F : MvPowerSeries σ K → MvPowerSeries σ K := fun x => ∑ k ∈ Finset.range n, β k * x ^ k
  have hFint : ∀ x ∈ intSeries O, F x ∈ intSeries O := fun x hx =>
    Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hβ k) (Subring.pow_mem _ hx k)
  have hFcc : ∀ x, constantCoeff x = 0 → constantCoeff (F x) = 0 := fun x hx => by
    simp only [F, map_sum, map_mul, map_pow, hx]
    rw [Finset.sum_eq_single 0]
    · simp [h0]
    · intro k _ hk; rw [zero_pow hk, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have step : ∀ m : ℕ, ∃ i ∈ intSeries O, constantCoeff i = 0 ∧ (m : ℕ∞) ≤ (w - i).order := by
    intro m
    induction m with
    | zero => exact ⟨0, Subring.zero_mem _, map_zero _, by simp⟩
    | succ m ih =>
      obtain ⟨i, hi, hi0, hord⟩ := ih
      refine ⟨i - F i, Subring.sub_mem _ hi (hFint i hi), by rw [map_sub, hi0, hFcc i hi0,
        sub_zero], ?_⟩
      set Q := ∑ k ∈ Finset.range n, β k * ∑ j ∈ Finset.range k, w ^ j * i ^ (k - 1 - j)
      have hdiff : F w - F i = Q * (w - i) := by
        simp only [F, Q, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, geom_sum₂_mul, mul_sub]
      have hQ : constantCoeff Q = 1 := by
        simp only [Q, map_sum, map_mul, constantCoeff_geom_sum₂ hw0 hi0]
        rw [Finset.sum_eq_single 1]
        · simp [h1]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_range.mpr hn) h
      have heq : w - (i - F i) = (1 - Q) * (w - i) := by
        have : F w = 0 := hw
        rw [sub_mul, one_mul, ← hdiff, this]; ring
      rw [heq]
      have h1Q : 1 ≤ (1 - Q).order := by
        rw [one_le_order_iff_constCoeff_eq_zero, map_sub, map_one, hQ, sub_self]
      calc ((m + 1 : ℕ) : ℕ∞) = 1 + (m : ℕ∞) := by push_cast; ring
        _ ≤ (1 - Q).order + (w - i).order := add_le_add h1Q hord
        _ ≤ _ := le_order_mul
  intro d
  obtain ⟨i, hi, -, hord⟩ := step (d.degree + 1)
  have h := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hord)
  rw [map_sub, sub_eq_zero] at h
  rw [h]; exact hi d

theorem constantCoeff_rescale_const (a : K) (φ : MvPowerSeries σ K) :
    constantCoeff (rescale (fun _ => a) φ) = constantCoeff φ := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_rescale_const, map_zero, pow_zero, one_mul]

theorem rescale_const_natCast (a : K) (N : ℕ) :
    rescale (fun _ => a) (C (N : K) : MvPowerSeries σ K) = C (N : K) := by
  rw [map_natCast C, map_natCast]

theorem rescale_const_rescale_const (a b : K) (φ : MvPowerSeries σ K) :
    rescale (fun _ => b) (rescale (fun _ => a) φ) = rescale (fun _ => a * b) φ := by
  rw [rescale_rescale]; rfl

/-- `φ` has denominators bounded by `N` after rescaling the variables by `M`. -/
def GeomBound (N M : ℕ) (φ : MvPowerSeries σ K) : Prop :=
  C (N : K) * rescale (fun _ => (M : K)) φ ∈ intSeries O

theorem GeomBound.mono {N M N' M' : ℕ} {φ : MvPowerSeries σ K} (h : GeomBound O N M φ)
    (hN : N ∣ N') (hM : M ∣ M') : GeomBound O N' M' φ := by
  obtain ⟨k, rfl⟩ := hN
  obtain ⟨l, rfl⟩ := hM
  unfold GeomBound at *
  have : C ((N * k : ℕ) : K) * rescale (fun _ => ((M * l : ℕ) : K)) φ =
      C (k : K) * rescale (fun _ => (l : K)) (C (N : K) * rescale (fun _ => (M : K)) φ) := by
    rw [map_mul, rescale_const_natCast, rescale_const_rescale_const, Nat.cast_mul, Nat.cast_mul,
      map_mul]; ring
  rw [this]
  exact Subring.mul_mem _ (C_mem_intSeries O (natCast_mem O k))
    (rescale_mem_intSeries O (natCast_mem O l) h)

/-- Power series with **geometric denominators**: `N φ(M X)` is integral for some `N, M ≠ 0`. -/
def geomSeries : Subring (MvPowerSeries σ K) where
  carrier := {φ | ∃ N M : ℕ, N ≠ 0 ∧ M ≠ 0 ∧ GeomBound O N M φ}
  mul_mem' := by
    rintro a b ⟨N, M, hN, hM, ha⟩ ⟨N', M', hN', hM', hb⟩
    refine ⟨N * N', M * M', mul_ne_zero hN hN', mul_ne_zero hM hM', ?_⟩
    have ha' := ha.mono O (dvd_refl N) (dvd_mul_right M M')
    have hb' := hb.mono O (dvd_refl N') (dvd_mul_left M' M)
    unfold GeomBound at *
    rw [map_mul, Nat.cast_mul, map_mul,
      show C (N : K) * C (N' : K) * (rescale (fun _ => ((M * M' : ℕ) : K)) a *
        rescale (fun _ => ((M * M' : ℕ) : K)) b) = (C (N : K) *
          rescale (fun _ => ((M * M' : ℕ) : K)) a) * (C (N' : K) *
          rescale (fun _ => ((M * M' : ℕ) : K)) b) by ring]
    exact Subring.mul_mem _ ha' hb'
  one_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, by
    unfold GeomBound; rw [map_one, Nat.cast_one, map_one, one_mul]; exact Subring.one_mem _⟩
  add_mem' := by
    rintro a b ⟨N, M, hN, hM, ha⟩ ⟨N', M', hN', hM', hb⟩
    refine ⟨N * N', M * M', mul_ne_zero hN hN', mul_ne_zero hM hM', ?_⟩
    have ha' := ha.mono O (dvd_mul_right N N') (dvd_mul_right M M')
    have hb' := hb.mono O (dvd_mul_left N' N) (dvd_mul_left M' M)
    unfold GeomBound at *
    rw [map_add, mul_add]
    exact Subring.add_mem _ ha' hb'
  zero_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, by
    unfold GeomBound; rw [map_zero, mul_zero]; exact Subring.zero_mem _⟩
  neg_mem' := by
    rintro a ⟨N, M, hN, hM, ha⟩
    refine ⟨N, M, hN, hM, ?_⟩
    unfold GeomBound at *
    rw [map_neg, mul_neg]
    exact Subring.neg_mem _ ha

theorem mem_geomSeries {φ : MvPowerSeries σ K} :
    φ ∈ geomSeries O ↔ ∃ N M : ℕ, N ≠ 0 ∧ M ≠ 0 ∧ GeomBound O N M φ := Iff.rfl

theorem intSeries_le_geomSeries : intSeries O ≤ (geomSeries O : Subring (MvPowerSeries σ K)) :=
  fun φ hφ => ⟨1, 1, one_ne_zero, one_ne_zero, by
    unfold GeomBound
    rw [Nat.cast_one, map_one, one_mul]
    rw [show (fun _ : σ => (1 : K)) = 1 from rfl, rescale_one]
    exact hφ⟩

/-- **Common bound** for finitely many geometric series. -/
theorem exists_common_geomBound {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ K}
    (hf : ∀ i ∈ s, f i ∈ geomSeries O) :
    ∃ N M : ℕ, N ≠ 0 ∧ M ≠ 0 ∧ ∀ i ∈ s, GeomBound O N M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨N, M, hN, hM, hs⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨N', M', hN', hM', hj'⟩ := hf j (Finset.mem_insert_self j s)
    refine ⟨N * N', M * M', mul_ne_zero hN hN', mul_ne_zero hM hM', fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hj'.mono O (dvd_mul_left _ _) (dvd_mul_left _ _)
    · exact (hs i hi).mono O (dvd_mul_right _ _) (dvd_mul_right _ _)

variable (hden : ∀ x : K, ∃ N : ℕ, N ≠ 0 ∧ (N : K) * x ∈ O)
include hden

theorem C_mem_geomSeries (c : K) : (C c : MvPowerSeries σ K) ∈ geomSeries O := by
  obtain ⟨N, hN, hc⟩ := hden c
  refine ⟨N, 1, hN, one_ne_zero, ?_⟩
  unfold GeomBound
  rw [Nat.cast_one, show (fun _ : σ => (1 : K)) = 1 from rfl, rescale_one, RingHom.id_apply,
    ← map_mul]
  exact C_mem_intSeries O hc

omit hden in
/-- Inverses of integral series with constant term `1` are integral. -/
theorem inv_mem_intSeries {χ : MvPowerSeries σ K} (hχ : χ ∈ intSeries O)
    (h1 : constantCoeff χ = 1) : χ⁻¹ ∈ intSeries O := by
  have hinv : χ * χ⁻¹ = 1 := MvPowerSeries.mul_inv_cancel χ (by rw [h1]; exact one_ne_zero)
  have hw := intSeries_of_root O (β := fun k => if k = 0 then χ - 1 else if k = 1 then χ else 0)
    (n := 2) (w := χ⁻¹ - 1) (fun k => by
      split_ifs
      · exact Subring.sub_mem _ hχ (Subring.one_mem _)
      · exact hχ
      · exact Subring.zero_mem _)
    (by simp [h1]) (by simp [h1]) one_lt_two
    (by rw [map_sub, MvPowerSeries.constantCoeff_inv, h1, inv_one, map_one, sub_self])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; simp; rw [mul_sub, hinv]; ring)
  have := Subring.add_mem _ hw (Subring.one_mem (intSeries O))
  rwa [sub_add_cancel] at this

theorem inv_mem_geomSeries {φ : MvPowerSeries σ K} (hφ : φ ∈ geomSeries O)
    (h0 : constantCoeff φ ≠ 0) : φ⁻¹ ∈ geomSeries O := by
  set c := constantCoeff φ
  set ψ := C c⁻¹ * φ
  have hψc : constantCoeff ψ = 1 := by
    simp only [ψ, map_mul, constantCoeff_C]; exact inv_mul_cancel₀ h0
  obtain ⟨N, M, hN, hM, hb⟩ := Subring.mul_mem _ (C_mem_geomSeries O hden c⁻¹) hφ
  set χ := rescale (fun _ => (N : K)) (rescale (fun _ => (M : K)) ψ)
  have hχ : χ ∈ intSeries O :=
    rescale_mem_intSeries_of_mul O N hb (by rw [constantCoeff_rescale_const, hψc]; exact O.one_mem)
  have hχc : constantCoeff χ = 1 := by
    simp only [χ, constantCoeff_rescale_const, hψc]
  have hψinv : ψ⁻¹ ∈ geomSeries O := by
    refine ⟨1, M * N, one_ne_zero, mul_ne_zero hM hN, ?_⟩
    unfold GeomBound
    rw [Nat.cast_one, map_one, one_mul, Nat.cast_mul, ← rescale_const_rescale_const]
    have : rescale (fun _ => (N : K)) (rescale (fun _ => (M : K)) ψ⁻¹) = χ⁻¹ := by
      rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [hχc]; exact one_ne_zero), ← map_mul,
        ← map_mul, MvPowerSeries.inv_mul_cancel ψ (by rw [hψc]; exact one_ne_zero), map_one,
        map_one]
    rw [this]
    exact inv_mem_intSeries O hχ hχc
  have : φ⁻¹ = C c⁻¹ * ψ⁻¹ := by
    rw [MvPowerSeries.inv_eq_iff_mul_eq_one h0]
    have : φ = C c * ψ := by
      simp only [ψ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h0, map_one, one_mul]
    rw [this, show C c⁻¹ * ψ⁻¹ * (C c * ψ) = (C c⁻¹ * C c) * (ψ⁻¹ * ψ) by ring, ← map_mul,
      inv_mul_cancel₀ h0, MvPowerSeries.inv_mul_cancel ψ (by rw [hψc]; exact one_ne_zero), map_one,
      one_mul]
  rw [this]
  exact Subring.mul_mem _ (C_mem_geomSeries O hden _) hψinv

omit hden in
theorem eval_mem_of_coeff_mem {R : Type*} [CommRing R] (S : Subring R) {F : Polynomial R}
    (hF : ∀ k, F.coeff k ∈ S) {x : R} (hx : x ∈ S) : F.eval x ∈ S := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hF k) (Subring.pow_mem _ hx k)

omit hden in
theorem constantCoeff_eval (F : Polynomial (MvPowerSeries σ K)) (x : MvPowerSeries σ K) :
    constantCoeff (F.eval x) = (F.map constantCoeff).eval (constantCoeff x) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]

/-- **Geometric denominators of simple roots** (Eisenstein): a root `y` of a polynomial with
geometric coefficients, simple at the origin, has geometric denominators. -/
theorem geom_of_root [CharZero K] {F : Polynomial (MvPowerSeries σ K)} (hF : ∀ k, F.coeff k ∈ geomSeries O)
    {y : MvPowerSeries σ K} (hy : F.eval y = 0)
    (hd : constantCoeff (F.derivative.eval y) ≠ 0) : y ∈ geomSeries O := by
  set y0 := constantCoeff y
  set δ := constantCoeff (F.derivative.eval y)
  set G := Polynomial.taylor (C y0) F
  have hGc : ∀ k, G.coeff k ∈ geomSeries O := fun k => by
    rw [Polynomial.taylor_coeff]
    refine eval_mem_of_coeff_mem _ (fun j => ?_) (C_mem_geomSeries O hden y0)
    rw [Polynomial.hasseDeriv_coeff]
    exact Subring.mul_mem _ (natCast_mem _ _) (hF _)
  have hcc : constantCoeff (C y0 : MvPowerSeries σ K) = constantCoeff y := by rw [constantCoeff_C]
  set H := Polynomial.C (C δ⁻¹) * G
  set z := y - C y0
  have hHc : ∀ k, H.coeff k ∈ geomSeries O := fun k => by
    rw [Polynomial.coeff_C_mul]; exact Subring.mul_mem _ (C_mem_geomSeries O hden _) (hGc k)
  have hH0 : constantCoeff (H.coeff 0) = 0 := by
    rw [Polynomial.coeff_C_mul, Polynomial.taylor_coeff_zero, map_mul, constantCoeff_eval, hcc,
      ← constantCoeff_eval, hy, map_zero, mul_zero]
  have hH1 : constantCoeff (H.coeff 1) = 1 := by
    rw [Polynomial.coeff_C_mul, Polynomial.taylor_coeff_one, map_mul, constantCoeff_eval, hcc,
      ← constantCoeff_eval, constantCoeff_C]
    exact inv_mul_cancel₀ hd
  have hHz : H.eval z = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.taylor_eval, sub_add_cancel, hy,
      mul_zero]
  have hz0 : constantCoeff z = 0 := by rw [map_sub, hcc, sub_self]
  have hdeg : 1 ≤ H.natDegree := Polynomial.le_natDegree_of_ne_zero (fun h => by
    rw [h, map_zero] at hH1; exact zero_ne_one hH1)
  set n := H.natDegree + 1
  obtain ⟨N, M, hN, hM, hb⟩ := exists_common_geomBound O (Finset.range n) (f := H.coeff)
    fun k _ => hHc k
  have hNK : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set ρ := fun φ : MvPowerSeries σ K =>
    rescale (fun _ => (N : K)) (rescale (fun _ => (N : K)) (rescale (fun _ => (M : K)) φ))
  set β : ℕ → MvPowerSeries σ K := fun k => C ((N : K)⁻¹ * (N : K) ^ k) * ρ (H.coeff k)
  set w := C ((N : K)⁻¹) * ρ z
  have hρcc : ∀ φ, constantCoeff (ρ φ) = constantCoeff φ := fun φ => by
    simp only [ρ, constantCoeff_rescale_const]
  have hβ : ∀ k, β k ∈ intSeries O := by
    intro k
    by_cases hk : k < n
    · have hθ := hb k (Finset.mem_range.mpr hk)
      unfold GeomBound at hθ
      rcases k with _ | _ | k
      · have hχ := rescale_mem_intSeries_of_mul O N hθ
          (by rw [constantCoeff_rescale_const, hH0]; exact O.zero_mem)
        have := inv_rescale_mem_intSeries O N hχ (by rw [constantCoeff_rescale_const,
          constantCoeff_rescale_const, hH0])
        simpa only [β, ρ, pow_zero, mul_one] using this
      · have hχ := rescale_mem_intSeries_of_mul O N hθ
          (by rw [constantCoeff_rescale_const, hH1]; exact O.one_mem)
        have := rescale_mem_intSeries O (natCast_mem O N) hχ
        simpa only [β, ρ, zero_add, pow_one, inv_mul_cancel₀ hNK, map_one, one_mul] using this
      · have h2 := rescale_mem_intSeries O (natCast_mem O N)
          (rescale_mem_intSeries O (natCast_mem O N) hθ)
        rw [map_mul, map_mul, rescale_const_natCast, rescale_const_natCast] at h2
        have : β (k + 2) = C ((N : K) ^ k) * (C (N : K) * ρ (H.coeff (k + 2))) := by
          simp only [β, ← mul_assoc, ← map_mul]
          congr 2
          field_simp
          ring
        rw [this]
        exact Subring.mul_mem _ (C_mem_intSeries O (O.pow_mem (natCast_mem O N) _)) h2
    · have : H.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [β, this]
      rw [show ρ 0 = 0 by simp [ρ], mul_zero]; exact Subring.zero_mem _
  have hβ0 : constantCoeff (β 0) = 0 := by
    simp only [β, map_mul, hρcc, hH0, mul_zero]
  have hβ1 : constantCoeff (β 1) = 1 := by
    simp only [β, map_mul, hρcc, hH1, constantCoeff_C, pow_one, inv_mul_cancel₀ hNK, mul_one]
  have hw0 : constantCoeff w = 0 := by
    simp only [w, map_mul, hρcc, hz0, mul_zero]
  have hρmul : ∀ a b, ρ (a * b) = ρ a * ρ b := fun a b => by simp only [ρ, map_mul]
  have hρsum : ∀ (s : Finset ℕ) (f : ℕ → MvPowerSeries σ K), ρ (∑ k ∈ s, f k) = ∑ k ∈ s, ρ (f k) :=
    fun s f => by simp only [ρ, map_sum]
  have hρpow : ∀ a (k : ℕ), ρ (a ^ k) = ρ a ^ k := fun a k => by simp only [ρ, map_pow]
  have hρz : ρ z = C (N : K) * w := by
    simp only [w, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hNK, map_one, one_mul]
  have hwroot : ∑ k ∈ Finset.range n, β k * w ^ k = 0 := by
    have h := congrArg ρ hHz
    rw [Polynomial.eval_eq_sum_range, hρsum] at h
    simp only [hρmul, hρpow, hρz, mul_pow, ← map_pow] at h
    have : ∑ k ∈ Finset.range n, β k * w ^ k =
        C ((N : K)⁻¹) * ∑ k ∈ Finset.range n, ρ (H.coeff k) * (C ((N : K) ^ k) * w ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [β, map_mul]; ring
    rw [this, h]
    simp [ρ]
  have hwint := intSeries_of_root O hβ hβ0 hβ1 (by omega) hw0 hwroot
  have hz : z ∈ geomSeries O := by
    refine ⟨1, M * N * N, one_ne_zero, by positivity, ?_⟩
    unfold GeomBound
    rw [Nat.cast_one, map_one, one_mul, Nat.cast_mul, Nat.cast_mul,
      ← rescale_const_rescale_const, ← rescale_const_rescale_const]
    change ρ z ∈ intSeries O
    rw [hρz]
    exact Subring.mul_mem _ (C_mem_intSeries O (natCast_mem O N)) hwint
  have := Subring.add_mem _ hz (C_mem_geomSeries O hden y0)
  rwa [sub_add_cancel] at this

end IntSeries

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
